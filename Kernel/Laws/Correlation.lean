module

public import Kernel.Hooks
public import Kernel.State.Criteria
public import Kernel.Laws.State.Invariant
import all Kernel.Feature.Correlation

/-! # Laws of API correlation criteria

The rules of [CIB-EXT-0025](../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0025--message-correlation-by-api-criteria-and-delivered-variables)
and of the [subscriptions semantics](../../docs/kernel/semantics/SUBSCRIPTIONS-SEMANTICS-SPEC.md#messages) for a
delivery's or publication's API criteria, independent of `Kernel.Feature.Correlation` and `Kernel.State.Criteria`: what
one criterion means for a waiting item, that the criteria form a conjunction, which criteria the command is refused for
before any waiting item or start is asked, which a start refuses, that a criterion reaching a start installs
nothing, and the verdict on a modeled key's value
([population semantics](../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#message-key-correlation)). Nothing executable imports this module.

Each law is followed by its non-vacuity witness: values that satisfy it and, where the law could otherwise hold of
everything, values that violate it.
-/

@[expose] public section

namespace Kernel.Laws.Correlation

open Kernel
open Kernel.Laws.State (Within)

/-! ## What a criterion means -/

/-- A process instance's root: the process root, which has no parent, or a called instance's root. -/
def IsInstanceRoot (s : State) (scope : ScopeOccurrenceId) : Prop :=
  ∃ root ∈ s.scopes, root.id = scope ∧ (root.parent = none ∨ root.calledInstance.isSome = true)

/-- `root` is the root of the process instance `scope` belongs to: the nearest instance root at or above it, so a
called instance's own root, never its caller's. -/
def RootOf (s : State) (scope root : ScopeOccurrenceId) : Prop :=
  Within s scope root ∧ IsInstanceRoot s root ∧
    ∀ nearer, Within s scope nearer → Within s nearer root → IsInstanceRoot s nearer → nearer = root

/-- `owner`'s own variables bind `name` to `value`: a variable of an enclosing scope never counts, and an absent name
matches nothing. -/
def Binds (s : State) (owner : ScopeOccurrenceId) (name : String) (value : Value) : Prop :=
  ∃ entries, s.variables[owner]? = some entries ∧ entries[name]? = some value

/-- What one criterion means for an item waiting in `scope` of the instance rooted at `root`, whose public identifier is
`publicId`: a Process variable the root holds, a local variable `scope` holds itself, the instance's own business key,
or its public identifier, each with an equal value of the same kind, so `41` is not `"41"` and a null matches only a
present null. The values compared are primitive, since a command whose variable criterion is not is refused first. -/
def CriterionHolds (s : State) (scope root : ScopeOccurrenceId) (publicId : String) (criterion : CorrelationMatch) :
    Prop :=
  match criterion.target with
  | .processVariable name => Binds s root name criterion.expected
  | .localVariable name => Binds s scope name criterion.expected
  | .businessKey => ∃ data key, s.slots.instances[root]? = some data ∧ data.businessKey = some key ∧
      criterion.expected = .string key
  | .processInstance => criterion.expected = .string publicId

/-- The criteria form a conjunction, the empty list matching every item. -/
def Accepts (s : State) (scope root : ScopeOccurrenceId) (publicId : String) (criteria : List CorrelationMatch)
    (accepted : Bool) : Prop :=
  accepted = true ↔ ∀ criterion ∈ criteria, CriterionHolds s scope root publicId criterion

/-! ## The command's refusal -/

/-- A criterion naming a variable, which CIB's variable query compares. -/
def NamesVariable (criterion : CorrelationMatch) : Prop :=
  match criterion.target with
  | .processVariable _ | .localVariable _ => True
  | .businessKey | .processInstance => False

/-- A Decimal, a String list, a list or a map, which CIB's variable query refuses as an Object value. -/
def ObjectValued : Value → Prop
  | .decimal _ _ | .double _ | .date _ | .stringList _ | .list _ | .map _ | .opaque _ => True
  | .null _ | .bool _ | .int _ _ | .string _ => False

/-- Two criteria name one target: CIB's criteria are a map. -/
def Repeated (criteria : List CorrelationMatch) : Prop :=
  ¬ (criteria.map (·.target)).Nodup

/-- The refusal one profile reading gives criteria that name no target twice; `startOnly` is a publication reaching
only root Message starts. Under `apiCriteria` a start-only publication with a variable criterion is rejected, as CIB
fails it, and otherwise a variable criterion with an Object value is unsupported, as CIB rolls it back; under
`modeledKey`, which reads a criterion only as a modeled key, a target other than a Process variable is unsupported. -/
def ReadingRefuses (correlation : MessageCorrelation) (startOnly : Bool) (criteria : List CorrelationMatch)
    (failure : Failure) : Prop :=
  match correlation with
  | .apiCriteria =>
    (startOnly = true ∧ (∃ criterion ∈ criteria, NamesVariable criterion) ∧ failure = .rejected "criteria-start-only") ∨
    (¬ (startOnly = true ∧ ∃ criterion ∈ criteria, NamesVariable criterion) ∧
      (∃ criterion ∈ criteria, NamesVariable criterion ∧ ObjectValued criterion.expected) ∧
      failure = .unsupported "correlation-criterion-not-primitive")
  | .modeledKey =>
    (∃ criterion ∈ criteria, ∀ name, criterion.target ≠ .processVariable name) ∧
      failure = .unsupported "profile-message-correlation-api-criteria"

/-- The command's verdict on its criteria under the readings of the deployments it may reach, decided before any
waiting item or start is asked: `criteria-duplicate` under every reading, else the refusal of the first reading that
refuses, else none. It reads the criteria, the mode and the readings alone, so it is never read per item as no match. -/
def CommandVerdict (readings : List MessageCorrelation) (startOnly : Bool) (criteria : List CorrelationMatch) :
    Option Failure → Prop
  | some failure =>
    (Repeated criteria ∧ failure = .rejected "criteria-duplicate") ∨
    (¬ Repeated criteria ∧ ∃ earlier reading later, readings = earlier ++ reading :: later ∧
      (∀ admitted ∈ earlier, ∀ other, ¬ ReadingRefuses admitted startOnly criteria other) ∧
      ReadingRefuses reading startOnly criteria failure)
  | none => ¬ Repeated criteria ∧ ∀ reading ∈ readings, ∀ failure, ¬ ReadingRefuses reading startOnly criteria failure

/-- The verdict of criteria that reach a root Message start under `reading`: under `apiCriteria` a business-key or
process-instance criterion is unsupported, since CIB starts under the key or ignores the instance, which the kernel
reproduces neither; variable criteria pass; under `modeledKey` a start reads no criterion. -/
def StartVerdict : MessageCorrelation → List CorrelationMatch → Option Failure → Prop
  | .apiCriteria, criteria, some failure =>
    (∃ criterion ∈ criteria, ¬ NamesVariable criterion) ∧ failure = .unsupported "start-criterion-not-variable"
  | .apiCriteria, criteria, none => ∀ criterion ∈ criteria, NamesVariable criterion
  | .modeledKey, _, verdict => verdict = none

/-- A start a publication's criteria reached installs nothing of them: the started instance's root holds only what the
start writes, its delivered variables and its payload by the catch rule (`written`), since CIB uses a variable criterion
only to seek a waiting execution and starts with the delivered variables alone. -/
def StartInstallsOnly (written : List (String × Value)) (started : State) (root : ScopeOccurrenceId) : Prop :=
  ∀ entries, started.variables[root]? = some entries → ∀ name value, entries[name]? = some value → (name, value) ∈ written

/-! ## A modeled key's value -/

/-- The verdict on a modeled key evaluated when a delivery is matched (`messageCorrelation = modeledKey`): a non-empty
String is the key; an empty String, another value and an unbound variable, BPMN's uninitialized key (§8.4.2), lie
outside the key domain and are `unsupported`, never a mismatch or a semantic failure; any other evaluation failure
rolls the command back, and an unsupported evaluation stays unsupported. -/
def KeyVerdict (evaluation : Evaluation) (verdict : Except Failure String) : Prop :=
  match evaluation with
  | .value value =>
    match value with
    | .string key =>
      (key ≠ "" ∧ verdict = .ok key) ∨ (key = "" ∧ verdict = .error (.unsupported "correlation-key-empty"))
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .stringList _ | .list _ | .map _
    | .opaque _ =>
      verdict = .error (.unsupported "correlation-key-type")
  | .failure code =>
    (code = "unknown-variable" ∧ verdict = .error (.unsupported "correlation-key-unbound")) ∨
      (code ≠ "unknown-variable" ∧ verdict = .error (.rolledBack code))
  | .unsupported code => verdict = .error (.unsupported code)
  | .request request => verdict = .error (.request request)

/-! ## Non-vacuity

A root scope occurrence whose instance has business key `k` and variable `order = 7`, and a waiting item's scope
occurrence of `Sub` below it holding `step = "a"`. -/

def root : ScopeOccurrenceId := .ofSegments []
def inner : ScopeOccurrenceId := .ofSegments [{ element := ⟨"Sub"⟩, ordinal := 0 }]

def rootScope : ScopeOccurrence := { id := root, element := none, position := 0 }
def innerScope : ScopeOccurrence := { id := inner, element := some ⟨"Sub"⟩, position := 0 }
def rootData : InstanceData := { businessKey := some "k" }

/-- The witness's scope map, named so that a simp set unfolding its entries leaves it whole. -/
def waitingScopes : ScopeMap := Laws.State.ofScopes [rootScope, innerScope]

@[simp] theorem mem_waitingScopes {x : ScopeOccurrence} : x ∈ scopeList waitingScopes ↔ x = rootScope ∨ x = innerScope := by
  rw [waitingScopes, Laws.State.mem_ofScopes (by simp [rootScope, innerScope, root, inner,
    Laws.State.ScopeOccurrenceId.ofSegments_inj])]
  simp

/- The witnesses read their scopes through the scope map's list view. -/
attribute [local simp] Laws.State.scopes_eq

def waiting : State :=
  { instanceId := "p", scopeMap := waitingScopes
    variables := (∅ : TreeMap ScopeOccurrenceId Variables compare).insert root ((∅ : Variables).insert "order" (.int 7 .unknown))
      |>.insert inner ((∅ : Variables).insert "step" (.string "a"))
    slots := { instances := (∅ : TreeMap ScopeOccurrenceId InstanceData compare).insert root rootData } }

def orderIs (value : Value) : CorrelationMatch := { target := .processVariable "order", expected := value }
def stepIs (value : Value) : CorrelationMatch := { target := .localVariable "step", expected := value }
def keyIs (key : String) : CorrelationMatch := { target := .businessKey, expected := .string key }

theorem waiting_inner : waiting.variables[inner]? = some ((∅ : Variables).insert "step" (.string "a")) :=
  Std.ExtTreeMap.getElem?_insert_self

theorem waiting_root : waiting.variables[root]? = some ((∅ : Variables).insert "order" (.int 7 .unknown)) := by
  have apart : compare inner root ≠ .eq := by
    rw [Ne, Std.LawfulEqCmp.compare_eq_iff_eq]; simp [inner, root, Laws.State.ScopeOccurrenceId.ofSegments_inj]
  simp only [waiting]
  rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right apart, Std.ExtTreeMap.getElem?_insert_self]

theorem root_of_inner : RootOf waiting inner root := by
  refine ⟨.parent innerScope root root (by simp [waiting]) (by simp [innerScope, inner, root]) (.refl _),
    ⟨rootScope, by simp [waiting], rfl, .inl (by simp [rootScope, root])⟩, ?_⟩
  intro nearer _ _ ⟨scope, member, same, kind⟩
  simp only [waiting, Laws.State.scopes_eq, mem_waitingScopes] at member
  rcases member with rfl | rfl
  · exact same.symm
  · simp [innerScope, inner] at kind

theorem conjunction_accepts : Accepts waiting inner root "p" [orderIs (.int 7 .unknown), stepIs (.string "a"), keyIs "k"] true := by
  simp only [Accepts, true_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨_, waiting_root, by simp [orderIs]⟩, ⟨_, waiting_inner, by simp [stepIs]⟩, ⟨rootData, "k", Std.ExtTreeMap.getElem?_insert_self, rfl, rfl⟩⟩

theorem empty_accepts : Accepts waiting inner root "p" [] true := by
  simp [Accepts]

/-- `41` is not `"41"`: a value of another kind matches nothing. -/
theorem other_kind_rejected : ¬ CriterionHolds waiting inner root "p" (orderIs (.string "7")) := by
  rintro ⟨entries, found, entry⟩
  obtain rfl := Option.some.inj (waiting_root.symm.trans found)
  simp [orderIs] at entry

/-- A local criterion reads the waiting item's own scope, never an enclosing one. -/
theorem enclosing_local_rejected : ¬ CriterionHolds waiting inner root "p" { target := .localVariable "order", expected := .int 7 .unknown } := by
  rintro ⟨entries, found, entry⟩
  obtain rfl := Option.some.inj (waiting_inner.symm.trans found)
  simp at entry

theorem one_failing_rejects : ¬ Accepts waiting inner root "p" [orderIs (.int 7 .unknown), stepIs (.string "b")] true := by
  intro accepts
  have := (accepts.mp rfl) (stepIs (.string "b")) (by simp)
  obtain ⟨entries, found, entry⟩ := this
  obtain rfl := Option.some.inj (waiting_inner.symm.trans found)
  simp [stepIs] at entry

theorem duplicate_first :
    CommandVerdict [.apiCriteria] true [orderIs (.int 1 .unknown), orderIs (.int 2 .unknown)] (some (.rejected "criteria-duplicate")) :=
  .inl ⟨by simp [Repeated, orderIs], rfl⟩

theorem start_only_rejected :
    CommandVerdict [.apiCriteria] true [orderIs (.int 1 .unknown)] (some (.rejected "criteria-start-only")) :=
  .inr ⟨by simp [Repeated], [], .apiCriteria, [], rfl, by simp, .inl ⟨rfl, ⟨orderIs (.int 1 .unknown), by simp, trivial⟩, rfl⟩⟩

theorem object_value_unsupported :
    CommandVerdict [.apiCriteria] false [orderIs (.list [])] (some (.unsupported "correlation-criterion-not-primitive")) :=
  .inr ⟨by simp [Repeated], [], .apiCriteria, [], rfl, by simp,
    .inr ⟨by simp, ⟨orderIs (.list []), by simp, trivial, trivial⟩, rfl⟩⟩

theorem modeled_key_reading :
    CommandVerdict [.modeledKey] false [keyIs "k"] (some (.unsupported "profile-message-correlation-api-criteria")) :=
  .inr ⟨by simp [Repeated], [], .modeledKey, [], rfl, by simp, ⟨⟨keyIs "k", by simp, fun _ => by simp [keyIs]⟩, rfl⟩⟩

theorem primitive_variables_pass : CommandVerdict [.apiCriteria] false [orderIs (.int 1 .unknown), stepIs (.null .untyped)] none := by
  refine ⟨by simp [Repeated, orderIs, stepIs], ?_⟩
  intro reading member failure refuses
  simp only [List.mem_singleton] at member
  subst member
  rcases refuses with ⟨startOnly, _⟩ | ⟨_, ⟨criterion, inList, _, objectValued⟩, _⟩
  · simp at startOnly
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl <;> simp [ObjectValued, orderIs, stepIs] at objectValued

/-- A start-only publication's variable criterion is never passed through to the start. -/
theorem start_only_passing_rejected : ¬ CommandVerdict [.apiCriteria] true [orderIs (.int 1 .unknown)] none := by
  rintro ⟨_, admitted⟩
  exact admitted .apiCriteria (by simp) _ (.inl ⟨rfl, ⟨orderIs (.int 1 .unknown), by simp, trivial⟩, rfl⟩)

theorem start_takes_variables : StartVerdict .apiCriteria [orderIs (.int 1 .unknown)] none := by
  simp [StartVerdict, NamesVariable, orderIs]

theorem start_key_unsupported : StartVerdict .apiCriteria [keyIs "k"] (some (.unsupported "start-criterion-not-variable")) :=
  ⟨⟨keyIs "k", by simp, by simp [NamesVariable, keyIs]⟩, rfl⟩

theorem start_key_passing_rejected : ¬ StartVerdict .apiCriteria [keyIs "k"] none := by
  simp [StartVerdict, NamesVariable, keyIs]

/-- The criterion `order = 1` reached the start; the instance holds only its delivered variable `amount`. -/
def started : State :=
  { waiting with
    variables := (∅ : TreeMap ScopeOccurrenceId Variables compare).insert root ((∅ : Variables).insert "amount" (.int 3 .unknown)) }

theorem start_installs_delivered : StartInstallsOnly [("amount", .int 3 .unknown)] started root := by
  intro entries found name value held
  obtain rfl := Option.some.inj ((Std.ExtTreeMap.getElem?_insert_self (t := ∅)).symm.trans found)
  simp only [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, Std.ExtTreeMap.getElem?_empty] at held
  split at held
  · next same => cases held; subst same; simp
  · cases held

theorem criterion_installed_rejected :
    ¬ StartInstallsOnly [("amount", .int 3 .unknown)]
      { started with
        variables := (∅ : TreeMap ScopeOccurrenceId Variables compare).insert root ((∅ : Variables).insert "order" (.int 1 .unknown)) } root :=
  fun only => by
    simpa using only _ Std.ExtTreeMap.getElem?_insert_self "order" (.int 1 .unknown) Std.ExtTreeMap.getElem?_insert_self

theorem unbound_key_unsupported :
    KeyVerdict (.failure "unknown-variable") (.error (.unsupported "correlation-key-unbound")) :=
  .inl ⟨rfl, rfl⟩

theorem bound_key_taken : KeyVerdict (.value (.string "o-7")) (.ok "o-7") :=
  .inl ⟨by decide +kernel, rfl⟩

/-- An unbound key read as a semantic failure, as the kernel once answered, is rejected. -/
theorem unbound_failure_rejected :
    ¬ KeyVerdict (.failure "unknown-variable") (.error (.semanticFailure .model "unknown-variable")) := by
  simp [KeyVerdict]

/-- An unbound key read as a mismatch, a key that matches nothing, is rejected. -/
theorem unbound_mismatch_rejected :
    ¬ KeyVerdict (.failure "unknown-variable") (.error (.rejected "message-correlation-mismatch")) := by
  simp [KeyVerdict]

end Kernel.Laws.Correlation
