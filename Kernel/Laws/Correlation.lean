module

public import Kernel.Hooks
public import Kernel.State.Criteria
public import Kernel.Laws.Hooks
public import Kernel.Laws.State.Chain
public import Kernel.Feature.Correlation
import all Kernel.Feature.Correlation

/-! # Laws of API correlation criteria

The rules of [CIB-EXT-0025](../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0025--message-correlation-by-api-criteria-and-delivered-variables)
and of the [subscriptions semantics](../../docs/kernel/semantics/SUBSCRIPTIONS-SEMANTICS-SPEC.md#messages) for a
delivery's or publication's API criteria, independent of `Kernel.Feature.Correlation` and `Kernel.State.Criteria` but for
the theorems that the kernel's variable criteria are the law's, which are stated of that evaluator: what
one criterion means for a waiting item, that the criteria form a conjunction, which criteria the command is refused for
before any waiting item or start is asked, which a start refuses, that a criterion reaching a start installs
nothing, the verdict on a modeled key's value and which open items refuse a publication for one
([population semantics](../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#message-key-correlation)). Nothing executable imports this module.

Each law is followed by its non-vacuity witness: values that satisfy it and, where the law could otherwise hold of
everything, values that violate it.
-/

@[expose] public section

namespace Kernel.Laws.Correlation

open Kernel
open Kernel.Laws.State (InstanceRoot Within)

/-! ## What a criterion means -/

/-- Two values a variable criterion compares as equal: of one kind and with one value, so `41` is not `"41"`. An
Integer's class and a null's declared type take no part (CIB-LIM-0040), and no other kind is ever equal to anything. -/
def Alike (held expected : Value) : Prop :=
  (∃ one other, held = .null one ∧ expected = .null other) ∨ (∃ value, held = .bool value ∧ expected = .bool value) ∨
    (∃ value one other, held = .int value one ∧ expected = .int value other) ∨
    ∃ value, held = .string value ∧ expected = .string value

/-- `owner`'s own variables bind `name` to a value alike `expected`: a variable of an enclosing scope never counts, and
an absent name matches nothing. -/
def Binds (s : State) (owner : ScopeOccurrenceId) (name : String) (expected : Value) : Prop :=
  ∃ entries, s.variables[owner]? = some entries ∧ ∃ held, entries[name]? = some held ∧ Alike held expected

/-- `owner` is the waiting `item`'s own scope occurrence: the one an Event Sub-Process start waits in, and for every
other wait one its holder owns and no called instance roots, the holder being the occurrence the item hangs on, a
boundary's host or an arm's gateway, else the one it waits for. A holder that owns none has no local variables. -/
def HoldsWait (s : State) (item : OpenItem) (owner : ScopeOccurrenceId) : Prop :=
  (item.passive = true ∧ owner = item.scope) ∨
    (item.passive = false ∧ ∃ entry ∈ s.scopes, entry.id = owner ∧
      entry.occurrence = some (item.attachedTo.getD item.id.occurrence) ∧ entry.calledInstance = none)

/-- What one criterion means for the waiting `item` of the instance rooted at `root`, whose public identifier is
`publicId`: a Process variable some scope occurrence of the instance holds, never one of a called or calling instance;
a local variable the item's own scope occurrence holds (`HoldsWait`); the instance's own business key; or its public
identifier. A null matches only a present null. The values compared are primitive, since a command whose variable
criterion is not is refused first. -/
def CriterionHolds (s : State) (item : OpenItem) (root : ScopeOccurrenceId) (publicId : String)
    (criterion : CorrelationMatch) : Prop :=
  match criterion.target with
  | .processVariable name => ∃ owner, InstanceRoot s owner root ∧ Binds s owner name criterion.expected
  | .localVariable name => ∃ owner, HoldsWait s item owner ∧ Binds s owner name criterion.expected
  | .businessKey => ∃ data key, s.slots.instances[root]? = some data ∧ data.businessKey = some key ∧
      criterion.expected = .string key
  | .processInstance => criterion.expected = .string publicId

/-- The criteria form a conjunction, each met on its own, the empty list matching every item. -/
def Accepts (s : State) (item : OpenItem) (root : ScopeOccurrenceId) (publicId : String) (criteria : List CorrelationMatch)
    (accepted : Bool) : Prop :=
  accepted = true ↔ ∀ criterion ∈ criteria, CriterionHolds s item root publicId criterion

/-! ## The kernel's variable criteria are the law's

`Kernel.Feature.Correlation.criterionHolds` meets a variable criterion by the rules above. A local criterion is met
exactly in the scope occurrence the kernel reads for the item, which is one the law names and there whenever the law
names any. That the law names no second one is not proved: that an occurrence owns at most one scope occurrence no
called instance roots is no invariant's clause. No theorem states the business key's or the public identifier's
comparison, or that the kernel requires every criterion (`Accepts`). -/

/-- The kernel's comparison is `Alike`. -/
theorem sameKindAndValue_iff (held expected : Value) :
    Feature.Correlation.sameKindAndValue held expected = true ↔ Alike held expected := by
  constructor
  · intro same
    cases held <;> cases expected <;>
      simp only [Feature.Correlation.sameKindAndValue, beq_iff_eq, Bool.false_eq_true] at same <;>
      first
      | exact .inl ⟨_, _, rfl, rfl⟩
      | (subst same; exact .inr (.inl ⟨_, rfl, rfl⟩))
      | (subst same; exact .inr (.inr (.inl ⟨_, _, _, rfl, rfl⟩)))
      | (subst same; exact .inr (.inr (.inr ⟨_, rfl, rfl⟩)))
  · rintro (⟨_, _, both⟩ | ⟨_, both⟩ | ⟨_, _, _, both⟩ | ⟨_, both⟩) <;>
      obtain ⟨rfl, rfl⟩ := both <;> simp [Feature.Correlation.sameKindAndValue]

/-- The kernel's pass over the variable sets finds a set it reads that binds the name to a value alike the expected one. -/
theorem scan_iff (s : State) (name : String) (expected : Value) (reads : ScopeOccurrenceId → Bool) :
    (s.variables.toList.any fun entry =>
        (entry.2[name]?).any (Feature.Correlation.sameKindAndValue · expected) && reads entry.1) = true ↔
      ∃ owner, reads owner = true ∧ Binds s owner name expected := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨owner, own⟩, inside, met⟩
    simp only [Bool.and_eq_true] at met
    obtain ⟨held, found, same⟩ := (Option.any_eq_true _ _).mp met.1
    exact ⟨owner, met.2, own, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside, held, found,
      (sameKindAndValue_iff held expected).mp same⟩
  · rintro ⟨owner, read, binds⟩
    obtain ⟨own, inside, bound⟩ := binds
    obtain ⟨held, found, alike⟩ := bound
    refine ⟨(owner, own), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr inside, ?_⟩
    simp only [Bool.and_eq_true]
    exact ⟨(Option.any_eq_true _ _).mpr ⟨held, found, (sameKindAndValue_iff held expected).mpr alike⟩, read⟩

/-- **A Process variable criterion holds in the kernel exactly when the law says so**, in a well-formed state and at the
instance root the kernel finds. -/
theorem processVariable_iff {program : Program} {s : State} (formed : Laws.State.WellFormed program s) (item : OpenItem)
    (name : String) (expected : Value) (publicId : String) :
    Feature.Correlation.criterionHolds s item { target := .processVariable name, expected } = true ↔
      CriterionHolds s item (s.instanceRoot item.scope) publicId { target := .processVariable name, expected } := by
  have standing : ∀ {owner : ScopeOccurrenceId} {own : Variables}, s.variables[owner]? = some own →
      InstanceRoot s owner (s.instanceRoot owner) := fun {owner own} found =>
    Laws.State.instanceRoot_spec formed
      (formed.owned.variableScopes owner (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)))
  refine (scan_iff s name expected (Feature.Correlation.criterionReads s item (.processVariable name))).trans ?_
  constructor
  · rintro ⟨owner, read, binds⟩
    obtain ⟨own, found, bound⟩ := binds
    have read : (s.instanceRoot owner == s.instanceRoot item.scope) = true := read
    have same := beq_iff_eq.mp read
    have at_ : InstanceRoot s owner (s.instanceRoot item.scope) := by rw [← same]; exact standing found
    exact ⟨owner, at_, own, found, bound⟩
  · rintro ⟨owner, at_, binds⟩
    obtain ⟨own, found, bound⟩ := binds
    have read : (s.instanceRoot owner == s.instanceRoot item.scope) = true :=
      beq_iff_eq.mpr (Laws.State.InstanceRoot.unique formed (standing found) at_)
    exact ⟨owner, read, own, found, bound⟩

/-- **A local criterion holds in the kernel exactly when the one scope occurrence it reads for the item binds it.** -/
theorem localVariable_iff (s : State) (item : OpenItem) (name : String) (expected : Value) :
    Feature.Correlation.criterionHolds s item { target := .localVariable name, expected } = true ↔
      ∃ owner, Feature.Correlation.waitScope? s item = some owner ∧ Binds s owner name expected := by
  refine (scan_iff s name expected (Feature.Correlation.criterionReads s item (.localVariable name))).trans ?_
  constructor
  · rintro ⟨owner, read, bound⟩
    have read : (Feature.Correlation.waitScope? s item == some owner) = true := read
    exact ⟨owner, beq_iff_eq.mp read, bound⟩
  · rintro ⟨owner, own, bound⟩
    have read : (Feature.Correlation.waitScope? s item == some owner) = true := beq_iff_eq.mpr own
    exact ⟨owner, read, bound⟩

/-- The scope occurrence the kernel reads for a local criterion is the item's own by the law. -/
theorem waitScope?_holds {s : State} {item : OpenItem} {owner : ScopeOccurrenceId}
    (own : Feature.Correlation.waitScope? s item = some owner) : HoldsWait s item owner := by
  unfold Feature.Correlation.waitScope? at own
  split at own
  · next passive => exact .inl ⟨passive, (Option.some.inj own).symm⟩
  · next active =>
    obtain ⟨entry, ⟨inside, owned, uncalled⟩, named⟩ := Laws.State.localScope?_owned own
    exact .inr ⟨by simpa using active, entry, inside, named, owned, uncalled⟩

/-- In a well-formed state the kernel reads a scope occurrence for the item exactly when the law names one, so a wait
with variables of its own is never read as one without. -/
theorem waitScope?_isSome_iff {program : Program} {s : State} (formed : Laws.State.WellFormed program s) (item : OpenItem) :
    (Feature.Correlation.waitScope? s item).isSome = true ↔ ∃ owner, HoldsWait s item owner := by
  constructor
  · intro found
    obtain ⟨owner, own⟩ := Option.isSome_iff_exists.mp found
    exact ⟨owner, waitScope?_holds own⟩
  · rintro ⟨owner, ⟨passive, _⟩ | ⟨active, entry, inside, named⟩⟩
    · simp [Feature.Correlation.waitScope?, passive]
    · rw [Feature.Correlation.waitScope?, ite_eq_right (by simp [active])]
      exact (Laws.State.localScope?_isSome_iff formed.owners).mpr ⟨entry, inside, named.2⟩

/-- **A local criterion the kernel meets holds by the law**: the scope occurrence it read is the item's own. -/
theorem localVariable_holds {s : State} {item : OpenItem} {name : String} {expected : Value} {root : ScopeOccurrenceId}
    {publicId : String}
    (met : Feature.Correlation.criterionHolds s item { target := .localVariable name, expected } = true) :
    CriterionHolds s item root publicId { target := .localVariable name, expected } := by
  obtain ⟨owner, own, bound⟩ := (localVariable_iff s item name expected).mp met
  exact ⟨owner, waitScope?_holds own, bound⟩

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

/-- The verdict on a modeled key evaluated at a commit and when a delivery is matched (`messageCorrelation =
modeledKey`): a non-empty String is the key; an empty String, another value and an unbound variable lie outside the key
domain and are `unsupported`, never a mismatch or a semantic failure; any other evaluation failure rolls the command
back, and an unsupported evaluation stays unsupported. An unbound variable is not read as the key BPMN calls not yet
initialized (§8.4.2), which the first Message would set: the state does not tell a key never set from one whose
variable was removed. -/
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

/-! ## Which waits refuse a publication -/

/-- Two contexts that read the keys of the element `id`'s wait alike: of one program, with one reading of an Event
Sub-Process's start, whose evaluators answer the same for every key the wait's subscription models. -/
structure KeysAlike (one other : Ctx) (id : ElementId) : Prop where
  program : one.program = other.program
  eventStart : one.eventStart = other.eventStart
  keys : ∀ subscription, subscription? one id = some subscription → ∀ criterion ∈ subscription.trigger.modeledKeys,
    ∀ context, one.evaluate context criterion.value = other.evaluate context criterion.value

/-- A wait that models a key is refused for its keys alone: whatever admitted criteria it is asked with
(`criteriaRefusal`), the failure is the one evaluating the keys gives. -/
theorem keys_refuse {one other : Ctx} {context : EvalContext} {bound : List CorrelationCriterion}
    {first second : List CorrelationMatch} {failure : Failure} (keyed : bound ≠ [])
    (alike : ∀ criterion ∈ bound, one.evaluate context criterion.value = other.evaluate context criterion.value)
    (admitted : criteriaRefusal [.modeledKey] false first = none)
    (admitted' : criteriaRefusal [.modeledKey] false second = none)
    (refused : Feature.Correlation.correlationMatches one context bound first = .error failure) :
    Feature.Correlation.correlationMatches other context bound second = .error failure := by
  have same : ∀ bound : List CorrelationCriterion,
      (∀ criterion ∈ bound, one.evaluate context criterion.value = other.evaluate context criterion.value) →
        bound.mapM (Feature.Correlation.keyValue one context) = bound.mapM (Feature.Correlation.keyValue other context) := by
    intro bound
    induction bound with
    | nil => exact fun _ => rfl
    | cons criterion rest next =>
      intro alike
      rw [List.mapM_cons, List.mapM_cons, next fun other inside => alike other (List.mem_cons_of_mem _ inside)]
      unfold Feature.Correlation.keyValue
      rw [alike criterion List.mem_cons_self]
  have keyed : bound.isEmpty = false := List.isEmpty_eq_false_iff.mpr keyed
  unfold Feature.Correlation.correlationMatches at refused ⊢
  rw [same bound alike] at refused
  cases evaluated : bound.mapM (Feature.Correlation.keyValue other context) with
  | error found =>
    rw [evaluated, admitted, keyed] at refused
    rw [admitted', keyed]
    exact refused
  | ok keys =>
    rw [evaluated, admitted, keyed] at refused
    simp only [bind, Except.bind, pure, Except.pure, Bool.false_and, Bool.false_eq_true, ite_false] at refused
    split at refused <;> cases refused

/-- **Which open items refuse a publication the command admits**: one whose subscription models a key, for that key, and
an item no element declares a wait for (`message-wait-without-subscription`), on whichever criteria and in whichever
context that reads the keys alike. No other open item refuses one, so a wait `Hooks.correlates` learns to refuse for any
other reason fails here. -/
theorem correlates_refused {one other : Ctx} {item : OpenItem} {channel : MessageChannel}
    {first second : List CorrelationMatch} {state : State} {failure : Failure} (alike : KeysAlike one other item.element)
    (admitted : criteriaRefusal [one.program.options.messageCorrelation] false first = none)
    (admitted' : criteriaRefusal [one.program.options.messageCorrelation] false second = none)
    (refused : Feature.Correlation.correlates one item channel first state = .error failure) :
    item.kind.view.channel = some channel ∧
      Feature.Correlation.correlates other item channel second state = .error failure ∧
      (failure = .semanticFailure .invariant "message-wait-without-subscription" ∨
        ∃ subscription, subscription? one item.element = some subscription ∧ subscription.trigger.modeledKeys ≠ []) := by
  unfold Feature.Correlation.correlates at refused ⊢
  rw [← Laws.Hooks.subscription?_congr alike.program alike.eventStart, ← alike.program]
  cases waits : item.kind.view.channel with
  | none => rw [waits] at refused; cases refused
  | some channel' =>
    by_cases apart : channel' = channel
    case neg =>
      rw [waits] at refused
      split at refused
      · rename_i held _ same _
        obtain rfl := Option.some.inj same
        simp [apart] at refused
      · rename_i held same _
        obtain rfl := Option.some.inj same
        simp [apart] at refused
      · cases refused
    subst apart
    refine ⟨rfl, ?_⟩
    have here : (channel' != channel') = false := bne_self_eq_false _
    cases subscribed : subscription? one item.element with
    | none =>
      rw [waits, subscribed] at refused
      simp only [Option.map_none, here, Bool.false_eq_true, ite_false] at refused ⊢
      split at refused
      · exact ⟨refused, .inl (Except.error.inj refused).symm⟩
      · split at refused
        · cases refused
        · split at refused
          · cases refused
          · rename_i mode
            rw [mode] at admitted
            unfold Feature.Correlation.criteriaHold at refused
            rw [admitted] at refused
            cases refused
    | some subscription =>
      rw [waits, subscribed] at refused
      simp only [Option.map_some, here, Bool.false_eq_true, ite_false] at refused ⊢
      split at refused
      · cases refused
      · rename_i keyed
        simp only [keyed, Bool.false_eq_true, ite_false]
        unfold Feature.Correlation.correlationAccepts at refused ⊢
        rw [← alike.program]
        cases mode : one.program.options.messageCorrelation with
        | apiCriteria =>
          rw [mode] at refused admitted
          unfold Feature.Correlation.criteriaHold at refused
          dsimp only at refused
          rw [admitted] at refused
          cases refused
        | modeledKey =>
          rw [mode] at refused admitted admitted' keyed
          have keyed : subscription.trigger.modeledKeys ≠ [] := fun none_ => keyed (by rw [none_]; rfl)
          exact ⟨keys_refuse keyed (fun criterion inside => alike.keys _ subscribed criterion inside _) admitted admitted' refused,
            .inr ⟨subscription, rfl, keyed⟩⟩

/-! ## Non-vacuity

A root scope occurrence whose instance has business key `k` and variables `order = 7` and `note = "r"`, and below it
the scope occurrence of `Sub` holding `step = "a"` and `note = "s"`, with three waits: an Event Sub-Process start inside
`Sub`, a boundary of `Sub` and a catch inside `Sub`, which owns no scope occurrence. -/

def root : ScopeOccurrenceId := .ofSegments []
def inner : ScopeOccurrenceId := .ofSegments [{ element := ⟨"Sub"⟩, ordinal := 0 }]

def rootScope : ScopeOccurrence := { id := root, element := none, position := 0 }
def subKey : OccurrenceId := { scope := root, element := ⟨"Sub"⟩, ordinal := 0 }
def innerScope : ScopeOccurrence := { id := inner, element := some ⟨"Sub"⟩, position := 0, occurrence := some subKey }
def rootData : InstanceData := { businessKey := some "k" }

/-- The witness's scope map, named so that a simp set unfolding its entries leaves it whole. -/
def waitingScopes : ScopeMap := Laws.State.ofScopes [rootScope, innerScope]

@[simp] theorem mem_waitingScopes {x : ScopeOccurrence} : x ∈ scopeList waitingScopes ↔ x = rootScope ∨ x = innerScope := by
  rw [waitingScopes, Laws.State.mem_ofScopes (by simp [rootScope, innerScope, root, inner,
    Laws.State.ScopeOccurrenceId.ofSegments_inj])]
  simp

/- The witnesses read their scopes through the scope map's list view. -/
attribute [local simp] Laws.State.scopes_eq

def rootVariables : Variables := (∅ : Variables).insert "order" (.int 7 .unknown) |>.insert "note" (.string "r")
def innerVariables : Variables := (∅ : Variables).insert "step" (.string "a") |>.insert "note" (.string "s")

def waiting : State :=
  { instanceId := "p", scopeMap := waitingScopes
    variables := (∅ : TreeMap ScopeOccurrenceId Variables compare).insert root rootVariables
      |>.insert inner innerVariables
    slots := { instances := (∅ : TreeMap ScopeOccurrenceId InstanceData compare).insert root rootData } }

def orderIs (value : Value) : CorrelationMatch := { target := .processVariable "order", expected := value }
def stepIs (value : Value) : CorrelationMatch := { target := .localVariable "step", expected := value }
def noteIs (value : Value) : CorrelationMatch := { target := .processVariable "note", expected := value }
def keyIs (key : String) : CorrelationMatch := { target := .businessKey, expected := .string key }

/-- The start of an Event Sub-Process of `Sub`, a boundary of `Sub`, and a catch inside `Sub`. -/
def startWait (kind : OpenKind) : OpenItem :=
  { id := ⟨{ scope := inner, element := ⟨"Lost"⟩, ordinal := 0 }, .subscription, 0⟩, position := 1, kind
    element := ⟨"Lost"⟩, scope := inner, site := .start }
def boundaryWait (kind : OpenKind) : OpenItem :=
  { id := ⟨{ scope := root, element := ⟨"Stopped"⟩, ordinal := 0 }, .subscription, 0⟩, position := 1, kind
    element := ⟨"Stopped"⟩, scope := root, site := .boundary subKey }
def catchWait (kind : OpenKind) : OpenItem :=
  { id := ⟨{ scope := inner, element := ⟨"Await"⟩, ordinal := 0 }, .wait, 0⟩, position := 1, kind
    element := ⟨"Await"⟩, scope := inner }

theorem waiting_inner : waiting.variables[inner]? = some innerVariables :=
  Std.ExtTreeMap.getElem?_insert_self

theorem waiting_root : waiting.variables[root]? = some rootVariables := by
  have apart : compare inner root ≠ .eq := by
    rw [Ne, Std.LawfulEqCmp.compare_eq_iff_eq]; simp [inner, root, Laws.State.ScopeOccurrenceId.ofSegments_inj]
  simp only [waiting]
  rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right apart, Std.ExtTreeMap.getElem?_insert_self]

theorem uncalled (scope : ScopeOccurrenceId) : ¬ Laws.State.CalledRoot waiting scope := by
  rintro ⟨entry, member, _, called⟩
  simp only [waiting, Laws.State.scopes_eq, mem_waitingScopes] at member
  rcases member with rfl | rfl <;> simp [rootScope, innerScope] at called

theorem root_of_root : InstanceRoot waiting root root :=
  ⟨.refl _, .inr Laws.State.root_eq.symm, fun nearer _ _ called => absurd called (uncalled nearer)⟩

theorem root_of_inner : InstanceRoot waiting inner root :=
  ⟨.parent innerScope root root (by simp [waiting]) (by simp [innerScope, inner, root]) (.refl _),
    .inr Laws.State.root_eq.symm, fun nearer _ _ called => absurd called (uncalled nearer)⟩

theorem start_holds (kind : OpenKind) : HoldsWait waiting (startWait kind) inner :=
  .inl ⟨by simp [startWait], rfl⟩

theorem boundary_holds (kind : OpenKind) : HoldsWait waiting (boundaryWait kind) inner :=
  .inr ⟨by simp [boundaryWait], innerScope, by simp [waiting], rfl, by simp [boundaryWait, innerScope], rfl⟩

/-- A catch that owns no scope occurrence has no local variables: the enclosing scope is not its own. -/
theorem catch_holds_none (kind : OpenKind) (owner : ScopeOccurrenceId) : ¬ HoldsWait waiting (catchWait kind) owner := by
  rintro (⟨passive, _⟩ | ⟨_, entry, member, named⟩)
  · simp [catchWait] at passive
  · have owned := named.2.1
    simp only [waiting, Laws.State.scopes_eq, mem_waitingScopes] at member
    rcases member with rfl | rfl <;> simp [catchWait, rootScope, innerScope, subKey] at owned

/-- `41` is not `"41"`: a value of another kind matches nothing. -/
theorem other_kind_rejected (number : Int) (held : IntClass) (text : String) : ¬ Alike (.int number held) (.string text) := by
  simp [Alike]

/-- An Integer stored under one class matches a criterion of another. -/
theorem other_class_accepted (held expected : IntClass) : Alike (.int 7 held) (.int 7 expected) :=
  .inr (.inr (.inl ⟨7, held, expected, rfl, rfl⟩))

theorem same_text (text : String) : Alike (.string text) (.string text) :=
  .inr (.inr (.inr ⟨text, rfl, rfl⟩))

theorem order_held : Binds waiting root "order" (.int 7 .unknown) :=
  ⟨_, waiting_root, .int 7 .unknown, by
    simp only [rootVariables, Std.ExtTreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq] <;> simp,
    other_class_accepted .unknown .unknown⟩

theorem step_held : Binds waiting inner "step" (.string "a") :=
  ⟨_, waiting_inner, .string "a", by
    simp only [innerVariables, Std.ExtTreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq] <;> simp, same_text "a"⟩

theorem conjunction_accepts (kind : OpenKind) :
    Accepts waiting (startWait kind) root "p" [orderIs (.int 7 .unknown), stepIs (.string "a"), keyIs "k"] true := by
  simp only [Accepts, true_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨root, root_of_root, order_held⟩, ⟨inner, start_holds kind, step_held⟩,
    ⟨rootData, "k", Std.ExtTreeMap.getElem?_insert_self, rfl, rfl⟩⟩

theorem empty_accepts (kind : OpenKind) : Accepts waiting (catchWait kind) root "p" [] true := by
  simp [Accepts]

/-- One name held in two scope occurrences of the instance matches with either value. -/
theorem either_scope_accepted (kind : OpenKind) : CriterionHolds waiting (catchWait kind) root "p" (noteIs (.string "r")) ∧
    CriterionHolds waiting (catchWait kind) root "p" (noteIs (.string "s")) :=
  ⟨⟨root, root_of_root, _, waiting_root, _, by simp [rootVariables], same_text "r"⟩,
    ⟨inner, root_of_inner, _, waiting_inner, _, by simp [innerVariables], same_text "s"⟩⟩

/-- A boundary's local criterion reads its host's own scope occurrence. -/
theorem host_local_accepted (kind : OpenKind) :
    CriterionHolds waiting (boundaryWait kind) root "p" (stepIs (.string "a")) :=
  ⟨inner, boundary_holds kind, step_held⟩

/-- The kernel meets a local criterion: an Event Sub-Process start's, in the scope occurrence it waits in. -/
theorem start_local_met (kind : OpenKind) :
    Feature.Correlation.criterionHolds waiting (startWait kind) (stepIs (.string "a")) = true :=
  (localVariable_iff waiting (startWait kind) "step" (.string "a")).mpr
    ⟨inner, by simp [Feature.Correlation.waitScope?, startWait], step_held⟩

/-- A catch without a scope occurrence of its own meets no local criterion, though the scope around it holds the value. -/
theorem enclosing_local_rejected (kind : OpenKind) :
    ¬ CriterionHolds waiting (catchWait kind) root "p" (stepIs (.string "a")) := by
  rintro ⟨owner, holds, _⟩
  exact catch_holds_none kind owner holds

/-- A local criterion of an Event Sub-Process start reads the scope it waits in, not the Process around it. -/
theorem outer_local_rejected (kind : OpenKind) : ¬ CriterionHolds waiting (startWait kind) root "p"
    { target := .localVariable "order", expected := .int 7 .unknown } := by
  rintro ⟨owner, holds, binds⟩
  obtain ⟨entries, found, bound⟩ := binds
  obtain ⟨held, bound, _⟩ := bound
  rcases holds with ⟨_, rfl⟩ | ⟨passive, _⟩
  · obtain rfl := Option.some.inj (waiting_inner.symm.trans found)
    simp [innerVariables] at bound
  · simp [startWait] at passive

theorem one_failing_rejects (kind : OpenKind) :
    ¬ Accepts waiting (catchWait kind) root "p" [orderIs (.int 7 .unknown), stepIs (.string "a")] true := fun accepts =>
  enclosing_local_rejected kind (accepts.mp rfl (stepIs (.string "a")) (by simp))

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
