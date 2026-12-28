module

public import Kernel.Hooks
public import Kernel.Laws.State.Derived
public import Kernel.Laws.Data.Values
public import Kernel.Laws.State.Parts
import Kernel.Laws.State.Writes
public import Kernel.Feature.Data
import all Kernel.Feature.Data
public import Kernel.Laws.Hooks

/-! # Laws of Data

The rules of the [data semantics](../../docs/kernel/semantics/DATA-SEMANTICS-SPEC.md#interpretation), independent of
`Kernel.Feature.Data`'s and `Kernel.State`'s code: a read takes the first binding of its name from the reading scope
outward, a present null included; a write goes to the nearest scope occurrence of the instance that declares the name
and touches no other frame, and an item a Scope declares is written in its declaring occurrence; a name nobody declares
is the profile's `UndeclaredWrite`; and a removal deletes the name from its nearest owner and is nothing for an
undeclared name. The value domain and how a failed mapping source reads are stated in `Kernel.Laws.Data.Values`.

The laws take the profile's choice and the process's declaration as parameters, since computing them is the IL's.
Nothing executable imports this module.

Each law is followed by its non-vacuity witness: values that satisfy it and, where the law could otherwise hold of
everything, values that violate it.
-/

@[expose] public section

namespace Kernel.Laws.Data

open Kernel
open Kernel.Laws.State (Within)

/-! ## Reads -/

/-- A read of `name` over the bindings visible from the reading scope occurrence, innermost first, gives the first
binding of the name, a present null included, and no value when none binds it (`NSD-READ-01`). -/
def Reads (visible : List (String × Value)) (name : String) (result : Option Value) : Prop :=
  (∀ value, result = some value →
    ∃ nearer rest, visible = nearer ++ (name, value) :: rest ∧ ∀ binding ∈ nearer, binding.1 ≠ name) ∧
  (result = none → ∀ binding ∈ visible, binding.1 ≠ name)

/-! ## Writes and removals -/

/-- `owner`'s own variables bind `name`. -/
def Declares (s : State) (owner : ScopeOccurrenceId) (name : String) : Prop :=
  ∃ entries, s.variables[owner]? = some entries ∧ name ∈ entries

/-- `owner` is the nearest scope occurrence from `scope` outward, within the instance rooted at `root`, that declares
`name`; a called instance's write never reaches its caller (`CVM-ISOLATE-01`). -/
def NearestOwner (s : State) (root scope : ScopeOccurrenceId) (name : String) (owner : ScopeOccurrenceId) : Prop :=
  Within s scope owner ∧ Within s owner root ∧ Declares s owner name ∧
    ∀ nearer, Within s scope nearer → Within s nearer owner → Declares s nearer name → nearer = owner

/-- `owner`'s frame exists and binds `name` to `value` alone. -/
def HoldsOnly (s : State) (owner : ScopeOccurrenceId) (name : String) (value : Value) : Prop :=
  owner ∈ s.variables ∧ ∀ entries, s.variables[owner]? = some entries → entries[name]? = some value

/-- Every frame but `owner`'s is the same before and after. -/
def OthersKept (before after : State) (owner : ScopeOccurrenceId) : Prop :=
  ∀ x, x ≠ owner → after.variables[x]? = before.variables[x]?

/-- A write of `name` from `scope` reaches the nearest owner and replaces its value there, creating no local and
touching no other frame (`NSD-WRITE-01`). -/
def WritesNearest (root scope : ScopeOccurrenceId) (name : String) (value : Value) (owner : ScopeOccurrenceId)
    (before after : State) : Prop :=
  NearestOwner before root scope name owner → HoldsOnly after owner name value ∧ OthersKept before after owner

/-- A write of a name that is no Scope's item and that no frame of the instance declares goes to the
instance root when its process declares the name
(`declared`, §10.4.1); otherwise the profile's `UndeclaredWrite` refuses it (`refused`, `undeclared-write`) or creates
it at the root as CIB does. -/
def UndeclaredWrite (declared refused : Bool) (root scope : ScopeOccurrenceId) (name : String) (value : Value)
    (before : State) (result : Except Failure State) : Prop :=
  (∀ owner, ¬ NearestOwner before root scope name owner) →
    (declared = false → refused = true → result = .error (.semanticFailure .model "undeclared-write")) ∧
    (declared = true ∨ refused = false → ∃ after, result = .ok after ∧ HoldsOnly after root name value ∧
      OthersKept before after root)

/-- A removal of `name` from `scope` deletes it from the nearest owner alone. -/
def RemovesNearest (root scope : ScopeOccurrenceId) (name : String) (owner : ScopeOccurrenceId) (before after : State) :
    Prop :=
  NearestOwner before root scope name owner →
    (∀ entries, after.variables[owner]? = some entries → name ∉ entries) ∧
    OthersKept before after owner

/-- Removing a name no frame of the instance declares changes no variable. -/
def RemovesNothing (root scope : ScopeOccurrenceId) (name : String) (before after : State) : Prop :=
  (∀ owner, ¬ NearestOwner before root scope name owner) → after.variables = before.variables

/-! ## Scope items -/

/-- The occurrence `target` is one of the Scope `element`. -/
def OccurrenceOf (s : State) (target : ScopeOccurrenceId) (element : ElementId) : Prop :=
  ∃ occurrence ∈ s.scopes, occurrence.id = target ∧ occurrence.element = some element

/-- `target` is the nearest occurrence of the Scope `element` from `scope` outward: the declaring occurrence of the items
`element` declares, for a site in `scope`. -/
def DeclaringOccurrence (s : State) (scope : ScopeOccurrenceId) (element : ElementId) (target : ScopeOccurrenceId) :
    Prop :=
  Within s scope target ∧ OccurrenceOf s target element ∧
    ∀ nearer, Within s scope nearer → Within s nearer target → OccurrenceOf s nearer element → nearer = target

/-- A write from `scope` of an item the Scope `element` declares lands in its declaring occurrence, whether that frame
binds it yet or not and whatever a nearer or outer frame binds to its identifier, and touches no other frame (BPMN 2.0.2
§10.4.1: data is referenced by element identity). -/
def WritesItem (scope : ScopeOccurrenceId) (element : ElementId) (name : String) (value : Value)
    (target : ScopeOccurrenceId) (before after : State) : Prop :=
  DeclaringOccurrence before scope element target → HoldsOnly after target name value ∧ OthersKept before after target

/-! ## The state invariant under Data's hooks

Data's share of the proof wave's state-invariant lane (P2): `Hooks.writeOutputs` and `Hooks.removeVariables` keep any
invariant `inv` that the variable operations keep, stated over `StateOps`, generic in `inv`, so the proof reads no
`Laws.State` law and no `Kernel.State` body; `Kernel.Proofs.Step` fills `StateOps` from `Laws.Step.Operations` and
`Laws.Step.StateFacts`. A write lands in a scope occurrence that stands: the writing scope occurrence for an `.own`
write, a declaring occurrence or owner a lookup found, or the instance root, the process root at worst (#121 refuses
queued work whose scope occurrence is gone). -/

/-- What Data's hooks need of the state operations they apply, for an invariant `inv`: what `inv` gives (every variable
set is housed, the process root stands), that a write to a standing scope occurrence and a removal keep `inv`, and the
invariant-free facts of the variable operations and the lookups the hooks read. -/
structure StateOps (inv : State → Prop) : Prop where
  housed : ∀ state, inv state → ∀ x ∈ state.variables, ∃ entry ∈ state.scopes, entry.id = x
  rooted : ∀ state, inv state → ∃ entry ∈ state.scopes, entry.id = State.root
  set : ∀ state target name value, inv state → (∃ entry ∈ state.scopes, entry.id = target) →
    inv (state.setVariable target name value)
  /-- A write no Conditional item is offered (`Writer.offered`). -/
  unoffered : ∀ state target name value, inv state → (∃ entry ∈ state.scopes, entry.id = target) →
    inv (state.setUnoffered target name value)
  remove : ∀ state target name, inv state → inv (state.removeVariable target name)
  record : ∀ state facts, inv state → inv (state.recordWrites facts)
  hold : ∀ state target name, inv state → inv (state.holdTransient target name)
  setFrame : ∀ (state : State) target name value, (state.setVariable target name value).scopes = state.scopes ∧
    (state.setVariable target name value).occurrences = state.occurrences ∧
    (state.setVariable target name value).openItems = state.openItems
  removeFrame : ∀ (state : State) target name, (state.removeVariable target name).scopes = state.scopes ∧
    (state.removeVariable target name).occurrences = state.occurrences ∧
    (state.removeVariable target name).openItems = state.openItems
  recordFrame : ∀ (state : State) facts, (state.recordWrites facts).scopes = state.scopes ∧
    (state.recordWrites facts).occurrences = state.occurrences ∧
    (state.recordWrites facts).openItems = state.openItems
  holdFrame : ∀ (state : State) target name, (state.holdTransient target name).scopes = state.scopes ∧
    (state.holdTransient target name).occurrences = state.occurrences ∧
    (state.holdTransient target name).openItems = state.openItems
  declaring : ∀ (state : State) scope element found, state.declaring? scope element = some found →
    ∃ entry ∈ state.scopes, entry.id = found
  owner : ∀ (state : State) scope name found, state.owner? scope name = some found → found ∈ state.variables
  instanceRoot : ∀ (state : State) scope,
    state.instanceRoot scope = State.root ∨ ∃ entry ∈ state.scopes, entry.id = state.instanceRoot scope

/-- What one write does before it sets its variable: it journals its fact, or holds the name for the transaction. -/
inductive Noted (state : State) : State → Prop where
  | recorded (facts : List WriteFact) : Noted state (state.recordWrites facts)
  | held (target : ScopeOccurrenceId) (name : String) : Noted state (state.holdTransient target name)

private theorem noted_keeps {inv : State → Prop} (ops : StateOps inv) {state noted : State} (note : Noted state noted)
    (holds : inv state) : inv noted ∧ noted.scopes = state.scopes ∧ noted.occurrences = state.occurrences ∧
      noted.openItems = state.openItems := by
  cases note with
  | recorded facts => exact ⟨ops.record _ _ holds, ops.recordFrame _ _⟩
  | held target name => exact ⟨ops.hold _ _ _ holds, ops.holdFrame _ _ _⟩

/-- One write of Data restated: where it lands (`Feature.Data.landing`), and what it does there. -/
private theorem write_ok {ctx : Ctx} {writer : Writer} {scope : ScopeOccurrenceId} {state after : State}
    {binding : String × Value} (ran : Feature.Data.write ctx writer scope state binding = .ok after) :
    ∃ target, Feature.Data.landing ctx writer.rule scope state binding.1 = .ok target ∧
      after = (if writer.transients.contains binding.1 then state.holdTransient target binding.1
        else state.recordWrite target binding.1 (some binding.2) writer.source).setVariableAs writer.offered target binding.1
          binding.2 := by
  obtain ⟨name, value⟩ := binding
  unfold Feature.Data.write at ran
  dsimp only at ran
  cases lands : Feature.Data.landing ctx writer.rule scope state name with
  | error failure =>
    simp only [lands, bind, Except.bind] at ran
    split at ran <;> cases ran
  | ok target =>
    simp only [lands, bind, Except.bind] at ran
    split at ran
    · cases ran
    · split at ran
      · cases ran
      · exact ⟨target, rfl, (Except.ok.inj ran).symm⟩

private theorem write_noted {ctx : Ctx} {writer : Writer} {scope : ScopeOccurrenceId} {state after : State}
    {binding : String × Value} (ran : Feature.Data.write ctx writer scope state binding = .ok after) :
    ∃ target noted, (Feature.Data.landing ctx writer.rule scope state binding.1 = .ok target ∧ Noted state noted) ∧
      after = noted.setVariableAs writer.offered target binding.1 binding.2 := by
  obtain ⟨target, lands, rfl⟩ := write_ok ran
  refine ⟨target, _, ⟨lands, ?_⟩, rfl⟩
  split
  · exact .held _ _
  · exact .recorded _

/-- What `Feature.Data.nameHolder` finds: the declaring occurrence of the name's item when the item's Scope has one on the way
out, else the nearest scope occurrence that binds the name. -/
private theorem nameHolder_ok {ctx : Ctx} {state : State} {scope : ScopeOccurrenceId} {name : String}
    {owner : Option ScopeOccurrenceId} (found : Feature.Data.nameHolder ctx state scope name = .ok owner) :
    owner = ((ctx.program.itemScope? name).bind (state.declaring? scope) <|> state.owner? scope name) := by
  unfold Feature.Data.nameHolder at found
  split at found
  · next unscoped => cases found; first | (simp [unscoped]; done) | (rw [unscoped]; rfl)
  · next element scoped =>
    split at found
    · next standing => cases found; first | (simp [scoped, standing]; done) | (rw [scoped, Option.bind_some, standing]; rfl)
    · cases found

/-- One write lands on a scope occurrence that stands: an outward write on an owner or an instance root, whether or not
the scope occurrence it writes from stands. -/
private theorem landing_stands {inv : State → Prop} (ops : StateOps inv) {ctx : Ctx} {rule : WriteRule}
    {scope target : ScopeOccurrenceId} {state : State} {name : String} (holds : inv state)
    (stands : rule = .own → ∃ entry ∈ state.scopes, entry.id = scope)
    (lands : Feature.Data.landing ctx rule scope state name = .ok target) : ∃ entry ∈ state.scopes, entry.id = target := by
  have root : ∃ entry ∈ state.scopes, entry.id = state.instanceRoot scope := by
    rcases ops.instanceRoot state scope with same | standing
    · rw [same]; exact ops.rooted state holds
    · exact standing
  unfold Feature.Data.landing at lands
  split at lands
  · cases lands; exact stands rfl
  · cases found : Feature.Data.nameHolder ctx state scope name with
    | error failure => simp [found, bind, Except.bind] at lands
    | ok place =>
      cases place with
      | some owner =>
        simp only [found, bind, Except.bind] at lands
        have landed : owner = target := Except.ok.inj lands
        have same := nameHolder_ok found
        rw [landed] at same
        cases item : (ctx.program.itemScope? name).bind (state.declaring? scope) with
        | some declaring =>
          rw [item] at same
          have there : target = declaring := Option.some.inj same
          obtain ⟨_, _, declared⟩ := Option.bind_eq_some_iff.mp item
          rw [there]
          exact ops.declaring _ _ _ _ declared
        | none =>
          rw [item] at same
          exact ops.housed state holds _ (ops.owner _ _ _ _ same.symm)
      | none =>
        simp only [found, bind, Except.bind] at lands
        repeat' split at lands
        all_goals first | (cases lands; exact root) | (simp at lands; done) | (simp_all; done)

private theorem assign_frame {inv : State → Prop} (ops : StateOps inv) (offered : Bool) (state : State)
    (target : ScopeOccurrenceId) (name : String) (value : Value) :
    (state.setVariableAs offered target name value).scopes = state.scopes ∧
      (state.setVariableAs offered target name value).occurrences = state.occurrences ∧
      (state.setVariableAs offered target name value).openItems = state.openItems := by
  rcases Laws.State.setVariableAs_cases state offered target name value with same | same <;> rw [same]
  · exact ops.setFrame state target name value
  · rw [Laws.State.setUnoffered_eq]; exact ⟨rfl, rfl, rfl⟩

private theorem assign_keeps {inv : State → Prop} (ops : StateOps inv) (offered : Bool) {state : State}
    {target : ScopeOccurrenceId} {name : String} {value : Value} (holds : inv state)
    (present : ∃ entry ∈ state.scopes, entry.id = target) : inv (state.setVariableAs offered target name value) := by
  rcases Laws.State.setVariableAs_cases state offered target name value with same | same <;> rw [same]
  · exact ops.set _ _ _ _ holds present
  · exact ops.unoffered _ _ _ _ holds present

/-- `Hooks.writeOutputs` of Data keeps `inv` from a scope occurrence that stands, or outward from any, and changes no
scope occurrence, occurrence or open item. -/
theorem writeOutputs_keeps {inv : State → Prop} (ops : StateOps inv) {ctx : Ctx} {scope : ScopeOccurrenceId}
    {writes : List (String × Value)} {writer : Writer} {state after : State} (holds : inv state)
    (stands : writer.rule = .own → ∃ entry ∈ state.scopes, entry.id = scope)
    (ran : Feature.Data.writeOutputs ctx scope writes writer state = .ok after) :
    inv after ∧ after.scopes = state.scopes ∧ after.occurrences = state.occurrences ∧ after.openItems = state.openItems := by
  unfold Feature.Data.writeOutputs at ran
  induction writes generalizing state with
  | nil => simp only [List.foldlM_nil, pure, Except.pure] at ran; cases ran; exact ⟨holds, rfl, rfl, rfl⟩
  | cons binding rest ih =>
    simp only [List.foldlM_cons] at ran
    cases wrote : Feature.Data.write ctx writer scope state binding with
    | error failure => simp [wrote, bind, Except.bind] at ran
    | ok next =>
      simp only [wrote, bind, Except.bind] at ran
      obtain ⟨target, noted, ⟨lands, note⟩, made⟩ := write_noted wrote
      have present := landing_stands ops holds stands lands
      have same := noted_keeps ops note holds
      subst made
      have frame := assign_frame ops writer.offered noted target binding.1 binding.2
      obtain ⟨scopes, occurrences, items⟩ : _ ∧ _ ∧ _ :=
        ⟨frame.1.trans same.2.1, frame.2.1.trans same.2.2.1, frame.2.2.trans same.2.2.2⟩
      obtain ⟨kept, scopes', occurrences', items'⟩ :=
        ih (assign_keeps ops writer.offered same.1 (by rw [same.2.1]; exact present))
          (fun own => scopes ▸ stands own) ran
      exact ⟨kept, scopes'.trans scopes, occurrences'.trans occurrences, items'.trans items⟩

/-- Whatever every variable write, its journal fact and its hold keep, `Hooks.writeOutputs` of Data keeps: it applies only
`State.recordWrites`, `State.holdTransient` and `State.setVariable`. -/
theorem writeOutputs_induction {ctx : Ctx} {scope : ScopeOccurrenceId} {writes : List (String × Value)}
    {writer : Writer} {state after : State} (motive : State → Prop)
    (set : ∀ s offered target name value, motive s → motive (s.setVariableAs offered target name value))
    (record : ∀ s facts, motive s → motive (s.recordWrites facts))
    (hold : ∀ s target name, motive s → motive (s.holdTransient target name)) (holds : motive state)
    (ran : Feature.Data.writeOutputs ctx scope writes writer state = .ok after) : motive after := by
  unfold Feature.Data.writeOutputs at ran
  induction writes generalizing state with
  | nil => simp only [List.foldlM_nil, pure, Except.pure] at ran; cases ran; exact holds
  | cons binding rest ih =>
    simp only [List.foldlM_cons] at ran
    cases wrote : Feature.Data.write ctx writer scope state binding with
    | error failure => simp [wrote, bind, Except.bind] at ran
    | ok next =>
      simp only [wrote, bind, Except.bind] at ran
      obtain ⟨_, _, ⟨_, note⟩, rfl⟩ := write_noted wrote
      refine ih (set _ writer.offered _ _ _ ?_) ran
      cases note with
      | recorded facts => exact record _ _ holds
      | held target name => exact hold _ _ _ holds

/-- `Feature.Data.writeOutputs` queues nothing: it sets, records and holds in place, so a raise behind it is queued alone
(`Laws.Work.WritesUnqueued`, `Laws.Work.raiseFrom_queue`). -/
theorem writeOutputs_batchSignals {ctx : Ctx} {scope : ScopeOccurrenceId} {writes : List (String × Value)} {writer : Writer}
    {state after : State} (ran : Feature.Data.writeOutputs ctx scope writes writer state = .ok after) :
    after.batchSignals = state.batchSignals :=
  writeOutputs_induction (fun s => s.batchSignals = state.batchSignals)
    (fun s offered target name value same => by
      rcases Laws.State.setVariableAs_cases s offered target name value with set | set <;> rw [set]
      · rw [Laws.State.setVariable_eq]; exact same
      · rw [Laws.State.setUnoffered_eq]; exact same)
    (fun _ _ same => by rw [Laws.State.recordWrites_eq]; exact same)
    (fun _ _ _ same => by rw [Laws.State.holdTransient_eq]; exact same) rfl ran

/-- `Feature.Data.writeOutputs` keeps every queue, scope occurrence and open item: a loop instance's producer that writes
through it in place leaves its completion the only signal it queues (`Laws.Work.WritesInPlace`). -/
theorem writeOutputs_inPlace {ctx : Ctx} {scope : ScopeOccurrenceId} {writes : List (String × Value)} {writer : Writer}
    {state after : State} (ran : Feature.Data.writeOutputs ctx scope writes writer state = .ok after) :
    after.batchSignals = state.batchSignals ∧ after.queuedSignals = state.queuedSignals ∧
      after.queuedTokens = state.queuedTokens ∧ after.batchTokens = state.batchTokens ∧ after.scopeMap = state.scopeMap ∧
      after.openItems = state.openItems :=
  writeOutputs_induction (fun s => s.batchSignals = state.batchSignals ∧ s.queuedSignals = state.queuedSignals ∧
      s.queuedTokens = state.queuedTokens ∧ s.batchTokens = state.batchTokens ∧ s.scopeMap = state.scopeMap ∧
      s.openItems = state.openItems)
    (fun s offered target name value same => by
      rcases Laws.State.setVariableAs_cases s offered target name value with set | set <;> rw [set]
      · rw [Laws.State.setVariable_eq]; exact same
      · rw [Laws.State.setUnoffered_eq]; exact same)
    (fun _ _ same => by rw [Laws.State.recordWrites_eq]; exact same)
    (fun _ _ _ same => by rw [Laws.State.holdTransient_eq]; exact same) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ran

/-- `Hooks.writeOutputs` of Data changes no slot. -/
theorem writeOutputs_slots {ctx : Ctx} {scope : ScopeOccurrenceId} {writes : List (String × Value)} {writer : Writer}
    {state after : State} (ran : Feature.Data.writeOutputs ctx scope writes writer state = .ok after) :
    after.slots = state.slots :=
  writeOutputs_induction (fun t => t.slots = state.slots)
    (fun s offered target name value same => (Laws.State.setVariableAs_same s offered target name value).slots.trans same)
    (fun s facts same => by rw [Laws.State.recordWrites_eq]; exact same)
    (fun s target name same => by rw [Laws.State.holdTransient_eq]; exact same) rfl ran

/-- What `Hooks.writeOutputs` of Data writes (KD2′): variable writes, their journal facts and their holds. -/
def writeOutputsWrites : List Laws.State.Part :=
  Laws.State.Writes.recordWrites ++ Laws.State.Writes.holdTransient ++ Laws.State.Writes.setVariable

theorem writeOutputs_keptOutside {ctx : Ctx} {scope : ScopeOccurrenceId} {writes : List (String × Value)}
    {writer : Writer} {state after : State} (ran : Feature.Data.writeOutputs ctx scope writes writer state = .ok after) :
    Laws.State.KeptOutside writeOutputsWrites state after :=
  writeOutputs_induction (Laws.State.KeptOutside writeOutputsWrites state)
    (fun s offered _ _ _ kept => kept.then (by
      rcases Laws.State.setVariableAs_cases s offered _ _ _ with same | same <;> rw [same]
      · exact (Laws.State.setVariable_keptOutside s _ _ _).mono fun _ => List.mem_append_right _
      · exact (Laws.State.setUnoffered_keptOutside s _ _ _).mono fun _ inside => List.mem_append_right _ (by
          simp only [Laws.State.Writes.setUnoffered, List.mem_singleton] at inside
          simp [Laws.State.Writes.setVariable, inside])))
    (fun s _ kept => kept.then ((Laws.State.recordWrites_keptOutside s _).mono fun _ inside =>
      List.mem_append_left _ (List.mem_append_left _ inside)))
    (fun s _ _ kept => kept.then ((Laws.State.holdTransient_keptOutside s _ _).mono fun _ inside =>
      List.mem_append_left _ (List.mem_append_right _ inside))) (.refl _ _) ran

/-- Whatever removing a variable and journalling its fact keep, deleting one name keeps (`Feature.Data.removeAt`). -/
theorem removeAt_induction (motive : State → Prop) (remove : ∀ s target name, motive s → motive (s.removeVariable target name))
    (record : ∀ s facts, motive s → motive (s.recordWrites facts)) {source : WriteSource} {state : State} {name : String}
    {owner : Option ScopeOccurrenceId} (holds : motive state) :
    motive (Feature.Data.removeAt source state name owner) := by
  unfold Feature.Data.removeAt
  split
  · split
    · exact remove _ _ _ holds
    · exact remove _ _ _ (record _ _ holds)
  · exact holds

/-- Deleting one name keeps `inv` and changes no scope occurrence, occurrence or open item. -/
theorem removeAt_keeps {inv : State → Prop} (ops : StateOps inv) {source : WriteSource} {state : State} {name : String}
    {owner : Option ScopeOccurrenceId} (holds : inv state) :
    inv (Feature.Data.removeAt source state name owner) ∧ (Feature.Data.removeAt source state name owner).scopes = state.scopes ∧
      (Feature.Data.removeAt source state name owner).occurrences = state.occurrences ∧
      (Feature.Data.removeAt source state name owner).openItems = state.openItems :=
  removeAt_induction (fun s => inv s ∧ s.scopes = state.scopes ∧ s.occurrences = state.occurrences ∧ s.openItems = state.openItems)
    (fun s target name kept => ⟨ops.remove _ _ _ kept.1, (ops.removeFrame s target name).1.trans kept.2.1,
      (ops.removeFrame s target name).2.1.trans kept.2.2.1, (ops.removeFrame s target name).2.2.trans kept.2.2.2⟩)
    (fun s facts kept => ⟨ops.record _ _ kept.1, (ops.recordFrame s facts).1.trans kept.2.1,
      (ops.recordFrame s facts).2.1.trans kept.2.2.1, (ops.recordFrame s facts).2.2.trans kept.2.2.2⟩)
    ⟨holds, rfl, rfl, rfl⟩

/-- `Hooks.removeVariables` of Data keeps `inv`. -/
theorem removeVariables_keeps {inv : State → Prop} (ops : StateOps inv) {ctx : Ctx} {scope : ScopeOccurrenceId}
    {names : List String} {source : WriteSource} {state after : State} (holds : inv state)
    (ran : Feature.Data.removeVariables ctx scope names source state = .ok after) : inv after := by
  unfold Feature.Data.removeVariables at ran
  induction names generalizing state with
  | nil => simp only [List.foldlM_nil, pure, Except.pure] at ran; cases ran; exact holds
  | cons name rest ih =>
    simp only [List.foldlM_cons, bind, Except.bind] at ran
    cases found : Feature.Data.nameHolder ctx state scope name with
    | error failure => simp [found, Except.map] at ran
    | ok place =>
      simp only [found, Except.map] at ran
      exact ih (removeAt_keeps ops holds).1 ran

/-- One write is the list write of it alone. -/
theorem writeOutputs_single {ctx : Ctx} {scope : ScopeOccurrenceId} {binding : String × Value} {writer : Writer}
    {state : State} :
    Feature.Data.writeOutputs ctx scope [binding] writer state = Feature.Data.write ctx writer scope state binding := by
  unfold Feature.Data.writeOutputs
  simp only [List.foldlM_cons, List.foldlM_nil]
  cases Feature.Data.write ctx writer scope state binding <;> rfl

/-- Whatever one write of Data keeps, from a scope occurrence that stands for an own write, and whatever deleting one
name keeps, `Feature.Data.applyOps` keeps, whatever the removed frames `held` take and wherever the own target lies:
an own write lands only where the state stands. -/
theorem applyOps_induction {α : Type} {held : α → String → Option Value → Option α} {ctx : Ctx}
    {start : ScopeOccurrenceId} {own : Unit → Except Failure (Option ScopeOccurrenceId)} {source : WriteSource}
    {operations : List VariableOp} {carried : α} {state : State} {result : α × State} (motive : State → Prop)
    (wrote_ : ∀ s scope binding (writer : Writer) after, motive s → (writer.rule = .own → ∃ entry ∈ s.scopes, entry.id = scope) →
      Feature.Data.writeOutputs ctx scope [binding] writer s = .ok after → motive after)
    (removed : ∀ s name owner, motive s → motive (Feature.Data.removeAt source s name owner)) (holds : motive state)
    (ran : Feature.Data.applyOps held ctx start own source operations carried state = .ok result) : motive result.2 := by
  unfold Feature.Data.applyOps at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · simp at ran
  · clear ‹¬_›
    induction operations generalizing carried state with
    | nil => simp only [List.foldlM_nil, pure, Except.pure] at ran; cases ran; exact holds
    | cons op rest ih =>
      simp only [List.foldlM_cons, bind, Except.bind] at ran
      cases stepped : Feature.Data.applyOp held ctx start own source (carried, state) op with
      | error => simp [stepped] at ran
      | ok next =>
        simp only [stepped] at ran
        refine ih (carried := next.1) (state := next.2) ?_ ran
        have write_ok : ∀ {writer : Writer} {scope : ScopeOccurrenceId} {binding : String × Value} {after : State},
            (writer.rule = .own → ∃ entry ∈ state.scopes, entry.id = scope) →
            Feature.Data.write ctx writer scope state binding = .ok after → motive after :=
          fun stands wrote => wrote_ _ _ _ _ _ holds stands (by rw [writeOutputs_single]; exact wrote)
        unfold Feature.Data.applyOp at stepped
        cases op with
        | set name value =>
          cases admitted : admitValues ctx.program.options.bounds [value] with
          | error => simp [admitted, bind, Except.bind] at stepped
          | ok =>
            cases kept : held carried name (some value) with
            | some => simp [admitted, kept, bind, Except.bind] at stepped; cases stepped; exact holds
            | none =>
              cases wrote : Feature.Data.write ctx { rule := .outward, source } start state (name, value) with
              | error => simp [admitted, kept, wrote, bind, Except.bind] at stepped
              | ok after =>
                simp [admitted, kept, wrote, bind, Except.bind] at stepped; cases stepped
                exact write_ok (fun same => by cases same) wrote
        | setLocal name value =>
          cases admitted : admitValues ctx.program.options.bounds [value] with
          | error => simp [admitted, bind, Except.bind] at stepped
          | ok =>
            cases target : own () with
            | error => simp [admitted, target, bind, Except.bind] at stepped
            | ok scope =>
              cases scope with
              | none => simp [admitted, target, bind, Except.bind] at stepped; cases stepped; exact holds
              | some scope =>
                cases found : state.stands scope with
                | false => simp [admitted, target, found, bind, Except.bind] at stepped; cases stepped; exact holds
                | true =>
                  cases wrote : Feature.Data.write ctx { rule := .own, source } scope state (name, value) with
                  | error => simp [admitted, target, found, wrote, bind, Except.bind] at stepped
                  | ok after =>
                    simp [admitted, target, found, wrote, bind, Except.bind] at stepped; cases stepped
                    refine write_ok (fun _ => ?_) wrote
                    rw [Laws.State.stands_eq] at found
                    obtain ⟨entry, inside⟩ := Option.isSome_iff_exists.mp found
                    exact ⟨entry, (Laws.State.scopeOf?_some inside).1, (Laws.State.scopeOf?_some inside).2⟩
        | remove name =>
          cases kept : held carried name none with
          | some => simp [kept] at stepped; cases stepped; exact holds
          | none =>
            cases found : Feature.Data.nameHolder ctx state start name with
            | error => simp [kept, found, Except.map] at stepped
            | ok => simp [kept, found, Except.map] at stepped; cases stepped; exact removed _ _ _ holds
        | removeLocal name =>
          cases target : own () with
          | error => simp [target, bind, Except.bind] at stepped
          | ok scope =>
            cases scope with
            | none => simp [target, bind, Except.bind] at stepped; cases stepped; exact holds
            | some => simp [target, bind, Except.bind] at stepped; cases stepped; exact removed _ _ _ holds
        | setIn => simp at stepped

/-- `Feature.Data.applyOps` keeps `inv` and changes no scope occurrence, occurrence or open item. -/
theorem applyOps_keeps {inv : State → Prop} (ops : StateOps inv) {α : Type} {held : α → String → Option Value → Option α}
    {ctx : Ctx} {start : ScopeOccurrenceId} {own : Unit → Except Failure (Option ScopeOccurrenceId)} {source : WriteSource}
    {operations : List VariableOp} {carried : α} {state : State} {result : α × State} (holds : inv state)
    (ran : Feature.Data.applyOps held ctx start own source operations carried state = .ok result) :
    inv result.2 ∧ result.2.scopes = state.scopes ∧ result.2.occurrences = state.occurrences ∧
      result.2.openItems = state.openItems :=
  applyOps_induction (fun s => inv s ∧ s.scopes = state.scopes ∧ s.occurrences = state.occurrences ∧ s.openItems = state.openItems)
    (fun _ _ _ _ _ kept stands wrote =>
      have next := writeOutputs_keeps ops kept.1 stands wrote
      ⟨next.1, next.2.1.trans kept.2.1, next.2.2.1.trans kept.2.2.1, next.2.2.2.trans kept.2.2.2⟩)
    (fun _ _ _ kept =>
      have next := removeAt_keeps ops kept.1
      ⟨next.1, next.2.1.trans kept.2.1, next.2.2.1.trans kept.2.2.1, next.2.2.2.trans kept.2.2.2⟩)
    ⟨holds, rfl, rfl, rfl⟩ ran

/-- `Feature.Data.applyOpsAt` keeps `inv` and changes no scope occurrence, occurrence or open item. -/
theorem applyOpsAt_keeps {inv : State → Prop} (ops : StateOps inv) {ctx : Ctx} {start : ScopeOccurrenceId}
    {own : Unit → Except Failure (Option ScopeOccurrenceId)} {source : WriteSource} {operations : List VariableOp}
    {state after : State} (holds : inv state)
    (ran : Feature.Data.applyOpsAt ctx start own source operations state = .ok after) :
    inv after ∧ after.scopes = state.scopes ∧ after.occurrences = state.occurrences ∧ after.openItems = state.openItems := by
  unfold Feature.Data.applyOpsAt at ran
  cases applied : Feature.Data.applyOps (fun (_ : Unit) _ _ => none) ctx start own source operations () state with
  | error => simp [applied, Except.map] at ran
  | ok result =>
    simp only [applied, Except.map, Except.ok.injEq] at ran
    subst ran
    exact applyOps_keeps ops holds applied

/-- `Feature.Data.applyOps` changes no slot. -/
theorem applyOps_slots {α : Type} {held : α → String → Option Value → Option α} {ctx : Ctx} {start : ScopeOccurrenceId}
    {own : Unit → Except Failure (Option ScopeOccurrenceId)} {source : WriteSource} {operations : List VariableOp}
    {carried : α} {state : State} {result : α × State}
    (ran : Feature.Data.applyOps held ctx start own source operations carried state = .ok result) :
    result.2.slots = state.slots :=
  applyOps_induction (fun s => s.slots = state.slots)
    (fun _ _ _ _ _ same _ wrote => (writeOutputs_slots wrote).trans same)
    (fun _ _ _ same => removeAt_induction (fun t => t.slots = state.slots)
      (fun s target name kept => (Laws.State.removeVariable_same s target name).slots.trans kept)
      (fun s facts kept => by rw [Laws.State.recordWrites_eq]; exact kept) same) rfl ran

/-! ## Where Data's writes land

The former lanes' share (P7): the scope occurrence each write of `Hooks.writeOutputs` lands on, stated over the
searches of `Kernel.State` so that `Kernel.Proofs.Former` reads what they find through `Kernel.Laws.State.Chain`. -/

/-- Data's `Hooks.writeOutputs` applies its writes in order, each as its journal fact, or its hold where the writer sets the
name for its transaction alone, and one `State.setVariable` on the state the earlier ones left: an `.own` write on the writing scope occurrence; an outward write on the declaring
occurrence of its name's item when the item's Scope has one on the way out (`State.declaring?`), else on the nearest
scope occurrence that binds the name (`State.owner?`), else on the instance root (`State.instanceRoot`), unless the
profile refuses it. -/
theorem write_outward {ctx : Ctx} {scope : ScopeOccurrenceId} {writes : List (String × Value)} {writer : Writer}
    {state after : State} : Feature.Data.writeOutputs ctx scope writes writer state = .ok after →
    after = writes.foldl (fun s binding =>
      let target := match writer.rule with
        | .own => scope
        | .outward => ((ctx.program.itemScope? binding.1).bind (s.declaring? scope) <|> s.owner? scope binding.1).getD
            (s.instanceRoot scope)
      (if writer.transients.contains binding.1 then s.holdTransient target binding.1
        else s.recordWrite target binding.1 (some binding.2) writer.source).setVariableAs writer.offered target binding.1
          binding.2) state := by
  intro ran
  unfold Feature.Data.writeOutputs at ran
  induction writes generalizing state with
  | nil => simp only [List.foldlM_nil, pure, Except.pure] at ran; cases ran; rfl
  | cons binding rest ih =>
    simp only [List.foldlM_cons] at ran
    cases wrote : Feature.Data.write ctx writer scope state binding with
    | error failure => simp [wrote, bind, Except.bind] at ran
    | ok next =>
      simp only [wrote, bind, Except.bind] at ran
      rw [List.foldl_cons]
      refine (ih ran).trans (congrArg (fun start => rest.foldl _ start) ?_)
      obtain ⟨target, lands, rfl⟩ := write_ok wrote
      have same : target = (match writer.rule with
          | .own => scope
          | .outward => ((ctx.program.itemScope? binding.1).bind (state.declaring? scope) <|> state.owner? scope binding.1).getD
              (state.instanceRoot scope)) := by
        unfold Feature.Data.landing at lands
        cases rule : writer.rule with
        | own => simp only [rule] at lands; exact (Except.ok.inj lands).symm
        | outward =>
          simp only [rule] at lands
          dsimp only
          cases found : Feature.Data.nameHolder ctx state scope binding.1 with
          | error failure => simp [found, bind, Except.bind] at lands
          | ok place =>
            rw [← nameHolder_ok found]
            cases place with
            | some owner => simp only [found, bind, Except.bind] at lands; exact (Except.ok.inj lands).symm
            | none =>
              simp only [found, bind, Except.bind] at lands
              repeat' split at lands
              all_goals first | (simp at lands; done) | exact (Except.ok.inj lands).symm
      subst same
      rfl

/-! ## Structured parameters (CIB-EXT-0063)

A structured parameter's value is built by `Feature.Data.construct`; how its failure reads is
`Laws.Hooks.evaluateMappings_failed`, shared with an expression source. -/

/-- A built value is a variable value: a construction answers a value only inside the value domain under the context's
bounds (`Laws.Data.InDomain`, DATA-SEMANTICS-SPEC "Values"), and is `unsupported` past it (CIB-LIM-0084). -/
theorem construct_inDomain {evaluate : EvalContext → Expression → Evaluation} {context : EvalContext}
    {nodes : List ParameterNode} {value : Value} (built : Feature.Data.construct evaluate context nodes = .value value) :
    InDomain context.bounds value := by
  unfold Feature.Data.construct at built
  split at built
  · cases built
  · split at built
    · cases built
    · cases built
    · cases built
    · split at built
      · cases built
        exact Laws.IL.inValueDomain_sound (by assumption)
      · cases built

/-- A Map evaluates one entry per key text, the last of that text in document order, as CIB's parse-time `TreeMap.put`
keeps it (`BpmnParseUtil.java:182-190`): an entry a later namesake follows is never evaluated. -/
theorem evaluationOrder_last {entries : List ParameterEntry} {entry : ParameterEntry}
    (kept : entry ∈ Feature.Data.evaluationOrder entries) :
    ∃ before after, entries = before ++ entry :: after ∧ ∀ later ∈ after, later.key ≠ entry.key := by
  unfold Feature.Data.evaluationOrder at kept
  simp only [List.mem_mergeSort, List.mem_map, List.mem_filter] at kept
  obtain ⟨⟨found, index⟩, ⟨member, last⟩, rfl⟩ := kept
  have at_index := List.mem_zipIdx member
  obtain ⟨_, bound, named⟩ := at_index
  simp only [Nat.zero_add] at bound named
  refine ⟨entries.take index, entries.drop (index + 1), ?_, ?_⟩
  · dsimp only
    simp only [named, Nat.sub_zero]
    rw [← List.drop_eq_getElem_cons bound, List.take_append_drop]
  · intro later mem same
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, beq_iff_eq] at last
    exact last later mem same

/-! ## Non-vacuity

The scopes of `Kernel.Laws.State`: the root scope 0 holds the Sub-Process's scope occurrence 2. The root declares `a`,
the Sub-Process `b`. -/

open Kernel.Laws.State (processRoot subScope rootScope childScope)

/- The witnesses read their scopes through the scope map's list view. -/
attribute [local simp] Laws.State.scopes_eq

/-- A present null shadows an outer binding of its name. -/
theorem null_shadows : Reads [("a", .null .untyped), ("a", .int 1 .unknown)] "a" (some (.null .untyped)) :=
  ⟨fun _ same => ⟨[], [("a", .int 1 .unknown)], by simp_all, by simp⟩, fun absent => by simp at absent⟩

/-- Reading the outer binding behind a present null is rejected. -/
theorem outer_read_rejected : ¬ Reads [("a", .null .untyped), ("a", .int 1 .unknown)] "a" (some (.int 1 .unknown)) := fun law => by
  obtain ⟨nearer, rest, split, outside⟩ := law.1 _ rfl
  cases nearer
  · simp at split
  · rename_i first _
    simp at split
    exact outside first (by simp) (by simp [← split.1])

theorem absent_reads_nothing : Reads [("a", .int 1 .unknown)] "b" none := ⟨fun _ none => by simp at none, fun _ => by simp⟩

/-- A variable set of one binding. -/
abbrev single (name : String) (value : Value) : Variables := (∅ : Variables).insert name value

/-- The variables of the root and the Sub-Process scope occurrence. -/
def framesOf (rootEntries subEntries : Variables) : TreeMap ScopeOccurrenceId Variables compare :=
  ((∅ : TreeMap ScopeOccurrenceId _ compare).insert processRoot rootEntries).insert subScope subEntries

def framesWith (entries : Variables) : State :=
  { instanceId := "p", scopeMap := Laws.State.sampleScopes, variables := framesOf entries (single "b" (.int 2 .unknown)) }

def frames (rootValue : Value) : State := framesWith (single "a" rootValue)

theorem framesOf_getElem? (rootEntries subEntries : Variables) (x : ScopeOccurrenceId) :
    (framesOf rootEntries subEntries)[x]? =
      if subScope = x then some subEntries else if processRoot = x then some rootEntries else none := by
  simp only [framesOf, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_empty, Std.LawfulEqCmp.compare_eq_iff_eq]

theorem framesOf_root {rootEntries subEntries : Variables} :
    (framesOf rootEntries subEntries)[processRoot]? = some rootEntries := by
  simp [framesOf_getElem?, subScope, processRoot]

theorem framesOf_sub {rootEntries subEntries : Variables} :
    (framesOf rootEntries subEntries)[subScope]? = some subEntries := by
  simp [framesOf_getElem?]

/-- Every key but the Sub-Process's is the root's or absent: the two maps agree there when their root entries do. -/
theorem framesOf_other {rootEntries subEntries subEntries' : Variables} {x : ScopeOccurrenceId}
    (other : x ≠ subScope) : (framesOf rootEntries subEntries)[x]? = (framesOf rootEntries subEntries')[x]? := by
  simp [framesOf_getElem?, Ne.symm other]

/-- A Declares lookup in a map of the two frames is one of the two entries. -/
theorem framesOf_cases {rootEntries subEntries entries : Variables} {x : ScopeOccurrenceId}
    (found : (framesOf rootEntries subEntries)[x]? = some entries) :
    (x = subScope ∧ entries = subEntries) ∨ (x = processRoot ∧ entries = rootEntries) := by
  rw [framesOf_getElem?] at found
  split at found
  · next same => exact .inl ⟨same.symm, (Option.some.inj found).symm⟩
  · split at found
    · next same => exact .inr ⟨same.symm, (Option.some.inj found).symm⟩
    · cases found

theorem sub_within_root {v : Value} : Within (frames v) subScope processRoot :=
  .parent childScope processRoot processRoot (by simp [frames, framesWith]) (by simp [childScope, subScope, processRoot])
    (.refl _)

theorem root_owns_a {v : Value} : NearestOwner (frames v) processRoot subScope "a" processRoot :=
  ⟨sub_within_root, .refl _, ⟨single "a" v, framesOf_root, by simp⟩, fun nearer _ _ declares => by
      obtain ⟨entries, found, bound⟩ := declares
      rcases framesOf_cases found with ⟨_, rfl⟩ | ⟨same, _⟩
      · simp [Std.ExtTreeMap.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq] at bound
      · exact same⟩

/-- Rewriting the root's entries alone keeps every other frame. -/
theorem root_rewrite_keeps (old new : Variables) :
    OthersKept (framesWith old) (framesWith new) processRoot := fun x other => by
  simp [framesWith, framesOf_getElem?, Ne.symm other]

/-- The root frame of `framesWith entries` holds `name` alone with `value` when `entries` binds it so. -/
theorem root_holds {entries : Variables} {name : String} {value : Value}
    (only : entries[name]? = some value) : HoldsOnly (framesWith entries) processRoot name value :=
  ⟨Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp [framesWith, framesOf_root]), fun found held => by
    obtain rfl := Option.some.inj (framesOf_root.symm.trans held)
    exact only⟩

theorem writes_nearest : WritesNearest processRoot subScope "a" (.int 5 .unknown) processRoot (frames (.int 1 .unknown)) (frames (.int 5 .unknown)) :=
  fun _ => ⟨root_holds (by simp), root_rewrite_keeps _ _⟩

/-- A write that creates a local in the writing scope instead of reaching the owner is rejected. -/
theorem local_write_rejected :
    ¬ WritesNearest processRoot subScope "a" (.int 5 .unknown) processRoot (frames (.int 1 .unknown))
      { frames (.int 1 .unknown) with variables := framesOf (single "a" (.int 1 .unknown)) ((single "b" (.int 2 .unknown)).insert "a" (.int 5 .unknown)) } :=
  fun law => by
    have := (law root_owns_a).1.2 (single "a" (.int 1 .unknown)) framesOf_root
    simp at this

theorem nobody_declares_z : ∀ owner, ¬ NearestOwner (frames (.int 1 .unknown)) processRoot subScope "z" owner :=
  fun _ nearest => by
    obtain ⟨entries, found, bound⟩ := nearest.2.2.1
    rcases framesOf_cases found with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [Std.ExtTreeMap.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq] at bound

theorem undeclared_refused :
    UndeclaredWrite false true processRoot subScope "z" (.int 5 .unknown) (frames (.int 1 .unknown)) (.error (.semanticFailure .model "undeclared-write")) :=
  fun _ => ⟨fun _ _ => rfl, fun choice => by simp at choice⟩

/-- Creating an undeclared name the profile refuses is rejected. -/
theorem undeclared_created_rejected :
    ¬ UndeclaredWrite false true processRoot subScope "z" (.int 5 .unknown) (frames (.int 1 .unknown)) (.ok (frames (.int 1 .unknown))) :=
  fun law => by simpa using (law nobody_declares_z).1 rfl rfl

def created : State := framesWith ((single "a" (.int 1 .unknown)).insert "z" (.int 5 .unknown))

theorem undeclared_at_root :
    UndeclaredWrite false false processRoot subScope "z" (.int 5 .unknown) (frames (.int 1 .unknown)) (.ok created) :=
  fun _ => ⟨fun _ refused => by simp at refused,
    fun _ => ⟨created, rfl, root_holds (by simp), root_rewrite_keeps _ _⟩⟩

def removed : State := framesWith ∅

theorem removes_nearest : RemovesNearest processRoot subScope "a" processRoot (frames (.int 1 .unknown)) removed :=
  fun _ => ⟨fun entries found => by
      obtain rfl := Option.some.inj (framesOf_root.symm.trans found)
      simp,
    root_rewrite_keeps _ _⟩

/-- A removal that leaves the owner's binding is rejected. -/
theorem kept_binding_rejected : ¬ RemovesNearest processRoot subScope "a" processRoot (frames (.int 1 .unknown)) (frames (.int 1 .unknown)) :=
  fun law => (law root_owns_a).1 (single "a" (.int 1 .unknown)) framesOf_root (by simp)

theorem removes_nothing : RemovesNothing processRoot subScope "z" (frames (.int 1 .unknown)) (frames (.int 1 .unknown)) := fun _ => rfl

/-- Removing an undeclared name from another frame is rejected. -/
theorem removes_other_rejected : ¬ RemovesNothing processRoot subScope "z" (frames (.int 1 .unknown)) removed :=
  fun law => by
    have := congrArg (fun m => (m[processRoot]?).bind (·["a"]?)) (law nobody_declares_z)
    simp [removed, frames, framesWith, framesOf_root] at this

/-- The Sub-Process `Sub` declares the item `P`; the root binds the identifier `P` as a variable, and `Sub`'s frame does not
bind it yet. -/
def itemBefore : State := framesWith (single "P" (.int 1 .unknown))

def itemAfter : State :=
  { itemBefore with variables := framesOf (single "P" (.int 1 .unknown)) ((single "b" (.int 2 .unknown)).insert "P" (.int 5 .unknown)) }

/-- The root occurrence has no parent, so it lies inside no other occurrence. -/
theorem root_within {target : ScopeOccurrenceId} (within : Within itemBefore processRoot target) : target = processRoot :=
  (Within.parentless (fun scope mem same => by
    simp only [itemBefore, framesWith, Laws.State.scopes_eq, Laws.State.mem_sampleScopes] at mem
    rcases mem with rfl | rfl
    · simp [rootScope, processRoot]
    · simp [childScope, subScope, processRoot] at same) within).symm

theorem sub_declares_p : DeclaringOccurrence itemBefore subScope ⟨"Sub"⟩ subScope :=
  ⟨.refl _, ⟨childScope, by simp [itemBefore, framesWith], rfl, rfl⟩, fun nearer _ inside _ => by
    cases inside with
    | refl => rfl
    | parent child parent _ member link within =>
      simp only [itemBefore, framesWith, Laws.State.scopes_eq, Laws.State.mem_sampleScopes] at member
      rcases member with rfl | rfl
      · simp [rootScope, processRoot] at link
      · simp [childScope, subScope] at link
        subst link
        exact absurd (root_within within) (by simp [subScope, processRoot])⟩

theorem writes_item : WritesItem subScope ⟨"Sub"⟩ "P" (.int 5 .unknown) subScope itemBefore itemAfter := fun _ =>
  ⟨⟨Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp [itemAfter, framesOf_sub]), fun entries found => by
      obtain rfl := Option.some.inj (framesOf_sub.symm.trans found)
      simp⟩,
    fun _ other => (framesOf_other other).symm⟩

/-- A write the root's binding of the identifier captures, as a lookup by name would, is rejected. -/
theorem captured_item_write_rejected :
    ¬ WritesItem subScope ⟨"Sub"⟩ "P" (.int 5 .unknown) subScope itemBefore (framesWith (single "P" (.int 5 .unknown))) := fun law => by
  have := (law sub_declares_p).1.2 (single "b" (.int 2 .unknown)) framesOf_sub
  simp [Std.LawfulEqCmp.compare_eq_iff_eq] at this

/-! ## An evaluation reads only the names its text declares -/

open Kernel.Laws.IL (SameAt reads_simpleBoolean reads_variable reads_every)

/-- **An expression's evaluation reads only the names it declares** (`expressionReads`). -/
theorem evaluate_reads {context : EvalContext} {variables : List (String × Value)} {expression : Expression}
    (same : SameAt (expressionReads expression) context.variables variables) :
    Feature.Data.evaluate { context with variables } expression = Feature.Data.evaluate context expression := by
  cases expression with
  | literal value => rfl
  | simpleBoolean body =>
    cases body with
    | literal => rfl
    | isPresent name =>
      simp only [Feature.Data.evaluate, Feature.Data.simpleBoolean, Feature.Data.lookup,
        same.name (name := name) (by simp [reads_simpleBoolean])]
    | isNull name =>
      simp only [Feature.Data.evaluate, Feature.Data.simpleBoolean, Feature.Data.lookup,
        same.name (name := name) (by simp [reads_simpleBoolean])]
    | stringEquals name value =>
      simp only [Feature.Data.evaluate, Feature.Data.simpleBoolean, Feature.Data.lookup,
        same.name (name := name) (by simp [reads_simpleBoolean])]
  | «variable» name => simp only [Feature.Data.evaluate, Feature.Data.lookup, same.name (name := name) (by simp [reads_variable])]
  | juel nodes => rw [same.every (reads_every.1 nodes)]
  | foreign => rfl
  | unread => rfl
  | script format source => rw [same.every (reads_every.2.1 format source)]

/-- The bindings node `position` and those below it may read. -/
theorem parameterNode_reads {context : EvalContext} {variables : List (String × Value)} {nodes : Array ParameterNode}
    (same : ∀ node ∈ nodes, SameAt (parameterNodeReads node) context.variables variables) (position : Nat) :
    Feature.Data.parameterNode Feature.Data.evaluate { context with variables } nodes position =
      Feature.Data.parameterNode Feature.Data.evaluate context nodes position := by
  induction position using Nat.strongRecOn with
  | ind position ih =>
    unfold Feature.Data.parameterNode
    cases found : nodes[position]? with
    | none => rfl
    | some node =>
      have at_ := same node (Array.mem_of_getElem? found)
      have child : ∀ index, (if index < position then
            Feature.Data.parameterNode Feature.Data.evaluate { context with variables } nodes index
          else Feature.Data.malformedTable) =
          if index < position then Feature.Data.parameterNode Feature.Data.evaluate context nodes index
          else Feature.Data.malformedTable := fun index => by
        split
        · exact ih index ‹_›
        · rfl
      cases node with
      | value body =>
        have read := evaluate_reads (expression := body) at_.leaf
        simp only [read]
      | list items => simp only [child]
      | map entries =>
        simp only [child]
        refine congrArg (· >>= _) (Laws.Hooks.foldlM_congr (fun entry member built => ?_) [])
        have inside : entry ∈ entries := by
          unfold Feature.Data.evaluationOrder at member
          obtain ⟨⟨_, index⟩, kept, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp member)
          exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp kept).1)
        rw [evaluate_reads (at_.key inside)]
      | script payload => rw [at_.every (reads_every.2.2 payload)]
      | several => rfl

/-- **A structured value's construction reads only the names its nodes declare** (`sourceReads`). -/
theorem construct_reads {context : EvalContext} {variables : List (String × Value)} {nodes : List ParameterNode}
    (same : SameAt (sourceReads (.structured nodes)) context.variables variables) :
    Feature.Data.construct Feature.Data.evaluate { context with variables } nodes =
      Feature.Data.construct Feature.Data.evaluate context nodes := by
  unfold Feature.Data.construct
  rw [parameterNode_reads fun node inside => same.node (by simpa using inside)]

/-- The kernel's own evaluator and constructor are such. -/
theorem declared_data {ctx : Ctx} (evaluates : ctx.evaluate = Feature.Data.evaluate)
    (constructs : ctx.construct = Feature.Data.construct Feature.Data.evaluate) : Laws.Hooks.Declared ctx :=
  ⟨fun same => by rw [evaluates]; exact evaluate_reads same, fun same => by rw [constructs]; exact construct_reads same⟩

end Kernel.Laws.Data
