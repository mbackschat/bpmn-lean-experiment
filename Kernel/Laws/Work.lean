module

public import Kernel.Hooks
public import Kernel.Feature.Work
public import Kernel.Laws.Flow.Sources
public import Kernel.Laws.Hooks
public import Kernel.Laws.State.Sited
public import Kernel.Laws.Step.Arm
import Kernel.Laws.State.Crossing
import Kernel.Laws.IL.Types.Work
import Kernel.Laws.Step.Elements
import Kernel.Laws.State.Called
import Kernel.Laws.Except
import Kernel.Laws.State.Summarized
import all Kernel.Feature.Work
import all Kernel.Feature.Work.Call
import all Kernel.Feature.Work.UserTask

/-! # Laws of Work

The rules of the [work semantics](../../docs/kernel/semantics/WORK-SEMANTICS-SPEC.md#service-tasks-and-effects) and the
[script semantics](../../docs/kernel/semantics/SCRIPT-SEMANTICS-SPEC.md#selected-contract), independent of
`Kernel.Feature.Work`'s code: a Script Task's arguments are every visible variable once, its nearest owner's, nearest
owner first; its result patch is empty or names its result variable once, anything else rejected; an `unsupported`
effect result ends the input as `unsupported` with the host's code; a technical failure is `unsupported` unless the
profile opens incidents, and then the next incident generation; a retry naming another generation than the open
incident's is stale; and a business failure carries outputs only where the profile maps them on the error path.

The laws take the profile's choices as Booleans and name no profile or work constructor: each states one rule, and the
caller supplies the case. Where the Script result is written is `Kernel.Laws.Data`'s nearest-owner write, and a
snapshot entry's value is what that module's `Reads` gives for its name. Nothing executable imports this module.

Each law is followed by its non-vacuity witness: values that satisfy it and, where the law could otherwise hold of
everything, values that violate it.
-/

-- guard-exception(10): the laws read `Feature.Work`'s bodies, which only this module may open (guard 5), so a split of the
-- laws alone breaks guard 5 (2026-12-21: a split-off `Laws.Work.Effect` drew a guard-5 and seven guard-15 findings). The owned
-- boundary is the effect-result contract; splitting there needs a `Feature.Work.Effect`/`Laws.Work.Effect` pair, tracked as
-- #403. The write-versus-interrupt fix (2026-12-21) took the file past the ceiling.

@[expose] public section

namespace Kernel.Laws.Work

variable {program : Program}

open Kernel

/-! ## Script Tasks -/

/-- A Script Task's arguments over the bindings visible from its scope occurrence, innermost first (item 3): one entry
per visible name, in name order, each the first visible binding of its name. -/
def Snapshot (visible snapshot : List (String × Value)) : Prop :=
  (snapshot.map (·.1)).Pairwise (· < ·) ∧ (∀ name, name ∈ snapshot.map (·.1) ↔ name ∈ visible.map (·.1)) ∧
    ∀ entry ∈ snapshot, visible.find? (·.1 == entry.1) = some entry

/-- A Script Task's result patch (item 5 and the patch rule after it): the empty patch writes nothing, the one-entry
patch on the result variable is accepted, a name given twice is `duplicate-output`, and among distinct names one that
is not the result variable is `undeclared-output`. -/
def ScriptPatch (resultVariable : Option String) (patch : List (String × Value))
    (outcome : Except Failure (List (String × Value))) : Prop :=
  (patch = [] → outcome = .ok []) ∧
  (∀ name value, resultVariable = some name → patch = [(name, value)] → outcome = .ok [(name, value)]) ∧
  (¬ (patch.map (·.1)).Nodup → outcome = .error (.rejected "duplicate-output")) ∧
  ((patch.map (·.1)).Nodup → (∃ entry ∈ patch, resultVariable ≠ some entry.1) →
    outcome = .error (.rejected "undeclared-output"))

/-! ## Effect results -/

/-- An `unsupported` effect result ends the input as `unsupported` with the host's code, for every effect kind and
under every profile: a value or behavior the portable domain cannot represent is never a technical failure. -/
def UnsupportedResult {α : Type} (code : String) (outcome : Except Failure α) : Prop :=
  outcome = .error (.unsupported code)

/-- A technical failure (§13.3.3 defines only a fault): `unsupported` without incidents, else the incident of the next
generation, one more than the effect's failures so far (CIB-EXT-0013). -/
def TechnicalFailure (incidents : Bool) (failures : Nat) (generation : Except Failure Nat) : Prop :=
  (incidents = false → generation = .error (.unsupported "effect-technical-failure")) ∧
  (incidents = true → generation = .ok (failures + 1))

/-- A retry reopens the effect only when it names the open incident's generation; any other is stale, so a command
never resolves an incident its issuer did not observe. -/
def Retry (open_ named : Nat) (outcome : Except Failure Unit) : Prop :=
  (named = open_ → outcome = .ok ()) ∧ (named ≠ open_ → outcome = .error (.rejected "incident-generation-stale"))

/-- A business failure writes no outputs (§13.3.2) unless the profile maps them on the error path (`mapped`), so a
non-empty patch without that mapping is rejected. -/
def ErrorPathPatch (mapped : Bool) (patch : List (String × Value)) (outcome : Except Failure Unit) : Prop :=
  mapped = false → patch ≠ [] → outcome = .error (.rejected "error-path-outputs-not-accepted")

/-! ## Non-vacuity -/

/-- The witness of `script-effect.test.ts`: the Sub-Process's `b` shadows the root's, and `a` comes first by name. -/
theorem snapshot_nearest_first :
    Snapshot [("b", .string "inner"), ("a", .int 1 .unknown), ("b", .string "outer")]
      [("a", .int 1 .unknown), ("b", .string "inner")] := by
  refine ⟨by decide +kernel, fun name => ?_, fun entry member => ?_⟩
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h) <;> simp [h]
    · rintro (h | h | h) <;> simp [h]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> simp [List.find?]

/-- The shadowed value is rejected. -/
theorem snapshot_shadowed_rejected :
    ¬ Snapshot [("b", .string "inner"), ("a", .int 1 .unknown), ("b", .string "outer")]
      [("a", .int 1 .unknown), ("b", .string "outer")] :=
  fun ⟨_, _, values⟩ => by simpa [List.find?] using values ("b", .string "outer") (by simp)

/-- A name given twice is rejected. -/
theorem snapshot_repeated_rejected : ¬ Snapshot [("a", .int 1 .unknown)] [("a", .int 1 .unknown), ("a", .int 1 .unknown)] :=
  fun ⟨sorted, _⟩ => absurd sorted (by decide +kernel)

/-- Nearest-owner order, the arguments' order before K0.12, is rejected. -/
theorem snapshot_visible_order_rejected :
    ¬ Snapshot [("b", .string "inner"), ("a", .int 1 .unknown), ("b", .string "outer")]
      [("b", .string "inner"), ("a", .int 1 .unknown)] :=
  fun ⟨sorted, _⟩ => absurd sorted (by decide +kernel)

theorem patch_result : ScriptPatch (some "total") [("total", .int 2 .unknown)] (.ok [("total", .int 2 .unknown)]) :=
  ⟨nofun, fun _ _ _ same => by simp at same; simp [same], fun distinct => by simp at distinct,
    fun _ ⟨_, member, differs⟩ => by simp at member; simp [member] at differs⟩

theorem patch_empty : ScriptPatch none [] (.ok []) :=
  ⟨fun _ => rfl, fun _ _ _ => nofun, fun distinct => by simp at distinct, fun _ ⟨_, member, _⟩ => by simp at member⟩

/-- Writing a name without a result variable is rejected. -/
theorem patch_without_result_rejected : ¬ ScriptPatch none [("total", .int 2 .unknown)] (.ok [("total", .int 2 .unknown)]) :=
  fun law => by simpa using law.2.2.2 (by simp) ⟨("total", .int 2 .unknown), by simp, by simp⟩

/-- Keeping the first of a twice-given result variable is rejected. -/
theorem patch_twice_rejected :
    ¬ ScriptPatch (some "total") [("total", .int 1 .unknown), ("total", .int 2 .unknown)] (.ok [("total", .int 1 .unknown)]) :=
  fun law => by simpa using law.2.2.1 (by simp)

theorem unsupported_result :
    UnsupportedResult "result-outside-domain" (.error (.unsupported "result-outside-domain") : Except Failure Unit) :=
  rfl

/-- Turning an unsupported result into a technical failure's answer is rejected. -/
theorem unsupported_as_failure_rejected :
    ¬ UnsupportedResult "result-outside-domain"
      (.error (.unsupported "effect-technical-failure") : Except Failure Unit) := by
  simp [UnsupportedResult]

theorem failure_without_incidents : TechnicalFailure false 0 (.error (.unsupported "effect-technical-failure")) :=
  ⟨fun _ => rfl, nofun⟩

theorem failure_next_generation : TechnicalFailure true 1 (.ok 2) := ⟨nofun, fun _ => rfl⟩

/-- Reopening the generation already failed is rejected. -/
theorem failure_same_generation_rejected : ¬ TechnicalFailure true 1 (.ok 1) := fun law => by
  simpa using law.2 rfl

theorem retry_fresh : Retry 2 2 (.ok ()) := ⟨fun _ => rfl, fun differs => absurd rfl differs⟩

theorem retry_stale : Retry 2 1 (.error (.rejected "incident-generation-stale")) := ⟨nofun, fun _ => rfl⟩

/-- Retrying a stale generation is rejected. -/
theorem retry_stale_rejected : ¬ Retry 2 1 (.ok ()) := fun law => by simpa using law.2 (by decide +kernel)

theorem error_path_refused :
    ErrorPathPatch false [("x", .int 1 .unknown)] (.error (.rejected "error-path-outputs-not-accepted")) :=
  fun _ _ => rfl

/-- Accepting an unmapped error path's outputs is rejected. -/
theorem error_path_accepted_rejected : ¬ ErrorPathPatch false [("x", .int 1 .unknown)] (.ok ()) := fun law => by
  simpa using law rfl (by simp)

/-! ## Preservation

What Work's completion and incident hooks keep of an invariant: a submission and an effect's result queue writes and the
completion of the occurrence their item waits for, or raise its business error; a technical failure under an incident
profile and a retry change only what the item waits for; cancelling an incident's process queues the instance's
cancelled end. -/

/-- What Work's completion and incident hooks need of the state operations they apply, for an invariant `inv` of an
instance that runs `program`. -/
structure WorkOps (program : Program) (inv : State → Prop) : Prop where
  write : ∀ state scope writes writer, inv state → inv (state.signal (.write scope writes writer))
  /-- The completion of the occurrence an open item of an element the program declares no start Event waits for. -/
  complete : ∀ state item leave writes rule, inv state → item ∈ itemList state.openItems →
    (item.kind.view.userTask.isSome = true ∨ item.kind.view.channel.isSome = true ∨ item.kind.view.effect.isSome = true) →
    (program.element? item.element).bind (·.start?) = none → (∀ selected, leave = .flows selected → selected = []) →
    inv (state.signal (.complete item.id.occurrence leave writes rule))
  /-- The completion of the occurrence that owns a scope occurrence. -/
  completeOwner : ∀ state scope occurrence leave writes rule, inv state → scope ∈ state.scopes →
    occurrence ∈ state.occurrences → scope.occurrence = some occurrence.id →
    (∀ selected, leave = .flows selected → selected = []) → inv (state.signal (.complete occurrence.id leave writes rule))
  /-- A business Error raised from the occurrence an effect item waits for, in the item's scope occurrence and at its
  occurrence's activation, carrying the writes no stage offered (`State.raiseCarrying`). -/
  raise : ∀ state item (owner : Occurrence) code message patch, inv state → item ∈ itemList state.openItems →
    item.kind.view.effect.isSome = true → owner ∈ state.occurrences → owner.id = item.id.occurrence →
    inv (state.raiseCarrying (.error code message)
      { element := item.element, scope := item.scope, thrower := some item.id.occurrence, host := some item.id.occurrence,
        patch := patch, activation := owner.activation })
  cancel : ∀ state, inv state → inv (state.signal (.endInstance .cancelled none))
  /-- Journalling a decision's evaluation (`State.recordDecision`). -/
  decide : ∀ state fact, inv state → inv (state.recordDecision fact)
  /-- What the open item under `id` waits for replaced (`State.rekindItem`) by an effect, only for an item that waits for
  an effect or an incident. Each rekind and opener field is stated over one kind's payload (opener reshape P, owner
  2026-12-11), so a clause indexed by kind holds of what it opens by that kind alone (`Laws.State.Sited`). -/
  rekindEffect : ∀ (state : State) (id : ItemKey) (detail : EffectDetail), inv state →
    (∀ item ∈ itemList state.openItems, item.id = id →
      item.kind.view.effect.isSome = true ∨ item.kind.view.incident.isSome = true) →
    inv (state.rekindItem id (.effect detail))
  /-- What the open item under `id` waits for replaced by an incident, as `rekindEffect`. -/
  rekindIncident : ∀ (state : State) (id : ItemKey) (detail : IncidentDetail), inv state →
    (∀ item ∈ itemList state.openItems, item.id = id →
      item.kind.view.effect.isSome = true ∨ item.kind.view.incident.isSome = true) →
    inv (state.rekindItem id (.incident detail))
  /-- What the open User Task item under `id` waits for replaced by another User Task's detail, as an update makes it. -/
  rekindUserTask : ∀ (state : State) (id : ItemKey) (detail : UserTaskDetail), inv state →
    (∀ item ∈ itemList state.openItems, item.id = id → item.kind.view.userTask.isSome = true) →
    inv (state.rekindItem id (.userTask detail))
  /-- An item that waits for an effect or an incident, or of an Activity, is no start Event's; open items differ in
  identity. -/
  workKind : ∀ state item, inv state → item ∈ itemList state.openItems →
    (item.kind.view.effect.isSome = true ∨ item.kind.view.incident.isSome = true) →
    (program.element? item.element).bind (·.start?) = none
  activity : ∀ element header payload, (program.element? element).bind (·.activity?) = some (header, payload) →
    (program.element? element).bind (·.start?) = none
  distinct : ∀ state, inv state → ∀ item ∈ itemList state.openItems, ∀ other ∈ itemList state.openItems, item.id = other.id → item = other
  /-- Queuing a signal keeps the open items. -/
  queued : ∀ (state : State) signal, (state.signal signal).openItems = state.openItems
  /-- Queuing a signal keeps the occurrences and the scope occurrences. -/
  kept : ∀ (state : State) signal,
    (state.signal signal).occurrences = state.occurrences ∧ (state.signal signal).scopes = state.scopes
  /-- The completion of a begun occurrence. -/
  completeBegun : ∀ state occurrence leave writes rule, inv state → occurrence ∈ state.occurrences →
    occurrence.begun = true → (∀ selected, leave = .flows selected → selected = []) →
    inv (state.signal (.complete occurrence.id leave writes rule))
  housed : ∀ state occurrence, inv state → occurrence ∈ state.occurrences →
    ∃ entry ∈ state.scopes, entry.id = occurrence.scope
  hold : ∀ state held, inv state → held ∈ state.occurrences → inv (state.hold held)
  /-- The journal facts of the inputs an Activity is entered with. -/
  recordWrites : ∀ state facts, inv state → inv (state.recordWrites facts)
  /-- The inputs an instance of a looping Activity keeps in its own scope occurrence, logging no write. -/
  bind : ∀ state locals occurrence, inv state → occurrence ∈ state.occurrences →
    inv (state.bindLocals occurrence.scope locals)
  /-- An Activity's own scope occurrence, of its element, entered below its occurrence's, which owns it; it is no
  called root. -/
  enter : ∀ state element locals occurrence, inv state → occurrence ∈ state.occurrences → occurrence.begun = true →
    element = occurrence.element →
    inv (state.enterScope element occurrence.scope locals (some occurrence.id) true).1 ∧
      (state.enterScope element occurrence.scope locals (some occurrence.id) true).1.occurrences = state.occurrences ∧
      (∀ root ∈ (state.enterScope element occurrence.scope locals (some occurrence.id) true).1.scopes,
        root.calledInstance.isSome → root ∈ state.scopes) ∧
      Laws.State.StagesKept state (state.enterScope element occurrence.scope locals (some occurrence.id) true).1
  /-- An Activity's User Task item for a begun occurrence that stands, of an element the program declares no start
  Event, numbered under its element's counter; it keeps the occurrences. -/
  openUserTask : ∀ state (detail : UserTaskDetail) occurrence, inv state → occurrence ∈ state.occurrences →
    occurrence.begun = true → (program.element? occurrence.element).bind (·.start?) = none →
    occurrence.role = .element → ((program.element? occurrence.element).bind (·.activity?)).isSome = true →
    inv (state.openItem (.userTask detail) occurrence) ∧ (state.openItem (.userTask detail) occurrence).occurrences = state.occurrences
  /-- The Timer of a timeout listener its User Task declares (R-N4), hanging on the task's begun occurrence that stands, its
  reservation on the task's job counter (`Feature.Work.openTimers`); it keeps the occurrences there. -/
  openTimeout : ∀ state (detail : TimerDetail) occurrence listener, inv state → occurrence ∈ state.occurrences →
    occurrence.begun = true → (Laws.IL.timeoutsOf program occurrence.element).any (·.id == listener) = true →
    inv (state.openSubscription (.timer detail) occurrence.element occurrence.scope (.timeout occurrence.id listener)).1 ∧
      occurrence ∈ (state.openSubscription (.timer detail) occurrence.element occurrence.scope (.timeout occurrence.id listener)).1.occurrences
  /-- A fired Timer at an Activity closed and its anchor completed by no flow (`Feature.Work.fireTimeout`). -/
  closeTimeout : ∀ state item, inv state → item ∈ itemList state.openItems → item.kind.view.timer.isSome = true →
    inv ((state.closeItem item.id).signal (.complete item.id.occurrence (.flows []) (.values []) .outward))
  /-- As `closeTimeout`, its next occurrence opened first at its site, repeating only where it does. -/
  followTimeout : ∀ state item (next : TimerDetail), inv state → item ∈ itemList state.openItems →
    (∃ timer, item.kind.view.timer = some timer ∧ timer.recurrence.isSome = true) →
    inv (((state.closeItem item.id).openSubscription (.timer next) item.element item.scope item.site).1.signal
      (.complete item.id.occurrence (.flows []) (.values []) .outward))
  /-- An Activity's Message item, a Receive Task's, as `openUserTask`. -/
  openMessage : ∀ state (detail : MessageWaitDetail) occurrence, inv state → occurrence ∈ state.occurrences →
    occurrence.begun = true → (program.element? occurrence.element).bind (·.start?) = none →
    occurrence.role = .element → ((program.element? occurrence.element).bind (·.activity?)).isSome = true →
    inv (state.openItem (.message detail) occurrence) ∧ (state.openItem (.message detail) occurrence).occurrences = state.occurrences
  /-- An Activity's effect item, as `openUserTask`. -/
  openEffect : ∀ state (detail : EffectDetail) occurrence, inv state → occurrence ∈ state.occurrences →
    occurrence.begun = true → (program.element? occurrence.element).bind (·.start?) = none →
    occurrence.role = .element → ((program.element? occurrence.element).bind (·.activity?)).isSome = true →
    inv (state.openItem (.effect detail) occurrence) ∧ (state.openItem (.effect detail) occurrence).occurrences = state.occurrences
  /-- The job a begun occurrence's crossed `asyncBefore` numbers on its element's job counter (`State.crossJob`). -/
  crossJob : ∀ state (occurrence : Occurrence), inv state → occurrence ∈ state.occurrences →
    inv (state.crossJob program occurrence)
  /-- A begun Call's called root, entered below its scope occurrence under the instance's program, for a Call of an
  Activity the program declares, numbered under its element's counter, that owns no called root yet, as `Step.begin`
  has just begun it. -/
  enterCalled : ∀ state call variables definition businessKey, inv state → call ∈ state.occurrences →
    call.begun = true → call.role = .element → ((program.element? call.element).bind (·.activity?)).isSome →
    (∀ root ∈ state.scopes, root.calledInstance.isSome → root.occurrence ≠ some call.id) →
    inv (state.enterCalled program call variables definition businessKey).1 ∧
      (state.enterCalled program call variables definition businessKey).1.occurrences = state.occurrences ∧
      ∃ entry ∈ (state.enterCalled program call variables definition businessKey).1.scopes,
        entry.id = (state.enterCalled program call variables definition businessKey).2
  /-- A begin that names no reservation, of a top-level element of the process the called root it begins in runs. -/
  begin : ∀ state element scope, inv state → (∃ entry ∈ state.scopes, entry.id = scope) →
    Laws.Flow.CalledAnchor program state element scope →
    inv (state.signal (.begin { element, scope }))

/-- The only open item under an effect's or an incident's item's key waits for an effect or an incident, what
`rekindEffect` and `rekindIncident` replace. -/
theorem rekindItem_only {inv : State → Prop} (ops : WorkOps program inv) {state : State} (holds : inv state)
    {item : OpenItem} (member : item ∈ itemList state.openItems)
    (waits : item.kind.view.effect.isSome = true ∨ item.kind.view.incident.isSome = true) :
    ∀ other ∈ itemList state.openItems, other.id = item.id →
      other.kind.view.effect.isSome = true ∨ other.kind.view.incident.isSome = true := fun other inside same => by
  rw [ops.distinct state holds other inside item member same]
  exact waits

/-- A write Work applies at once (`Feature.Data.writeOutputs`) keeps `inv`, every open item, occurrence and scope occurrence. -/
def WritesKeep (inv : State → Prop) (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome) : Prop :=
  ∀ {ctx scope values writer state after}, inv state → (writer.rule = .own → ∃ entry ∈ state.scopes, entry.id = scope) →
    write ctx scope values writer state = .ok after →
    inv after ∧ after.scopes = state.scopes ∧ after.occurrences = state.occurrences ∧ after.openItems = state.openItems

/-- A completion of the item's occurrence after a write. -/
theorem installed_keeps {inv : State → Prop} (ops : WorkOps program inv) {state : State} {item : OpenItem}
    (holds : inv state) (member : item ∈ itemList state.openItems)
    (kind : item.kind.view.userTask.isSome = true ∨ item.kind.view.channel.isSome = true ∨ item.kind.view.effect.isSome = true)
    (unstarted : (program.element? item.element).bind (·.start?) = none) (scope : ScopeOccurrenceId)
    (values : List (String × Value)) (writes : Outputs) (writer : Writer) (leave : Leave) (completion : WriteRule) (unnamed : ∀ selected, leave = .flows selected → selected = []) :
    inv ((state.signal (.write scope values writer)).signal (.complete item.id.occurrence leave writes completion)) :=
  ops.complete _ _ _ _ _ (ops.write _ _ _ _ holds) (Laws.State.items_same member (ops.queued _ _).symm) kind unstarted unnamed

/-- No loop's instance submits its output data item where the submission installs variables (CIB-EXT-0005) and the profile
reads no output data item (CIB-LIM-0001). -/
theorem submittedItem_unread {options : ProfileOptions} (installs : options.submission = .installsVariables)
    (unread : options.multiInstanceOutputs = .none) (envelope : Envelope) :
    Feature.Work.submittedItem options envelope = none := by
  unfold Feature.Work.submittedItem
  cases envelope.multiInstance with
  | none => rfl
  | some _ => simp [installs, unread]

/-- **A loop's output data item does not matter there**: the completion of an instance's User Task answers the same
whichever item the loop names, or none, so no submission is refused for the item. -/
theorem completeUserTask_itemUnread {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome}
    {ctx : Ctx} {payload : ActivityPayload} {loop : MultiInstance}
    (installs : ctx.program.options.submission = .installsVariables)
    (unread : ctx.program.options.multiInstanceOutputs = .none) (looped : payload.envelope.multiInstance = some loop)
    (header : Header) (item : OpenItem) (values : List (String × Value)) (state : State) (named : Option String) :
    Feature.Work.completeUserTask write ctx header
        { payload with envelope := { payload.envelope with multiInstance := some { loop with outputDataItem := named } } }
        item values state =
      Feature.Work.completeUserTask write ctx header payload item values state := by
  unfold Feature.Work.completeUserTask
  simp only [submittedItem_unread installs unread, Feature.Work.shadowsCounter, looped, Option.isSome_some]

/-- `Hooks.completeUserTask` keeps `inv` for an open item. -/
theorem completeUserTask_keeps {inv : State → Prop} (ops : WorkOps program inv) {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome}
    (writes : WritesKeep inv write) {ctx : Ctx} {header : Header}
    {payload : ActivityPayload} {item : OpenItem} {values : List (String × Value)} {state after : State}
    (holds : inv state) (member : item ∈ itemList state.openItems) (task : item.kind.view.userTask.isSome = true)
    (activity : (program.element? item.element).bind (·.activity?) = some (header, payload))
    (ran : Feature.Work.completeUserTask write ctx header payload item values state = .ok after) : inv after := by
  have unstarted := ops.activity _ _ _ activity
  unfold Feature.Work.completeUserTask at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first
    | exact installed_keeps ops holds member (.inl task) unstarted _ _ _ _ _ _ fun _ same => by cases same
    | exact ops.complete _ _ _ _ _ holds member (.inl task) unstarted fun _ same => by cases same
    | (have wrote := writes holds (fun same => by cases same) (by assumption : write ctx _ values { rule := .outward, source := _ } state = .ok _)
       exact ops.complete _ _ _ _ _ wrote.1 (Laws.State.items_same member wrote.2.2.2.symm) (.inl task) unstarted
         fun _ same => by cases same)

/-! ### Where a local value lands (R-49, clauses 5 and 6) -/

/-- A framed element's local values live in a frame, whatever the state: the program alone chooses the clause. -/
theorem localPlace_framed {ctx : Ctx} {element : ElementId} {occurrence : OccurrenceId} {scope : ScopeOccurrenceId}
    {state : State} (framed : (ctx.program.element? element).any ctx.program.framesElement = true) :
    Feature.Work.localPlace ctx element occurrence scope state = .frame (state.localScope? occurrence) := by
  simp [Feature.Work.localPlace, framed]

/-- An element without a frame never places a local in one, and in its enclosing scope occurrence only as the last path
there. -/
theorem localPlace_unframed {ctx : Ctx} {element : ElementId} {occurrence : OccurrenceId} {scope : ScopeOccurrenceId}
    {state : State} (unframed : (ctx.program.element? element).any ctx.program.framesElement = false) :
    Feature.Work.localPlace ctx element occurrence scope state = .instance ∨
      (Feature.Work.localPlace ctx element occurrence scope state = .enclosing ∧
        ctx.lastPath state scope occurrence = true) ∨
      Feature.Work.localPlace ctx element occurrence scope state = .besidePath := by
  simp only [Feature.Work.localPlace, unframed, Bool.false_eq_true, ↓reduceIte]
  split
  · exact .inl rfl
  · split
    · exact .inr (.inl ⟨rfl, ‹_›⟩)
    · exact .inr (.inr rfl)

/-- **Clause 5.** A framed occurrence writes a local only into a scope occurrence that stands, that it owns and that is no
called root; it writes nothing only for no locals, a frame gone failing (`completion-frame-gone`). -/
theorem localWrites_framed {ctx : Ctx} {element : ElementId} {occurrence : OccurrenceId} {scope : ScopeOccurrenceId}
    {locals : List (String × Value)} {source : WriteSource} {read state after : State}
    (framed : (ctx.program.element? element).any ctx.program.framesElement = true)
    (ran : Feature.Work.localWrites (Feature.Work.localPlace ctx element occurrence scope read) source scope locals state = .ok after) :
    after = state ∨ ∃ frame ∈ read.scopes, frame.occurrence = some occurrence ∧ frame.calledInstance = none ∧
      after = state.signal (.write frame.id locals { rule := .own, source }) := by
  rw [localPlace_framed framed] at ran
  unfold Feature.Work.localWrites at ran
  split at ran
  · cases ran; exact .inl rfl
  · simp only [Feature.Work.localTarget, bind, Except.bind] at ran
    cases found : read.localScope? occurrence with
    | none => rw [found] at ran; cases ran
    | some id =>
      rw [found] at ran
      cases ran
      obtain ⟨frame, owned, rfl⟩ := Laws.State.localScope?_owned found
      exact .inr ⟨frame, owned.1, owned.2.1, owned.2.2, rfl⟩

/-- **Clause 6.** An occurrence of an element without a frame writes a local only into its enclosing scope occurrence, and
only as the last path there; a loop instance's are its completion's (`Feature.Work.effectCompletion`). -/
theorem localWrites_unframed {ctx : Ctx} {element : ElementId} {occurrence : OccurrenceId} {scope : ScopeOccurrenceId}
    {locals : List (String × Value)} {source : WriteSource} {read state after : State}
    (unframed : (ctx.program.element? element).any ctx.program.framesElement = false)
    (ran : Feature.Work.localWrites (Feature.Work.localPlace ctx element occurrence scope read) source scope locals state = .ok after) :
    after = state ∨ after = state.signal (.write scope locals { rule := .own, source }) ∧ ctx.lastPath read scope occurrence = true := by
  unfold Feature.Work.localWrites at ran
  split at ran
  · cases ran; exact .inl rfl
  · rcases localPlace_unframed (occurrence := occurrence) (scope := scope) (state := read) unframed with
      place | ⟨place, last⟩ | place
    · rw [place] at ran; simp only [Feature.Work.localTarget, bind, Except.bind] at ran; cases ran; exact .inl rfl
    · rw [place] at ran; simp only [Feature.Work.localTarget, bind, Except.bind] at ran; cases ran; exact .inr ⟨rfl, last⟩
    · rw [place] at ran; simp only [Feature.Work.localTarget, bind, Except.bind] at ran; cases ran

/-- A business Error's local writes: none of a framed occurrence's, and an unframed one's only as clause 6 says. -/
theorem raisedLocals_lands {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} {ctx : Ctx}
    {element : ElementId} {occurrence : OccurrenceId} {scope target : ScopeOccurrenceId} {locals : List (String × Value)} {source : WriteSource} {state : State} :
    Feature.Work.raisedLocals write ctx (Feature.Work.localPlace ctx element occurrence scope state) source target locals state = .ok state ∨
      (ctx.program.element? element).any ctx.program.framesElement = false ∧ ctx.lastPath state scope occurrence = true ∧
        Feature.Work.raisedLocals write ctx (Feature.Work.localPlace ctx element occurrence scope state) source target locals state =
          write ctx target locals { rule := .own, source } state := by
  unfold Feature.Work.raisedLocals
  cases framed : (ctx.program.element? element).any ctx.program.framesElement with
  | true => rw [localPlace_framed framed]; exact .inl rfl
  | false =>
    rcases localPlace_unframed (occurrence := occurrence) (scope := scope) (state := state) framed with
      place | ⟨place, last⟩ | place
    · rw [place]; exact .inl rfl
    · rw [place]
      dsimp only
      split
      · exact .inl rfl
      · exact .inr ⟨rfl, last, rfl⟩
    · rw [place]; exact .inl rfl

/-- An occurrence's local writes (`Feature.Work.localWrites`) keep `inv` and every open item. -/
theorem localWrites_keeps {inv : State → Prop} (ops : WorkOps program inv) {place : Feature.Work.LocalPlace}
    {source : WriteSource} {scope : ScopeOccurrenceId} {locals : List (String × Value)} {state after : State} (holds : inv state)
    {offered : Bool} (ran : Feature.Work.localWrites place source scope locals state offered = .ok after) :
    inv after ∧ ∀ item ∈ itemList state.openItems, item ∈ itemList after.openItems := by
  unfold Feature.Work.localWrites Feature.Work.localTarget at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first
    | exact ⟨holds, fun _ inside => inside⟩
    | exact ⟨ops.write _ _ _ _ holds, fun _ inside => Laws.State.items_same inside (ops.queued _ _).symm⟩

/-- The local writes behind a write queued unless `skipped` keep `inv` and an open item. -/
theorem installedLocals_keeps {inv : State → Prop} (ops : WorkOps program inv) {place : Feature.Work.LocalPlace}
    {state after : State} {item : OpenItem} {inside scope : ScopeOccurrenceId} {skipped : Bool}
    {writes locals : List (String × Value)} {writer : Writer} {source : WriteSource} {offered : Bool} (holds : inv state)
    (member : item ∈ itemList state.openItems)
    (ran : Feature.Work.localWrites place source inside locals
      (if skipped then state else state.signal (.write scope writes writer)) offered = .ok after) :
    inv after ∧ item ∈ itemList after.openItems := by
  split at ran
  · have wrote := localWrites_keeps ops holds ran
    exact ⟨wrote.1, wrote.2 _ member⟩
  · have wrote := localWrites_keeps ops (ops.write _ _ _ _ holds) ran
    exact ⟨wrote.1, wrote.2 _ (Laws.State.items_same member (ops.queued _ _).symm)⟩

/-- The local writes an Activity makes before it raises, into a scope occurrence that stands, keep what `write` keeps. -/
theorem raisedLocals_keeps {inv : State → Prop} {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome}
    (writes : WritesKeep inv write) {ctx : Ctx} {place : Feature.Work.LocalPlace} {state after : State} {scope : ScopeOccurrenceId}
    {locals : List (String × Value)} {source : WriteSource} (holds : inv state) (stands : ∃ entry ∈ state.scopes, entry.id = scope)
    (ran : Feature.Work.raisedLocals write ctx place source scope locals state = .ok after) :
    inv after ∧ after.scopes = state.scopes ∧ after.occurrences = state.occurrences ∧ after.openItems = state.openItems := by
  unfold Feature.Work.raisedLocals at ran
  repeat' split at ran
  all_goals first | (cases ran; exact ⟨holds, rfl, rfl, rfl⟩) | exact writes holds (fun _ => stands) ran

/-- `Hooks.updateUserTask` keeps `inv` for an open User Task item: it only rekinds that item. -/
theorem updateUserTask_keeps {inv : State → Prop} (ops : WorkOps program inv) {ctx : Ctx} {item : OpenItem}
    {task : UserTaskDetail} {update : UserTaskUpdate} {state after : State} (holds : inv state)
    (member : item ∈ itemList state.openItems) (waits : item.kind.view.userTask = some task)
    (ran : Feature.Work.updateUserTask ctx item task update state = .ok after) : inv after := by
  unfold Feature.Work.updateUserTask at ran
  cases made : Feature.Work.updatedTask ctx task update (state.instanceSuspended item.scope) with
  | error _ => simp [made, bind, Except.bind] at ran
  | ok next =>
    simp only [made, bind, Except.bind, Except.ok.injEq] at ran
    subst ran
    exact ops.rekindUserTask _ _ _ holds fun other inside same => by
      rw [ops.distinct state holds other inside item member same, waits]; rfl

/-- A task of a suspended instance takes no update that sets its assignee or owner (`ensureTaskActive`,
`TaskEntity.java:898-947`), a claim of a task another user holds excepted, which is rejected as claimed first
(`ClaimTaskCmd.java:55-68`). No input suspends an instance yet (`suspension-instance`), so no runner case reaches the
check; this law is its witness until one does. -/
theorem updatedTask_suspended {ctx : Ctx} (service : ctx.program.options.taskOperations = .taskService)
    (task : UserTaskDetail) (unclaimed : task.assignee = none) (user : Option String) (owner : String) :
    let suspended : Except Failure UserTaskDetail := .error (.rejected "task-suspended")
    Feature.Work.updatedTask ctx task (.assign user) true = suspended ∧
      Feature.Work.updatedTask ctx task (.claim user) true = suspended ∧
      Feature.Work.updatedTask ctx task (.setOwner (some owner)) true = suspended ∧
      Feature.Work.updatedTask ctx task (.delegate user) true = suspended ∧
      Feature.Work.updatedTask ctx task (.resolve []) true = suspended := by
  cases user <;> simp [Feature.Work.updatedTask, service, unclaimed, SeqRight.seqRight, Except.bind]

/-! ## No write queued ahead of a raise

An effect's write queued ahead of its raise was offered before the raise ran, so an interrupting Conditional boundary it
made true queued its host's cancel behind the raise, whose catch removed the host first (`queued-work-occurrence-gone`
under `declarationDepthFirst`, 2026-12-21). These laws fix the raise's queue shape: the raise alone, its writes applied
in place and carried to its catcher's begin; the registered writer queues nothing (`Laws.Data.writeOutputs_batchSignals`).
They speak of the effect raise only; a loop instance's completion is `Laws.Step.continueAfter_interrupted`'s. -/

/-- A writer that applies its writes in place and queues nothing. -/
def WritesUnqueued (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome) : Prop :=
  ∀ {ctx scope values writer state after}, write ctx scope values writer state = .ok after → after.batchSignals = state.batchSignals

/-- A raise from an open effect item queues its raise and nothing else (`State.raiseCarrying`). -/
theorem raiseFrom_queue {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome}
    (unqueued : WritesUnqueued write) {ctx : Ctx} {item : OpenItem} {place : Feature.Work.LocalPlace} {code : String}
    {message : Option String} {variables patch : List (String × Value)} {state after : State}
    (ran : Feature.Work.raiseFrom write ctx item place code message variables patch state = .ok after) :
    ∃ event origin, after.batchSignals = state.batchSignals ++ [.raise event origin] := by
  have locals : ∀ {place source scope locals s s'}, Feature.Work.raisedLocals write ctx place source scope locals s = .ok s' →
      s'.batchSignals = s.batchSignals := fun placed => by
    unfold Feature.Work.raisedLocals at placed
    repeat' split at placed
    all_goals first | (cases placed; rfl) | exact unqueued placed
  unfold Feature.Work.raiseFrom at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals (try cases ran)
  all_goals first
    | (rename_i wrote _ _ put
       exact ⟨_, _, by rw [Laws.State.raiseCarrying_eq, Laws.State.signal_eq]; dsimp only; rw [locals put, unqueued wrote]⟩)
    | (rename_i _ _ _ put
       exact ⟨_, _, by rw [Laws.State.raiseCarrying_eq, Laws.State.signal_eq]; dsimp only; rw [locals put]⟩)

/-- A raise from an open effect item (`Feature.Work.raiseFrom`) keeps `inv`: its outward write and its local writes,
applied at once through `write`, and its raise each do. -/
theorem raiseFrom_keeps {inv : State → Prop} (ops : WorkOps program inv)
    {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} (writes : WritesKeep inv write)
    {ctx : Ctx} {item : OpenItem} {place : Feature.Work.LocalPlace} {code : String} {message : Option String} {variables patch : List (String × Value)}
    {state after : State} (holds : inv state) (member : item ∈ itemList state.openItems) (effect : item.kind.view.effect.isSome = true)
    (ran : Feature.Work.raiseFrom write ctx item place code message variables patch state = .ok after) : inv after := by
  unfold Feature.Work.raiseFrom at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals (try cases ran)
  all_goals obtain ⟨present, named⟩ := Laws.State.occurrence?_some (by assumption : state.occurrence? item.id.occurrence = some _)
  all_goals first
    | (rename_i wrote _ _ put
       have first := writes holds (fun same => by cases same) wrote
       have second := raisedLocals_keeps writes first.1 (first.2.1 ▸ ops.housed _ _ holds present) put
       exact ops.raise _ _ _ _ _ _ second.1 (Laws.State.items_same member (second.2.2.2.trans first.2.2.2).symm) effect
         (by rw [second.2.2.1, first.2.2.1]; exact present) named)
    | (rename_i _ _ _ put
       have second := raisedLocals_keeps writes holds (ops.housed _ _ holds present) put
       exact ops.raise _ _ _ _ _ _ second.1 (Laws.State.items_same member second.2.2.2.symm) effect (by rw [second.2.2.1]; exact present) named)

/-- What a successful result writes before its locals keeps `inv` and an open item, with an applier and a writer that do. -/
theorem installResult_keeps {inv : State → Prop} (ops : WorkOps program inv)
    {apply : Ctx → ScopeOccurrenceId → (Unit → Except Failure (Option ScopeOccurrenceId)) → WriteSource →
      List VariableOp → State → Outcome}
    (applies : ∀ ctx start own source operations state after, inv state →
      apply ctx start own source operations state = .ok after →
      inv after ∧ ∀ item ∈ itemList state.openItems, item ∈ itemList after.openItems)
    {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} (writes : WritesKeep inv write)
    {ctx : Ctx} {script inLoop : Bool} {start : ScopeOccurrenceId} {own : Unit → Except Failure (Option ScopeOccurrenceId)}
    {source : WriteSource} {operations : List VariableOp} {values : List (String × Value)} {item : OpenItem}
    {state after : State} (holds : inv state) (member : item ∈ itemList state.openItems)
    (ran : Feature.Work.installResult apply write ctx script inLoop start own source operations values state = .ok after) :
    inv after ∧ item ∈ itemList after.openItems := by
  unfold Feature.Work.installResult at ran
  split at ran
  · have applied := applies _ _ _ _ _ _ _ holds ran
    exact ⟨applied.1, applied.2 _ member⟩
  · split at ran
    · cases ran; exact ⟨holds, member⟩
    · split at ran
      · have wrote := writes holds (fun same => by cases same) ran
        exact ⟨wrote.1, Laws.State.items_same member wrote.2.2.2.symm⟩
      · cases ran; exact ⟨ops.write _ _ _ _ holds, Laws.State.items_same member (ops.queued _ _).symm⟩

/-- An occurrence's local writes queue at most one write. -/
theorem localWrites_queues {place : Feature.Work.LocalPlace} {source : WriteSource} {scope : ScopeOccurrenceId}
    {locals : List (String × Value)} {state after : State} {offered : Bool}
    (ran : Feature.Work.localWrites place source scope locals state offered = .ok after) :
    after = state ∨ ∃ target writes writer, after = state.signal (.write target writes writer) := by
  unfold Feature.Work.localWrites Feature.Work.localTarget at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first | exact .inl rfl | exact .inr ⟨_, _, _, rfl⟩

/-- What a completion's local writes (`Feature.Work.completionLocals`) leave: the state or one queued write, as
`localWrites`, or `write`'s own write into a target that stands. -/
theorem completionLocals_cases {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome}
    {ctx : Ctx} {inLoop : Bool} {place : Feature.Work.LocalPlace} {source : WriteSource} {scope : ScopeOccurrenceId}
    {locals : List (String × Value)} {state after : State}
    (ran : Feature.Work.completionLocals write ctx inLoop place source scope locals state = .ok after) :
    (after = state ∨ ∃ target writes writer, after = state.signal (.write target writes writer)) ∨
      ∃ target writer, (∃ entry ∈ state.scopes, entry.id = target) ∧ write ctx target locals writer state = .ok after := by
  unfold Feature.Work.completionLocals at ran
  split at ran
  · exact .inl (localWrites_queues ran)
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals first
    | (cases ran; done)
    | (cases ran; exact .inl (.inl rfl))
    | exact .inr ⟨_, _, Laws.State.mem_of_stands ‹_›, ran⟩

/-- A completion's local writes (`Feature.Work.completionLocals`) keep `inv`, the scope occurrences, the occurrences and
every open item. -/
theorem completionLocals_keeps {inv : State → Prop} (ops : WorkOps program inv)
    {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} (writes : WritesKeep inv write)
    {ctx : Ctx} {inLoop : Bool} {place : Feature.Work.LocalPlace} {source : WriteSource} {scope : ScopeOccurrenceId}
    {locals : List (String × Value)} {state after : State} (holds : inv state)
    (ran : Feature.Work.completionLocals write ctx inLoop place source scope locals state = .ok after) :
    inv after ∧ after.scopes = state.scopes ∧ after.occurrences = state.occurrences ∧
      ∀ item ∈ itemList state.openItems, item ∈ itemList after.openItems := by
  rcases completionLocals_cases ran with (rfl | ⟨_, _, _, rfl⟩) | ⟨_, _, standing, wrote⟩
  · exact ⟨holds, rfl, rfl, fun _ inside => inside⟩
  · exact ⟨ops.write _ _ _ _ holds, (ops.kept _ _).2, (ops.kept _ _).1,
      fun _ inside => Laws.State.items_same inside (ops.queued _ _).symm⟩
  · obtain ⟨kept, scopes, occurrences, items⟩ := writes holds (fun _ => standing) wrote
    exact ⟨kept, scopes, occurrences, fun _ inside => by rw [items]; exact inside⟩

/-- A technical failure keeps `inv`: the effect waits for its next run, or its incident opens. -/
theorem technicalFailure_keeps {inv : State → Prop} (ops : WorkOps program inv) {ctx : Ctx} {item : OpenItem}
    {message : Option String} {state after : State} (holds : inv state) (member : item ∈ itemList state.openItems)
    (effect : item.kind.view.effect.isSome = true)
    (ran : Feature.Work.technicalFailure ctx item message state = .ok after) : inv after := by
  unfold Feature.Work.technicalFailure at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals (try cases ran)
  all_goals first
    | exact ops.rekindEffect _ _ _ holds (rekindItem_only ops holds member (.inl effect))
    | exact ops.rekindIncident _ _ _ holds (rekindItem_only ops holds member (.inl effect))

/-- A successful result keeps `inv`: the Activity completes, or an error definition of its external task raises. -/
theorem effectSucceeded_keeps {inv : State → Prop} (ops : WorkOps program inv)
    {apply : Ctx → ScopeOccurrenceId → (Unit → Except Failure (Option ScopeOccurrenceId)) → WriteSource →
      List VariableOp → State → Outcome}
    (applies : ∀ ctx start own source operations state after, inv state →
      apply ctx start own source operations state = .ok after →
      inv after ∧ ∀ item ∈ itemList state.openItems, item ∈ itemList after.openItems)
    {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} (writes : WritesKeep inv write)
    {ctx : Ctx} {item : OpenItem} {outputs locals : List (String × Value)} {operations : List VariableOp}
    {state after : State} (holds : inv state) (member : item ∈ itemList state.openItems)
    (effect : item.kind.view.effect.isSome = true)
    (ran : Feature.Work.effectResult apply write ctx item (.success outputs locals operations) state = .ok after) :
    inv after := by
  have unstarted := ops.workKind _ _ holds member (.inl effect)
  unfold Feature.Work.effectResult Feature.Work.effectCompletion at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals (try cases ran)
  all_goals first
    | (have installed := installResult_keeps ops applies writes holds member (by assumption)
       have wrote := completionLocals_keeps ops writes installed.1 (by assumption)
       exact ops.complete _ _ _ _ _ wrote.1 (wrote.2.2.2 _ installed.2) (.inr (.inr effect)) unstarted
         fun _ same => by cases same)
    | exact raiseFrom_keeps ops writes holds member effect (by assumption)
    | exact raiseFrom_keeps ops writes holds member effect ran

/-- A worker's failure report keeps `inv`: its writes are installed and its task waits again, its incident opens, or an
error definition raises. -/
theorem workerFailed_keeps {inv : State → Prop} (ops : WorkOps program inv)
    {apply : Ctx → ScopeOccurrenceId → (Unit → Except Failure (Option ScopeOccurrenceId)) → WriteSource →
      List VariableOp → State → Outcome}
    {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} (writes : WritesKeep inv write)
    {ctx : Ctx} {item : OpenItem} {message : Option String} {report : WorkerReport} {cause : FailureCause}
    {state after : State} (holds : inv state) (member : item ∈ itemList state.openItems)
    (effect : item.kind.view.effect.isSome = true)
    (ran : Feature.Work.effectResult apply write ctx item (.technicalFailure message (some report) cause) state = .ok after) :
    inv after := by
  unfold Feature.Work.effectResult at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals (try cases ran)
  all_goals first
    | exact raiseFrom_keeps ops writes holds member effect (by assumption)
    | exact raiseFrom_keeps ops writes holds member effect ran
    | (have wrote := installedLocals_keeps ops holds member (by assumption)
       exact ops.rekindEffect _ _ _ wrote.1 (rekindItem_only ops wrote.1 wrote.2 (.inl effect)))
    | (have wrote := installedLocals_keeps ops holds member (by assumption)
       exact ops.rekindIncident _ _ _ wrote.1 (rekindItem_only ops wrote.1 wrote.2 (.inl effect)))

/-- `Hooks.effectResult` keeps `inv` for an open item, with an applier of a script's operations (`Feature.Data.applyOps`)
that keeps `inv` and every open item. -/
theorem effectResult_keeps {inv : State → Prop} (ops : WorkOps program inv)
    {apply : Ctx → ScopeOccurrenceId → (Unit → Except Failure (Option ScopeOccurrenceId)) → WriteSource →
      List VariableOp → State → Outcome}
    (applies : ∀ ctx start own source operations state after, inv state →
      apply ctx start own source operations state = .ok after →
      inv after ∧ ∀ item ∈ itemList state.openItems, item ∈ itemList after.openItems)
    {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} (writes : WritesKeep inv write)
    {ctx : Ctx} {item : OpenItem}
    {outcome : EffectOutcome} {state after : State} (holds : inv state) (member : item ∈ itemList state.openItems)
    (effect : item.kind.view.effect.isSome = true)
    (ran : Feature.Work.effectResult apply write ctx item outcome state = .ok after) : inv after := by
  cases outcome with
  | success outputs locals operations => exact effectSucceeded_keeps ops applies writes holds member effect ran
  | businessFailure code message outputs =>
    unfold Feature.Work.effectResult at ran
    simp only [bind, Except.bind] at ran
    repeat' split at ran
    all_goals (try cases ran)
    all_goals exact raiseFrom_keeps ops writes holds member effect ran
  | technicalFailure message worker cause =>
    cases worker with
    | some report => exact workerFailed_keeps ops writes holds member effect ran
    | none =>
      -- The body tells the causes apart, so without the cause every other outcome's body stays among the cases.
      cases cause with
      | continuation code =>
        unfold Feature.Work.effectResult at ran
        simp only [bind, Except.bind] at ran
        repeat' split at ran
        all_goals first
          | exact technicalFailure_keeps ops holds member effect ran
          | cases ran
      | reported =>
        unfold Feature.Work.effectResult at ran
        exact technicalFailure_keeps ops holds member effect ran
  | unsupported code =>
    unfold Feature.Work.effectResult at ran
    cases ran

/-- `Hooks.retryIncident` keeps `inv`. -/
theorem retryIncident_keeps {inv : State → Prop} (ops : WorkOps program inv) {ctx : Ctx} {item : OpenItem}
    {incident : IncidentDetail} {state after : State} (holds : inv state)
    (member : item ∈ itemList state.openItems) (waits : item.kind.view.incident = some incident)
    (ran : Feature.Work.retryIncident ctx item incident state = .ok after) : inv after := by
  unfold Feature.Work.retryIncident at ran
  split at ran
  cases ran
  exact ops.rekindEffect _ _ _ holds (rekindItem_only ops holds member (.inr (by rw [waits]; rfl)))

/-- `Hooks.cancelIncidentProcess` keeps `inv`. -/
theorem cancelIncidentProcess_keeps {inv : State → Prop} (ops : WorkOps program inv) {ctx : Ctx} {state after : State}
    (holds : inv state) (ran : Feature.Work.cancelIncidentProcess ctx state = .ok after) : inv after := by
  unfold Feature.Work.cancelIncidentProcess at ran
  cases ran
  exact ops.cancel _ holds

/-- What a raising Activity's Error path writes (`Feature.Work.mappedErrorOutputs`) goes through `write`, outward only:
whatever those writes keep, it keeps. -/
theorem mappedErrorOutputs_keeps {motive : State → Prop}
    {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} {ctx : Ctx} {origin : Origin}
    {installed : List (String × Value)} {state after : State}
    (writes : ∀ scope values source state after, motive state →
      write ctx scope values { rule := .outward, source } state = .ok after → motive after)
    (holds : motive state) (ran : Feature.Work.mappedErrorOutputs write ctx origin installed state = .ok after) :
    motive after := by
  unfold Feature.Work.mappedErrorOutputs at ran
  cases hosted : origin.host with
  | none => simp [hosted] at ran
  | some host =>
    simp only [hosted, bind, Except.bind] at ran
    repeat' split at ran
    all_goals first | (simp at ran; done) | exact writes _ _ _ _ _ holds ran | exact writes _ _ _ _ _ (writes _ _ _ _ _ holds ‹_›) ran

/-- What a raised Call's pass writes (`Feature.Work.raisedCallOutputs`) goes through `write`, outward and then as its own
into a scope occurrence that stands: whatever those writes keep, it keeps. -/
theorem raisedCallOutputs_keeps {motive : State → Prop}
    {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} {ctx : Ctx}
    {root : ScopeOccurrence} {state after : State}
    (writes : ∀ scope values writer s next, motive s → (writer.rule = .own → ∃ entry ∈ state.scopes, entry.id = scope) →
      write ctx scope values writer s = .ok next → motive next)
    (holds : motive state) (ran : Feature.Work.raisedCallOutputs write ctx root state = .ok after) :
    motive after := by
  unfold Feature.Work.raisedCallOutputs at ran
  obtain ⟨⟨⟨_, _, _⟩, _⟩, _, ran⟩ := ok_bind ran
  obtain ⟨_, wrote, ran⟩ := ok_bind ran
  have first := writes _ _ _ _ _ holds (fun same => by cases same) wrote
  obtain ⟨_, _, ran⟩ := ok_bind ran
  split at ran
  · cases ran; exact first
  · split at ran
    · exact writes _ _ _ _ _ first (fun _ => ⟨_, (Laws.State.scopeOf?_some ‹_›).1, rfl⟩) ran
    · cases ran

/-- A delivery's local values (`Feature.Work.deliveryLocals`), queued or, for a loop instance, applied at once into its
receiver's standing frame, keep `inv` and the open items. -/
theorem deliveryLocals_keeps {inv : State → Prop} (ops : WorkOps program inv)
    {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} (writes : WritesKeep inv write)
    {ctx : Ctx} {owner : OccurrenceId} {values : List (String × Value)} {state after : State} (holds : inv state)
    (ran : Feature.Work.deliveryLocals write ctx owner values state = .ok after) :
    inv after ∧ after.openItems = state.openItems := by
  unfold Feature.Work.deliveryLocals at ran
  split at ran
  · exact Laws.Hooks.frameWrite_keeps ops.write holds ran
  · obtain ⟨_, found, wrote⟩ := ok_bind ran
    obtain ⟨kept, -, -, items⟩ := writes holds (fun _ => Laws.Hooks.deliveryFrame_stands found) wrote
    exact ⟨kept, items⟩

/-- `Hooks.triggerActivity` keeps `inv` for an open item: a delivery completes the Receive Task its item waits for. -/
theorem triggerActivity_keeps {inv : State → Prop} (ops : WorkOps program inv) {hooks : Feature.Work.WorkHooks}
    {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} (writes : WritesKeep inv write) {ctx : Ctx}
    {header : Header} {payload : ActivityPayload} {item : OpenItem} {fired : Fired} {state after : State}
    (holds : inv state) (member : item ∈ itemList state.openItems)
    (activity : (program.element? item.element).bind (·.activity?) = some (header, payload))
    (ran : Feature.Work.triggerActivity hooks write ctx header payload item fired state = .ok after) : inv after := by
  unfold Feature.Work.triggerActivity at ran
  split at ran
  · split at ran
    · rename_i timer found
      unfold Feature.Work.fireTimeout at ran
      split at ran
      · cases ran
      · split at ran
        · cases ran
          cases follows : timer.followUp with
          | none => exact ops.closeTimeout _ _ holds member (by rw [found]; rfl)
          | some next =>
            exact ops.followTimeout _ _ next holds member ⟨timer, found, Laws.State.followUp_recurs follows⟩
        · cases ran
    · cases ran
  all_goals try simp only [bind, Except.bind] at ran
  all_goals repeat' split at ran
  all_goals cases ran
  all_goals
    obtain ⟨written, items⟩ := deliveryLocals_keeps ops writes holds ‹Feature.Work.deliveryLocals _ _ _ _ _ = .ok _›
    exact ops.complete _ _ _ _ _ written (items ▸ member) (.inr (.inl (by simp_all))) (ops.activity _ _ _ activity)
      fun _ same => by cases same

/-- What a called process's start and end listeners keep of a state (`WorkHooks.calledListen`): its scope occurrences,
occurrences and slots, as they only write variables. -/
def CalledFrame (s t : State) : Prop := t.scopes = s.scopes ∧ t.occurrences = s.occurrences ∧ t.slots = s.slots

/-- `WorkHooks.calledListen` as `listen` keeps `inv` and `CalledFrame`. -/
def CalledListened (inv : State → Prop) (listen : CalledProcess → ListenerEvent → ScopeOccurrenceId → State → Outcome) :
    Prop :=
  ∀ process event root s s', inv s → listen process event root s = .ok s' → inv s' ∧ CalledFrame s s'

/-- `WorkHooks.standCalled` as `stand` keeps `inv` where the called root it stands in stands: it opens that root's Event
Sub-Process starts and the start's job there (R-37). -/
def CalledStood (inv : State → Prop) (stand : ElementId → ScopeOccurrenceId → State → Outcome) : Prop :=
  ∀ start root s s', inv s → (∃ entry ∈ s.scopes, entry.id = root) → stand start root s = .ok s' → inv s'

/-- `WorkHooks.openCalled` as `openStarts` keeps `inv`, the scope occurrences and the slots where the called root it
opens stands: it opens that root's Event Sub-Process starts. -/
def CalledOpened (inv : State → Prop) (openStarts : ScopeOccurrenceId → State → Outcome) : Prop :=
  ∀ root s s', inv s → (∃ entry ∈ s.scopes, entry.id = root) → openStarts root s = .ok s' →
    inv s' ∧ s'.scopes = s.scopes ∧ s'.slots = s.slots

/-- What a Call's return does ahead of its completion, on the state its called process's end listeners left: its outward
output copies' write, queued or, for a loop instance, applied through `write`, if any, then its local ones' (`locals`,
R-50). -/
private theorem returnFromCall_passed {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome}
    {ctx : Ctx} {header : Header} {payload : ActivityPayload} {work : CallWork}
    {root : ScopeOccurrence} {owner : Occurrence}
    {listen : CalledProcess → ListenerEvent → ScopeOccurrenceId → State → Outcome}
    {locals : List (String × Value) → State → Outcome} {state after : State}
    (ran : Feature.Work.Call.returnFromCall write ctx header payload work root owner listen locals state = .ok after) :
    ∃ process heard, Feature.Work.Call.calledProcess ctx header work = .ok process ∧
      listen process (.end false) root.id state = .ok heard ∧
    ∃ first passed, (first = heard ∨ (∃ target writes writer, first = heard.signal (.write target writes writer)) ∨
        ∃ target writes writer, writer.rule = .outward ∧ write ctx target writes writer heard = .ok first) ∧
      (∃ own, locals own first = .ok passed) ∧
      after = passed.signal (.complete owner.id .outgoing (.activity .outputSet [] []) .outward) := by
  unfold Feature.Work.Call.returnFromCall at ran
  obtain ⟨process, selected, ran⟩ := ok_bind ran
  obtain ⟨heard, listened, ran⟩ := ok_bind ran
  refine ⟨process, heard, selected, listened, ?_⟩
  obtain ⟨_, _, ran⟩ := ok_bind ran
  split at ran
  case h_2 => cases ran
  obtain ⟨first, made, ran⟩ := ok_bind ran
  obtain ⟨passed, wrote, ran⟩ := ok_bind ran
  cases ran
  refine ⟨first, passed, ?_, ⟨_, wrote⟩, rfl⟩
  split at made
  · cases made; exact .inl rfl
  · split at made
    · exact .inr (.inr ⟨_, _, _, rfl, made⟩)
    · cases made; exact .inr (.inl ⟨_, _, _, rfl⟩)

/-- `Hooks.completeCall` keeps `inv`: a called instance's end completes the Call that owns its root. -/
theorem completeCall_keeps {inv : State → Prop} (ops : WorkOps program inv) {hooks : Feature.Work.WorkHooks}
    {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} (writes : WritesKeep inv write) {ctx : Ctx}
    {header : Header} {payload : ActivityPayload} {root : ScopeOccurrence} {owner : Occurrence} {state after : State}
    (holds : inv state) (member : root ∈ state.scopes) (owned : owner ∈ state.occurrences)
    (link : root.occurrence = some owner.id) (listened : CalledListened inv (hooks.calledListen ctx))
    (ran : Feature.Work.completeCall hooks write ctx header payload root owner state = .ok after) : inv after := by
  unfold Feature.Work.completeCall at ran
  split at ran
  · obtain ⟨_, listenedState, _, returned⟩ := returnFromCall_passed ran
    obtain ⟨heard, returned⟩ := returned
    obtain ⟨first, passed, made, ⟨⟨_, wrote⟩, rfl⟩⟩ := returned
    obtain ⟨holds, heardScopes, heardOccurrences, _⟩ := listened _ _ _ _ _ holds heard
    rw [← heardScopes] at member
    rw [← heardOccurrences] at owned
    have firstKept : inv first ∧ first.scopes = listenedState.scopes ∧ first.occurrences = listenedState.occurrences := by
      rcases made with rfl | ⟨_, _, _, rfl⟩ | ⟨_, _, _, ⟨outward, wrote'⟩⟩
      · exact ⟨holds, rfl, rfl⟩
      · exact ⟨ops.write _ _ _ _ holds, (ops.kept _ _).2, (ops.kept _ _).1⟩
      · obtain ⟨kept, scopes, occurrences, -⟩ := writes holds (fun own => by rw [outward] at own; cases own) wrote'
        exact ⟨kept, scopes, occurrences⟩
    obtain ⟨holds, scopes, occurrences⟩ := firstKept
    obtain ⟨holds, scopes', occurrences', -⟩ := completionLocals_keeps ops writes holds wrote
    exact ops.completeOwner _ _ _ _ _ _ holds (by rw [scopes', scopes]; exact member)
      (by rw [occurrences', occurrences]; exact owned) link fun _ same => by cases same
  all_goals cases ran

/-- `WorkOps.enter` behind the journal facts of the locals entered, which it reads nothing of. -/
theorem enterRecorded_keeps {inv : State → Prop} (ops : WorkOps program inv) {occurrence : Occurrence}
    {state : State} (holds : inv state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    {element : ElementId} (named : element = occurrence.element)
    (locals : List (String × Value)) (facts : List WriteFact) :
    let entered := ((state.recordWrites facts).enterScope element occurrence.scope locals (some occurrence.id) true).1
    inv entered ∧ entered.occurrences = state.occurrences ∧
      (∀ root ∈ entered.scopes, root.calledInstance.isSome → root ∈ state.scopes) ∧ Laws.State.StagesKept state entered := by
  have same := Laws.State.recordWrites_eq state facts
  obtain ⟨kept, occurrences, called, stages⟩ := ops.enter (state.recordWrites facts) element locals occurrence (ops.recordWrites _ _ holds)
    (by rw [same]; exact member) begun named
  exact ⟨kept, occurrences.trans (by rw [same]), fun root inside isCalled => by
    have := called root inside isCalled; rw [same] at this; exact this,
    .trans (by rw [same]; exact .of_scopes rfl (.refl _) (Laws.State.instanceOf_congr rfl rfl) rfl fun _ inside => .inl inside) stages⟩

/-- An Activity's inputs, entered as its own scope occurrence or bound in the instance's, keep `inv` and its begun
occurrence, and add no called root. -/
theorem enterLocal_keeps {inv : State → Prop} (ops : WorkOps program inv) {header : Header} {payload : ActivityPayload}
    {inputs : List (String × Value)} {occurrence : Occurrence} {state : State} (holds : inv state) (member : occurrence ∈ state.occurrences)
    (begun : occurrence.begun = true) (named : header.id = occurrence.element) :
    inv (Feature.Work.enterLocal program header payload inputs occurrence state) ∧
      occurrence ∈ (Feature.Work.enterLocal program header payload inputs occurrence state).occurrences ∧
      ∀ root ∈ (Feature.Work.enterLocal program header payload inputs occurrence state).scopes, root.calledInstance.isSome →
        root ∈ state.scopes := by
  unfold Feature.Work.enterLocal Feature.Work.enterInputs
  split
  · obtain ⟨facts, shown⟩ : ∃ facts, state.bindingFacts occurrence.scope inputs (state.occurrenceSource occurrence.id) = facts := ⟨_, rfl⟩
    rw [shown]
    have recorded := Laws.State.recordWrites_eq state facts
    have same := Laws.State.bindLocals_same (state.recordWrites facts) occurrence.scope inputs
    exact ⟨ops.bind _ _ _ (ops.recordWrites _ _ holds) (by rw [recorded]; exact member),
      by rw [same.occurrences, recorded]; exact member, fun _ inside _ => by rw [same.scopes, recorded] at inside; exact inside⟩
  split
  · exact ⟨holds, member, fun _ inside _ => inside⟩
  · obtain ⟨entered, same, called, _⟩ := enterRecorded_keeps ops holds member begun named inputs _
    exact ⟨entered, same ▸ member, called⟩

/-- An Event's frame with its inputs keeps `inv`, its begun occurrence and what a throw's trigger reads. -/
theorem enterEvent_keeps {inv : State → Prop} {ctx : Ctx} (ops : WorkOps ctx.program inv) {header : Header} {payload : EventPayload}
    {occurrence : Occurrence} {state after : State} (holds : inv state) (member : occurrence ∈ state.occurrences)
    (begun : occurrence.begun = true) (named : header.id = occurrence.element)
    (ran : Feature.Work.enterEvent ctx header payload occurrence state = .ok after) :
    inv after ∧ occurrence ∈ after.occurrences ∧ Laws.State.StagesKept state after := by
  unfold Feature.Work.enterEvent at ran
  obtain ⟨inputs, _, ran⟩ := ok_bind ran
  cases ran
  unfold Feature.Work.enterInputs
  split
  · exact ⟨holds, member, .refl _⟩
  · obtain ⟨entered, same, _, kept⟩ := enterRecorded_keeps ops holds member begun named inputs _
    exact ⟨entered, same ▸ member, kept⟩

/-- The job a crossing numbers changes only the issue table, so it keeps the occurrences. -/
theorem crossJob_occurrences (program : Program) (state : State) (occurrence : Occurrence) :
    (state.crossJob program occurrence).occurrences = state.occurrences := by
  rw [Laws.State.crossJob_eq]
  split
  · rw [Laws.State.activate_eq, Laws.State.issue_eq]
  · rfl

/-- An effect host's effect, opened past the job its crossed `asyncBefore` numbers (`State.crossJob`), keeps `inv`. -/
theorem crossedEffect_keeps {inv : State → Prop} {ctx : Ctx} (ops : WorkOps ctx.program inv) {occurrence : Occurrence} {state : State} (holds : inv state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (unstarted : (ctx.program.element? occurrence.element).bind (·.start?) = none) (role : occurrence.role = .element)
    (isActivity : ((ctx.program.element? occurrence.element).bind (·.activity?)).isSome = true)
    (detail : EffectDetail) :
    inv ((state.crossJob ctx.program occurrence).openItem (.effect detail) occurrence) := by
  have kept : occurrence ∈ (state.crossJob ctx.program occurrence).occurrences := by
    rw [crossJob_occurrences]; exact member
  exact (ops.openEffect _ _ _ (ops.crossJob state occurrence holds member) kept begun unstarted role isActivity).1

/-- A decision task's result write and completion keep `inv`. -/
theorem evaluateDecision_keeps {inv : State → Prop} (ops : WorkOps program inv) {hooks : Feature.Work.WorkHooks}
    {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} (writes : WritesKeep inv write) {ctx : Ctx}
    {header : Header} {work : RuleWork} {occurrence : Occurrence} {state after : State} (holds : inv state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (ran : Feature.Work.evaluateDecision hooks write ctx header work occurrence state = .ok after) : inv after := by
  unfold Feature.Work.evaluateDecision at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first
    | exact ops.completeBegun _ _ _ _ _ (ops.decide _ _ holds) (by rw [Laws.State.recordDecision_eq]; exact member) begun
        fun _ same => by cases same
    | exact ops.completeBegun _ _ _ _ _ (ops.write _ _ _ _ (ops.decide _ _ holds))
        (by rw [(ops.kept _ _).1, Laws.State.recordDecision_eq]; exact member) begun fun _ same => by cases same
    | (have wrote := writes (ops.decide _ _ holds) (fun same => by cases same)
         (by assumption : write ctx _ _ { rule := .outward, source := _ } _ = .ok _)
       exact ops.completeBegun _ _ _ _ _ wrote.1 (by rw [wrote.2.2.1, Laws.State.recordDecision_eq]; exact member) begun
         fun _ same => by cases same)

/-- A begun Call entering its called root and beginning its none start keeps `inv`. -/
theorem called_keeps {inv : State → Prop} (ops : WorkOps program inv) {occurrence : Occurrence} {state : State}
    (holds : inv state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (role : occurrence.role = .element) (isActivity : ((program.element? occurrence.element).bind (·.activity?)).isSome)
    (unowned : ∀ root ∈ state.scopes, root.calledInstance.isSome → root.occurrence ≠ some occurrence.id)
    (variables : List (String × Value)) (businessKey : Option String) (process : CalledProcess) (listed : process ∈ program.processes)
    (start : ElementId) (top : ∃ child ∈ program.processChildren process, child.header.id = start)
    {openStarts : ScopeOccurrenceId → State → Outcome} (opened : CalledOpened inv openStarts)
    {heard : State} (ran : openStarts (state.enterCalled program occurrence variables process.definition businessKey).2
      (state.enterCalled program occurrence variables process.definition businessKey).1 = .ok heard) :
    inv (heard.signal
        (.begin { element := start, scope := (state.enterCalled program occurrence variables process.definition businessKey).2 })) := by
  obtain ⟨entered, same, root⟩ :=
    ops.enterCalled state occurrence variables process.definition businessKey holds member begun role isActivity unowned
  have anchored : Laws.Flow.CalledAnchor program
      (state.enterCalled program occurrence variables process.definition businessKey).1 start
      (state.enterCalled program occurrence variables process.definition businessKey).2 := by
    obtain ⟨⟨entry, inside, named, called⟩, recorded⟩ :=
      Laws.State.enterCalled_root state program occurrence variables process.definition businessKey
    obtain ⟨child, child_inside, child_named⟩ := top
    exact ⟨⟨entry, inside, named, called⟩, _, recorded, process, listed, rfl, child, child_inside, child_named⟩
  have stands : ∃ entry ∈ (state.enterCalled program occurrence variables process.definition businessKey).1.scopes,
      entry.id = (state.enterCalled program occurrence variables process.definition businessKey).2 := root
  obtain ⟨kept, scopes, slots⟩ := opened _ _ _ entered stands ran
  unfold Laws.Flow.CalledAnchor at anchored
  rw [← scopes, ← slots] at anchored
  rw [← scopes] at stands
  exact ops.begin _ _ _ kept stands anchored

/-- The process a Call resolves is one the program declares. -/
theorem calledProcess_mem {ctx : Ctx} {header : Header} {work : CallWork} {process : CalledProcess}
    (resolved : Feature.Work.Call.calledProcess ctx header work = .ok process) : process ∈ ctx.program.processes := by
  unfold Feature.Work.Call.calledProcess at resolved
  split at resolved
  · cases resolved
  rw [apply_ite (fun x : Except Failure CalledProcess => x = .ok process)] at resolved
  split at resolved
  · cases resolved
  split at resolved
  · rename_i found
    cases resolved
    have member : process ∈ ctx.program.calledProcessFor ctx.program.options.calledElementResolution
        (ctx.program.caller header) work := by
      rw [found]; exact List.mem_singleton_self _
    exact Laws.IL.calledProcessFor_mem member
  · cases resolved

/-- The none start a Call begins (`Program.calledStart?`) is one of its called process's top-level elements. -/
theorem calledStart?_start {program : Program} {process : CalledProcess} {start : Header}
    (found : program.calledStart? process = some start) :
    ∃ child ∈ program.processChildren process, child.header.id = start.id := by
  rw [Laws.IL.calledStart?_eq] at found
  obtain ⟨child, inside, picked⟩ := List.exists_of_findSome?_eq_some found
  cases typed : child.start? with
  | none => rw [typed] at picked; cases picked
  | some pair =>
    rw [typed] at picked
    obtain ⟨header, payload⟩ := pair
    simp only [Option.bind_some] at picked
    split at picked
    · cases picked
      exact ⟨child, inside, by rw [Laws.Step.start?_header typed]⟩
    · cases picked

/-- A begun Call entering its called root and standing its none start's job there (R-37) keeps `inv`. -/
theorem calledStood_keeps {inv : State → Prop} (ops : WorkOps program inv) {occurrence : Occurrence} {state : State}
    (holds : inv state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (role : occurrence.role = .element) (isActivity : ((program.element? occurrence.element).bind (·.activity?)).isSome)
    (unowned : ∀ root ∈ state.scopes, root.calledInstance.isSome → root.occurrence ≠ some occurrence.id)
    (variables : List (String × Value)) (businessKey : Option String) (definition : DefinitionRef) (start : ElementId)
    {openStarts : ScopeOccurrenceId → State → Outcome} (opened : CalledOpened inv openStarts)
    {stand : ElementId → ScopeOccurrenceId → State → Outcome} (stood : CalledStood inv stand)
    {heard after : State} (ran : openStarts (state.enterCalled program occurrence variables definition businessKey).2
      (state.enterCalled program occurrence variables definition businessKey).1 = .ok heard)
    (standing : stand start (state.enterCalled program occurrence variables definition businessKey).2 heard = .ok after) :
    inv after := by
  obtain ⟨entered, _, root⟩ := ops.enterCalled state occurrence variables definition businessKey holds member begun role isActivity unowned
  obtain ⟨kept, scopes, _⟩ := opened _ _ _ entered root ran
  exact stood _ _ _ _ kept (scopes ▸ root) standing

/-- A Call's invocation keeps `inv`: it enters the called root and queues its none start's begin, or stands its job. -/
theorem invoke_keeps {inv : State → Prop} {ctx : Ctx} (ops : WorkOps ctx.program inv) {header : Header}
    {work : CallWork} {occurrence : Occurrence} {state after : State} (holds : inv state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true) (role : occurrence.role = .element)
    (isActivity : ((ctx.program.element? occurrence.element).bind (·.activity?)).isSome)
    (unowned : ∀ root ∈ state.scopes, root.calledInstance.isSome → root.occurrence ≠ some occurrence.id)
    {openStarts : ScopeOccurrenceId → State → Outcome} (opened : CalledOpened inv openStarts)
    {stand : ElementId → ScopeOccurrenceId → State → Outcome} (stood : CalledStood inv stand)
    (ran : Feature.Work.Call.invoke ctx header work occurrence openStarts stand state = .ok after) : inv after := by
  unfold Feature.Work.Call.invoke at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals first
    | (cases ran; done)
    | exact calledStood_keeps ops holds member begun role isActivity unowned _ _ _ _ opened stood (by assumption) ran
    | (cases ran
       have listed := calledProcess_mem (by assumption)
       have top := calledStart?_start (by assumption)
       exact called_keeps ops holds member begun role isActivity unowned _ _ _ listed _ top opened (by assumption))

/-- What a User Task's properties write (`Feature.Work.enterProperties`) goes through `write`, outward only: whatever
those writes keep, it keeps. -/
theorem enterProperties_keeps {motive : State → Prop}
    {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} {ctx : Ctx}
    {occurrence : Occurrence} {properties : List Mapping} {state after : State}
    (writes : ∀ scope values source s next, motive s → write ctx scope values { rule := .outward, source } s = .ok next →
      motive next)
    (holds : motive state) (ran : Feature.Work.enterProperties write ctx occurrence properties state = .ok after) :
    motive after := by
  unfold Feature.Work.enterProperties at ran
  refine Laws.foldlM_holds (holds := motive) _ (fun _ _ _ _ kept made => ?_) _ _ holds ran
  obtain ⟨_, _, made⟩ := ok_bind made
  exact writes _ _ _ _ _ kept made

/-- `Hooks.enterActivity` keeps `inv`, given that its outward writes keep it and leave the occurrences and the scope
occurrences; an entry that proceeds keeps the begun occurrence and adds no called root. -/
theorem enterActivity_keeps {inv : State → Prop} {ctx : Ctx} (ops : WorkOps ctx.program inv)
    {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome}
    (writes : ∀ scope values source s next, inv s → write ctx scope values { rule := .outward, source } s = .ok next →
      inv next ∧ next.occurrences = s.occurrences ∧ next.scopes = s.scopes)
    {header : Header} {payload : ActivityPayload} {occurrence : Occurrence} {state after : State}
    {entered : Option (List (String × Value))} (holds : inv state) (member : occurrence ∈ state.occurrences)
    (begun : occurrence.begun = true) (named : header.id = occurrence.element)
    (ran : Feature.Work.enterActivity write ctx header payload occurrence state = .ok (after, entered)) :
    inv after ∧ (entered.isSome → occurrence ∈ after.occurrences ∧
      ∀ root ∈ after.scopes, root.calledInstance.isSome → root ∈ state.scopes) := by
  unfold Feature.Work.enterActivity at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first
    | exact ⟨ops.hold _ _ holds member, nofun⟩
    | exact ⟨(enterLocal_keeps ops holds member begun named).1, fun _ => (enterLocal_keeps ops holds member begun named).2⟩
    | skip
  obtain ⟨kept, occurrences, scopes⟩ := enterProperties_keeps
    (motive := fun s => inv s ∧ s.occurrences = state.occurrences ∧ s.scopes = state.scopes)
    (fun _ _ _ _ _ held wrote =>
      have next := writes _ _ _ _ _ held.1 wrote
      ⟨next.1, next.2.1.trans held.2.1, next.2.2.trans held.2.2⟩) ⟨holds, rfl, rfl⟩ ‹_›
  exact ⟨(enterLocal_keeps ops kept (occurrences ▸ member) begun named).1,
    fun _ => ⟨(enterLocal_keeps ops kept (occurrences ▸ member) begun named).2.1,
      fun root inside called => scopes ▸ (enterLocal_keeps ops kept (occurrences ▸ member) begun named).2.2 root inside called⟩⟩

/-- `Hooks.openTimers` keeps `inv` and an opening's frame for a begun Activity that stands in a scope occurrence that stands:
each Timer is of a listener its task declares. -/
theorem openTimers_frame {inv : State → Prop} {hooks : Feature.Work.WorkHooks} {ctx : Ctx} (ops : WorkOps ctx.program inv)
    (issuer : ∀ s, inv s → Laws.State.IssuerFresh s) {header : Header} {payload : ActivityPayload} {occurrence : Occurrence}
    {state after : State} (holds : inv state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (stands : occurrence.scope ∈ Laws.State.standingKeys state)
    (activity : (ctx.program.element? occurrence.element).bind (·.activity?) = some (header, payload))
    (ran : Feature.Work.openTimers hooks ctx payload occurrence state = .ok after) :
    inv after ∧ Laws.Step.ArmFrame state after := by
  have listed : (payload.work.user?.map (·.timeouts)).getD [] = Laws.IL.timeoutsOf ctx.program occurrence.element := by
    unfold Laws.IL.timeoutsOf
    rw [activity]
    cases found : payload.work.user? <;> simp [found]
  unfold Feature.Work.openTimers at ran
  rw [listed] at ran
  refine Laws.foldlM_holds (holds := fun current => inv current ∧ Laws.Step.ArmFrame state current) _
    (fun current timeout next declared kept made => ?_) _ _ ⟨holds, .refl _⟩ ran
  obtain ⟨detail, _, made⟩ := Laws.ok_bind made
  cases made
  have standing := kept.2.kept _ member
  exact ⟨(ops.openTimeout current detail occurrence timeout.id kept.1 standing begun
      (List.any_eq_true.mpr ⟨timeout, declared, by simp⟩)).1,
    kept.2.trans (Laws.Step.openSubscription_armFrame (issuer _ kept.1) _ _
      (by simpa only [Laws.State.standingKeys, Laws.State.scopes_congr kept.2.scopeMap] using stands) _
      fun host hung => ⟨occurrence, standing, by simpa using hung, begun⟩)⟩

/-- `Hooks.behaveActivity` keeps `inv` for a begun occurrence that owns no called root, run on a state that kept `inv`
and holds the occurrence. -/
theorem behaveActivity_keeps {inv : State → Prop} {hooks : Feature.Work.WorkHooks} {ctx : Ctx}
    (ops : WorkOps ctx.program inv) {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} (writes : WritesKeep inv write) {header : Header} {payload : ActivityPayload} {occurrence : Occurrence}
    {inputs : List (String × Value)} {arrived state after : State} (holds : inv state) (member : occurrence ∈ state.occurrences)
    (begun : occurrence.begun = true)
    (unstarted : (ctx.program.element? occurrence.element).bind (·.start?) = none) (role : occurrence.role = .element)
    (unowned : ∀ root ∈ state.scopes, root.calledInstance.isSome → root.occurrence ≠ some occurrence.id)
    (activity : (ctx.program.element? occurrence.element).bind (·.activity?) = some (header, payload))
    (opened : CalledOpened inv (hooks.openCalled ctx)) (stood : CalledStood inv (hooks.standCalled ctx))
    (ran : Feature.Work.behaveActivity hooks write ctx header payload occurrence inputs arrived state = .ok after) :
    inv after := by
  have isActivity : ((ctx.program.element? occurrence.element).bind (·.activity?)).isSome = true := by rw [activity]; rfl
  unfold Feature.Work.behaveActivity at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals first
    | (cases ran; done)
    | (cases ran; exact ops.completeBegun _ _ _ _ _ holds member begun fun _ same => by cases same)
    | (rename_i detail _
       cases ran
       exact (ops.openUserTask _ detail _ holds member begun unstarted role isActivity).1)
    | (cases ran; exact (ops.openMessage _ _ _ holds member begun unstarted role isActivity).1)
    | (cases ran; exact crossedEffect_keeps ops holds member begun unstarted role isActivity _)
    | exact evaluateDecision_keeps ops writes holds member begun ran
    | exact invoke_keeps ops holds member begun role (by rw [activity]; rfl) unowned opened stood ran

/-! ## A Receive Task's delivery

A delivery `Step.fireItem` hands an Activity's item fits it (`Laws.State.FiredFits`, `Laws.Subscriptions.delivered_fits`),
so `triggerActivity` finds its channel: `activity-message-without-message` is unreachable from a well-formed state; the
code keeps the check. -/

/-- A Message's delivery on an Activity's item that waits for a Message checks its channel, correlation and payload. -/
theorem triggerActivity_message {hooks : Feature.Work.WorkHooks}
    {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} {ctx : Ctx} {header : Header}
    {payload : ActivityPayload} {item : OpenItem} {state : State} {delivery : DeliveryInput} {channel : MessageChannel}
    (waits : item.kind.view.channel = some channel) :
    Feature.Work.triggerActivity hooks write ctx header payload item (.message delivery) state =
      (if delivery.payload.any (!inValueDomain ctx.program.options.bounds ·) then .error (.rejected "value-outside-domain")
      else if delivery.trigger.channel? != some channel then .error (.rejected "message-channel-mismatch")
      else do
        let accepted ← match ctx.program.options.messageCorrelation with
          | .modeledKey =>
            if delivery.correlation.isEmpty then .ok true else .error (.unsupported "profile-message-correlation-api-criteria")
          | .apiCriteria => hooks.criteriaHold state item delivery.correlation
        if !accepted then .error (.rejected "message-correlation-mismatch")
        else do
          let mapped ← match item.kind.view.payload, delivery.payload with
            | true, some value => hooks.payloadBindings ctx state.logicalTimeMs payload.envelope.outputs value
            | true, none => .error (.rejected "message-payload-required")
            | false, some _ => .error (.rejected "message-payload-not-accepted")
            | false, none => .ok []
          admitValues ctx.program.options.bounds (delivery.variables.map (·.2))
          if !delivery.triggeredScopeVariables.isEmpty then
            .error (.unsupported "delivery-variables-triggered-scope-receive-task")
          else
            let state ← Feature.Work.deliveryLocals write ctx item.id.occurrence delivery.localVariables state
            .ok (state.signal (.complete item.id.occurrence .outgoing (.values (mapped ++ delivery.variables)) .outward))) := by
  unfold Feature.Work.triggerActivity
  simp only [waits]
  rfl

/-- A Timer's fire on an Activity's item that is no job (`Step.fireItem`) finds the item's Timer (`Laws.State.FiredFits`):
`activity-timer-without-timer` is unreachable from a well-formed state. -/
theorem triggerActivity_timer {hooks : Feature.Work.WorkHooks}
    {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} {ctx : Ctx} {header : Header}
    {payload : ActivityPayload} {item : OpenItem} {state : State} {at_ : Nat} (fits : Laws.State.FiredFits (.timer at_) item.kind)
    (unjobbed : item.kind.view.job = none) : ∃ timer, item.kind.view.timer = some timer ∧
      Feature.Work.triggerActivity hooks write ctx header payload item (.timer at_) state = Feature.Work.fireTimeout item timer at_ state := by
  rcases fits with timed | job
  · obtain ⟨timer, found⟩ := Option.isSome_iff_exists.mp timed
    refine ⟨timer, found, ?_⟩
    unfold Feature.Work.triggerActivity
    simp only [found]
  · rw [unjobbed] at job; cases job

/-! ## Calls

What a Call's own hooks do, for the former lanes of a called instance (`Kernel.Proofs.Former.Calls`): its arrival holds
the occurrence or invokes the called instance, and its return queues the completion of the Call occurrence that owns
the called root. -/

/-- An Activity's frame, where it has inputs or `framed` gives it one, is its own scope occurrence below its occurrence's,
which it owns. -/
theorem enterInputs_eq (framed : Bool) (header : Header) (inputs : List (String × Value)) (occurrence : Occurrence) (state : State) :
    Feature.Work.enterInputs framed header inputs occurrence state =
      if inputs.isEmpty && !framed then state
      else ((state.recordOwned occurrence inputs).enterScope header.id occurrence.scope inputs (some occurrence.id) true).1 := by
  unfold Feature.Work.enterInputs; rfl

/-- The work record that names a Call is that Call's. -/
theorem work_call {work : Work} {call : CallWork} (named : work.call? = some call) : work = .call call := by
  cases work with
  | call found => rw [Laws.IL.call?_call] at named; rw [Option.some.inj named]
  | none => rw [Laws.IL.call?_none] at named; cases named
  | manual => rw [Laws.IL.call?_manual] at named; cases named
  | user _ => rw [Laws.IL.call?_user] at named; cases named
  | receive _ => rw [Laws.IL.call?_receive] at named; cases named
  | service _ => rw [Laws.IL.call?_service] at named; cases named
  | send _ => rw [Laws.IL.call?_send] at named; cases named
  | script _ => rw [Laws.IL.call?_script] at named; cases named
  | rule _ => rw [Laws.IL.call?_rule] at named; cases named

/-- A Call's inputs enter a scope occurrence of its own, looping or not. -/
theorem enterLocal_call {program : Program} {header : Header} {payload : ActivityPayload} {work : CallWork} {inputs : List (String × Value)}
    {occurrence : Occurrence} {state : State} (called : payload.work.call? = some work) :
    Feature.Work.enterLocal program header payload inputs occurrence state =
      Feature.Work.enterInputs (program.framesElement (.activity header payload)) header inputs occurrence state := by
  unfold Feature.Work.enterLocal
  simp [Feature.Work.instanceFrames, called]

/-- What `Hooks.enterActivity` leaves: the occurrence held, or its inputs kept as locals on the state its properties'
writes left, which is the state it found for an Activity that is no User Task. -/
theorem enterActivity_eq {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome}
    {ctx : Ctx} {header : Header} {payload : ActivityPayload} {occurrence : Occurrence}
    {state after : State} {result : Option (List (String × Value))}
    (ran : Feature.Work.enterActivity write ctx header payload occurrence state = .ok (after, result)) :
    (after = state.hold occurrence ∧ result = none) ∨
      ∃ inputs written, result = some inputs ∧ (payload.work.user? = none → written = state) ∧
        after = Feature.Work.enterLocal ctx.program header payload inputs occurrence written := by
  unfold Feature.Work.enterActivity at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first
    | exact .inl ⟨rfl, rfl⟩
    | exact .inr ⟨_, _, rfl, fun _ => rfl, rfl⟩
    | exact .inr ⟨_, _, rfl, fun absent => by simp [absent] at *, rfl⟩

/-- A Call's behaviour invokes the called instance: it enters the called root of the process it selects with the called
initiator's binding (`Call.calledInitiator`) ahead of the Call's inputs evaluated against what the Call's own frame sees
in `state` (`Call.inputCopies`), opens its Event Sub-Process starts there (`WorkHooks.openCalled`), and queues its none
start's begin, whose instance start runs the called process's start listeners (`Step.openInstance`), or stands its job
there (`WorkHooks.standCalled`, R-37). -/
theorem behaveActivity_call {hooks : Feature.Work.WorkHooks} {behave : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} {ctx : Ctx} {header : Header}
    {payload : ActivityPayload}
    {work : CallWork} {occurrence : Occurrence} {inputs : List (String × Value)} {arrived state after : State}
    (called : payload.work.call? = some work)
    (ran : Feature.Work.behaveActivity hooks behave ctx header payload occurrence inputs arrived state = .ok after) :
    ∃ process initiator installed start key, Feature.Work.Call.calledProcess ctx header work = .ok process ∧
      Feature.Work.Call.calledInitiator ctx state occurrence process = .ok initiator ∧
      Feature.Work.Call.inputCopies ctx state occurrence work = .ok (some installed) ∧ ∃ heard,
        hooks.openCalled ctx (state.enterCalled ctx.program occurrence (initiator ++ installed) process.definition key).2
          (state.enterCalled ctx.program occurrence (initiator ++ installed) process.definition key).1 = .ok heard ∧
        (after = heard.signal
          (.begin { element := start,
                    scope := (state.enterCalled ctx.program occurrence (initiator ++ installed) process.definition key).2 }) ∨
          hooks.standCalled ctx start (state.enterCalled ctx.program occurrence (initiator ++ installed) process.definition key).2
            heard = .ok after)
    := by
  unfold Feature.Work.behaveActivity at ran
  simp only [work_call called] at ran
  split at ran
  · cases ran
  · unfold Feature.Work.Call.invoke at ran
    simp only [bind, Except.bind] at ran
    repeat' split at ran
    all_goals first | (cases ran; done) | skip
    · exact ⟨_, _, _, _, _, by assumption, by assumption, by assumption, _, by assumption, .inr ran⟩
    · cases ran
      exact ⟨_, _, _, _, _, by assumption, by assumption, by assumption, _, by assumption, .inl rfl⟩

/-- A Call's begin whose entry proceeded entered the Activity's inputs as its own scope occurrence
(`Feature.Work.enterInputs`), and its behaviour on the state the entry left invokes the called instance as
`behaveActivity_call` says. -/
theorem beginCall_eq {hooks : Feature.Work.WorkHooks}
    {write behave : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} {ctx : Ctx} {header : Header}
    {payload : ActivityPayload} {work : CallWork} {occurrence : Occurrence} {inputs : List (String × Value)}
    {state entered after : State} (called : payload.work.call? = some work)
    (entry : Feature.Work.enterActivity write ctx header payload occurrence state = .ok (entered, some inputs))
    (ran : Feature.Work.behaveActivity hooks behave ctx header payload occurrence inputs state entered = .ok after) :
    ∃ framed inputs process initiator installed start key,
      entered = Feature.Work.enterInputs framed header inputs occurrence state ∧
      Feature.Work.Call.calledProcess ctx header work = .ok process ∧
      Feature.Work.Call.calledInitiator ctx entered occurrence process = .ok initiator ∧
        Feature.Work.Call.inputCopies ctx entered occurrence work = .ok (some installed) ∧ ∃ heard,
          hooks.openCalled ctx (entered.enterCalled ctx.program occurrence (initiator ++ installed) process.definition key).2
            (entered.enterCalled ctx.program occurrence (initiator ++ installed) process.definition key).1 = .ok heard ∧
          (after = heard.signal
            (.begin { element := start,
                      scope := (entered.enterCalled ctx.program occurrence (initiator ++ installed) process.definition key).2 }) ∨
            hooks.standCalled ctx start (entered.enterCalled ctx.program occurrence (initiator ++ installed) process.definition key).2
              heard = .ok after)
    := by
  rcases enterActivity_eq entry with ⟨_, absent⟩ | ⟨_, proceeded⟩
  · cases absent
  obtain ⟨_, _, unwritten, rfl⟩ := proceeded
  obtain rfl := unwritten (by rw [work_call called]; exact Laws.IL.user?_call work)
  obtain ⟨process, initiator, invoked⟩ := behaveActivity_call called ran
  obtain ⟨installed, start, invoked⟩ := invoked
  obtain ⟨key, selected, initiated, invoked⟩ := invoked
  obtain ⟨evaluated, heard, listened, ended⟩ := invoked
  exact ⟨_, _, process, initiator, installed, start, key, enterLocal_call called, selected, initiated, evaluated, heard,
    listened, ended⟩

/-- A writer that applies its writes in place and keeps every queue, scope occurrence and open item
(`Laws.Data.writeOutputs_inPlace`). -/
def WritesInPlace (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome) : Prop :=
  ∀ {ctx scope values writer state after}, write ctx scope values writer state = .ok after →
    after.batchSignals = state.batchSignals ∧ after.queuedSignals = state.queuedSignals ∧
      after.queuedTokens = state.queuedTokens ∧ after.batchTokens = state.batchTokens ∧ after.scopeMap = state.scopeMap ∧
      after.openItems = state.openItems

/-- A return from a called instance runs its called process's end listeners (`WorkHooks.calledListen`), then writes the
Call's output copies, outward and then local, if it has any, queued or, for a loop instance, in place through a `write`
that keeps every queue, scope occurrence and open item (`mid`), and then queues the completion of the Call occurrence
`owner`. -/
theorem completeCall_queues {hooks : Feature.Work.WorkHooks}
    {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome} (inPlace : WritesInPlace write)
    {ctx : Ctx} {header : Header} {payload : ActivityPayload}
    {root : ScopeOccurrence} {owner : Occurrence} {state after : State}
    (ran : Feature.Work.completeCall hooks write ctx header payload root owner state = .ok after) :
    ∃ process heard, process ∈ ctx.program.processes ∧ hooks.calledListen ctx process (.end false) root.id state = .ok heard ∧
    ∃ (mid : State) (queued : List Signal), (mid.queuedSignals = heard.queuedSignals ∧ mid.queuedTokens = heard.queuedTokens ∧
        mid.batchTokens = heard.batchTokens ∧ mid.scopeMap = heard.scopeMap ∧ mid.openItems = heard.openItems) ∧
      (∀ signal ∈ queued, ∃ scope outputs writer, signal = .write scope outputs writer) ∧
      after = { mid with batchSignals := heard.batchSignals ++ (queued ++ [.complete owner.id .outgoing (.activity .outputSet [] []) .outward]) } := by
  unfold Feature.Work.completeCall at ran
  split at ran
  · obtain ⟨process, heard, selected, returned⟩ := returnFromCall_passed ran
    obtain ⟨listened, returned⟩ := returned
    obtain ⟨first, passed, made, ⟨⟨_, wrote⟩, rfl⟩⟩ := returned
    refine ⟨process, heard, calledProcess_mem selected, listened, ?_⟩
    -- Each stage is the state, one queued write, or an in-place write that keeps the queues.
    have stage : ∀ s t, (t = s ∨ (∃ target writes writer, t = s.signal (.write target writes writer)) ∨
        ∃ target writes writer, write ctx target writes writer s = .ok t) →
        ∃ queued : List Signal, (∀ signal ∈ queued, ∃ scope outputs writer, signal = .write scope outputs writer) ∧
          t.batchSignals = s.batchSignals ++ queued ∧ t.queuedSignals = s.queuedSignals ∧ t.queuedTokens = s.queuedTokens ∧
          t.batchTokens = s.batchTokens ∧ t.scopeMap = s.scopeMap ∧ t.openItems = s.openItems := by
      rintro s t (rfl | ⟨target, writes, writer, rfl⟩ | ⟨_, _, _, wrote⟩)
      · exact ⟨[], by simp, by simp, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨[.write target writes writer], by simp, by simp [Laws.State.signal_eq], by simp [Laws.State.signal_eq],
          by simp [Laws.State.signal_eq], by simp [Laws.State.signal_eq], by simp [Laws.State.signal_eq],
          by simp [Laws.State.signal_eq]⟩
      · obtain ⟨b, q, t, ⟨bt, m, i⟩⟩ := inPlace wrote
        exact ⟨[], by simp, by simp [b], q, t, bt, m, i⟩
    obtain ⟨queued, isWrite, batch, ⟨q, t, bt, ⟨m, i⟩⟩⟩ := stage _ _ (by
      rcases made with same | queued | ⟨target, writes, writer, ⟨-, wrote⟩⟩
      · exact .inl same
      · exact .inr (.inl queued)
      · exact .inr (.inr ⟨target, writes, writer, wrote⟩))
    have locals : passed = first ∨ (∃ target writes writer, passed = first.signal (.write target writes writer)) ∨
        ∃ target writes writer, write ctx target writes writer first = .ok passed := by
      rcases completionLocals_cases wrote with (same | queued) | ⟨_, _, -, wrote⟩
      · exact .inl same
      · exact .inr (.inl queued)
      · exact .inr (.inr ⟨_, _, _, wrote⟩)
    obtain ⟨queued', isWrite', batch', ⟨q', t', bt', ⟨m', i'⟩⟩⟩ := stage _ _ locals
    refine ⟨{ passed with batchSignals := heard.batchSignals }, queued ++ queued', ⟨q'.trans q, t'.trans t, bt'.trans bt,
      m'.trans m, i'.trans i⟩, fun signal member => ?_, ?_⟩
    · rcases List.mem_append.mp member with member | member
      · exact isWrite signal member
      · exact isWrite' signal member
    · simp only [Laws.State.signal_eq, batch', batch, List.append_assoc]
  all_goals cases ran

/-! ## A User Task's fields read only the names its element declares -/

open Kernel.Laws.IL (SameAt)
open Kernel.Laws.Hooks (Declared)

section Reads

variable {ctx : Ctx} {context : EvalContext} {variables : List (String × Value)}

theorem fieldValue_reads (declared : Declared ctx) {value : ValueSource}
    (same : SameAt (valueReads value) context.variables variables) :
    Feature.Work.fieldValue ctx { context with variables } value = Feature.Work.fieldValue ctx context value := by
  cases value with
  | literal text => rfl
  | expression body => simp only [Feature.Work.fieldValue, declared.expression same.computed]

theorem declaredField_reads (declared : Declared ctx) {α : Type} {field : Value → Except Failure (Option α)}
    {value : Option ValueSource} (same : ∀ source, value = some source → SameAt (valueReads source) context.variables variables) :
    Feature.Work.declaredField ctx { context with variables } field value = Feature.Work.declaredField ctx context field value := by
  cases value with
  | none => rfl
  | some source => simp only [Feature.Work.declaredField, fieldValue_reads declared (same source rfl)]

theorem candidates_reads (declared : Declared ctx) {entries : List ValueSource}
    (same : ∀ entry ∈ entries, SameAt (valueReads entry) context.variables variables) :
    Feature.Work.candidates ctx { context with variables } entries = Feature.Work.candidates ctx context entries := by
  have each : entries.mapM (fun entry => do Feature.Work.candidateField (← Feature.Work.fieldValue ctx { context with variables } entry)) =
      entries.mapM (fun entry => do Feature.Work.candidateField (← Feature.Work.fieldValue ctx context entry)) :=
    Laws.Hooks.mapM_members fun entry inside => by rw [fieldValue_reads declared (same entry inside)]
  simp only [Feature.Work.candidates, each]

/-- **A User Task's published detail reads only `userReads`.** -/
theorem userTaskDetail_reads (declared : Declared ctx) {task : UserWork} {inputs : List (String × Value)}
    (same : SameAt (userReads ctx.program.options task) context.variables variables) :
    Feature.Work.userTaskDetail ctx { context with variables } task inputs = Feature.Work.userTaskDetail ctx context task inputs := by
  have at_ {source : ValueSource} := Laws.IL.userReads_field (source := source) same
  have users := candidates_reads declared fun entry (inside : entry ∈ task.candidateUsers) => at_ (by simp [inside])
  have groups := candidates_reads declared fun entry (inside : entry ∈ task.candidateGroups) => at_ (by simp [inside])
  simp only [Feature.Work.userTaskDetail, users, groups,
    declaredField_reads declared (value := task.name) fun source found => at_ (by simp [found]),
    declaredField_reads declared (value := task.dueDate) fun source found => at_ (by simp [found]),
    declaredField_reads declared (value := task.followUpDate) fun source found => at_ (by simp [found]),
    declaredField_reads declared (value := task.priority) fun source found => at_ (by simp [found]),
    declaredField_reads declared (value := task.assignee) fun source found => at_ (by simp [found])]
  cases described : ctx.program.options.taskDescription with
  | informational => rfl
  | published =>
    simp only [declaredField_reads declared (value := task.description) fun source found => at_ (by simp [found, described])]

end Reads

/-! ## A Call's inputs at its invocation -/

/-- **A Call whose entry found its InputSet available finds it at its invocation** (`call-inputs-unavailable`): the
entry decided availability on the copied mappings (`Call.inputsUnavailable`) over the frame and context the invocation
copies from (`Call.inputCopies`), and a copy list is unavailable only where those mappings are
(`Laws.Hooks.spliceCopies_none`). -/
theorem inputCopies_available {ctx : Ctx} {work : CallWork} {occurrence : Occurrence} {state : State}
    (available : Feature.Work.Call.inputsUnavailable ctx work occurrence state = false) :
    Feature.Work.Call.inputCopies ctx state occurrence work ≠ .ok none := fun unavailable => by
  unfold Feature.Work.Call.inputCopies at unavailable
  unfold Feature.Work.Call.inputsUnavailable at available
  simp [Laws.Hooks.spliceCopies_none unavailable] at available

/-- Whether a Call's InputSet is unavailable reads only the Call's own frame and that frame's context. -/
theorem inputsUnavailable_congr {ctx : Ctx} {work : CallWork} {occurrence : Occurrence} {before after : State}
    (frame : after.ownScope occurrence.id occurrence.scope = before.ownScope occurrence.id occurrence.scope)
    (context : after.evalContext ctx.program (before.ownScope occurrence.id occurrence.scope) =
      before.evalContext ctx.program (before.ownScope occurrence.id occurrence.scope)) :
    Feature.Work.Call.inputsUnavailable ctx work occurrence after =
      Feature.Work.Call.inputsUnavailable ctx work occurrence before := by
  unfold Feature.Work.Call.inputsUnavailable
  rw [frame, context]

/-- A Call's entry that proceeds found its InputSet available in the state it leaves, the Call's frame entered. -/
theorem enterActivity_callAvailable {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome}
    {ctx : Ctx} {header : Header} {payload : ActivityPayload} {work : CallWork} {occurrence : Occurrence}
    {state entered : State} {inputs : List (String × Value)} (called : payload.work.call? = some work)
    (ran : Feature.Work.enterActivity write ctx header payload occurrence state = .ok (entered, some inputs)) :
    Feature.Work.Call.inputsUnavailable ctx work occurrence entered = false := by
  have isCall := work_call called
  unfold Feature.Work.enterActivity at ran
  simp only [isCall, Laws.IL.user?_call, Laws.IL.call?_call, Option.map_none, Option.getD_none, List.isEmpty_nil,
    ↓reduceIte, bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals simp_all

/-- Where a raised Call's pass writes its local map (`Feature.Work.raisedLocalTarget`) is the Call's own frame, looked
up, or the called root's parent. -/
theorem raisedLocalTarget_some {ctx : Ctx} {root : ScopeOccurrence} {own : List (String × Value)} {state : State}
    {target : ScopeOccurrenceId} (ran : Feature.Work.raisedLocalTarget ctx root own state = .ok (some target)) :
    (∃ call, root.occurrence = some call ∧ state.localScope? call = some target) ∨ root.parent = some target := by
  unfold Feature.Work.raisedLocalTarget at ran
  split at ran
  · rename_i element call caller _ owned parent
    split at ran
    · cases ran
    generalize placed : Feature.Work.localPlace ctx element call caller state = place at ran
    cases place with
    | «instance» | besidePath => simp [Feature.Work.localTarget] at ran
    | enclosing =>
      simp only [Feature.Work.localTarget, Except.ok.injEq, Option.some.injEq] at ran
      exact .inr (ran ▸ parent)
    | frame frame =>
      cases frame with
      | none => simp [Feature.Work.localTarget] at ran
      | some frame =>
      simp only [Feature.Work.localTarget, Except.ok.injEq, Option.some.injEq] at ran
      subst ran
      refine .inl ⟨call, owned, ?_⟩
      simp only [Feature.Work.localPlace] at placed
      split at placed
      · injection placed
      · split at placed <;> (try split at placed) <;> cases placed
  · cases ran

end Kernel.Laws.Work
