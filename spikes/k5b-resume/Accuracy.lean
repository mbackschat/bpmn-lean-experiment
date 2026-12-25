module

public import AccuracyLaws
import all AccuracyLaws
public import EqualRead
public import Kernel.Laws.Subscriptions
public import Kernel.Laws.Flow
public import Kernel.Laws.Work
public import Kernel.Laws.Starts
public import Kernel.Laws.Scopes
public import Kernel.Laws.MultiInstance
public import Kernel.Laws.Propagation
import all Kernel.Feature.MultiInstance
public import Kernel.Feature.Scopes
import all Kernel.Feature.Scopes
public import Kernel.Feature.Data
public import Kernel.Feature.Flow
public import Kernel.Feature.Work
public import Kernel.Feature.Compensation
import all Kernel.Feature.Compensation
public import Kernel.Step
import all Kernel.Step
public import Kernel.Laws.Step.Commit
public import Kernel.Laws.Step.CompactedKeys
public import Kernel.Laws.Step.Covers
public import Kernel.Laws.Step.EndsFrames
public import Kernel.Laws.Step.Order
public import Kernel.Laws.Step.Ran
public import Kernel.Laws.State.Chain
public import Kernel.Laws.State.Tree
public import Kernel.Laws.Hooks.Refs
public import Kernel.Proofs.Step
public import Kernel.Proofs.Step.Subscriptions
public import Kernel.Laws.State.Writes
public import Kernel.Laws.State.RemovalKeeps
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Laws.Subscriptions
import all Kernel.State
import all Kernel.State.Wait
import all Kernel.State.Summarized
import all Kernel.State.Items
import all Kernel.State.Tree
import all Kernel.State.Busy
import all Kernel.State.Variables
import all Kernel.State.Occurrence
import all Kernel.State.Removal
import all Kernel.Hooks
import all Kernel.Step.Begin
import all Kernel.IL.Types
import Kernel.Laws.Admission.Flow
import all Kernel.Laws.Data
import Kernel.Proofs.State
import Kernel.Proofs.Step.Contract
import all Kernel.Feature.Work
import all Kernel.Feature.Work.Call
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Propagation
import all Kernel.Feature.Propagation.Candidates
import Kernel.Proofs.MultiInstance.Hooks
import Kernel.Laws.Work
import Kernel.Laws.Step
import Kernel.Laws.State.RangeScopes
import Kernel.Laws.State.Begin
import Kernel.Proofs.Step.Scopes
import Kernel.Proofs.Step.Queue
import Kernel.Laws.Scopes
import all Kernel.Feature.Flow
import all Kernel.Step.Commit
public import Kernel.Proofs.Concurrency.Excluded
public import Kernel.Proofs.Concurrency.Sole
public import Kernel.Proofs.Concurrency.Unframed
public import Kernel.Proofs.Concurrency.Held
public import Kernel.Laws.AdmissionRegistry
public import Kernel.Laws.Admission.Subscriptions
public import Kernel.Laws.Admission.Profile
import Kernel.Laws.Admission.Scopes
import Kernel.Laws.Registry
import Kernel.Laws.Listeners
import Kernel.Laws.Step.Elements
import all Kernel.Registry
import all Kernel.Laws.Admission.Profile
public import Kernel.Step.Context
import all Kernel.Step.Context
import all Kernel.Feature.Listeners
import all Kernel.IL.Types.Work

/-! The accuracy of open Conditional items, second part: the begins, the units, the inputs, a whole closure, and the wiring from admission. What accuracy is and
what keeps it stands in `AccuracyLaws`; the two are one text, apart because together they reach the 2 GiB one Lean process may use. -/

@[expose] public section
namespace K5bAccuracy
open Kernel Kernel.Laws.State
open Kernel.Feature.Subscriptions
open Kernel.Step (enabledUnits Enabled batchOf)
open Laws.State (RangeKeyed AttachedIndexed)

variable {ctx : Ctx} {s t : State}
variable {program : Program}

section Moded
variable [Waits]
variable {f : ScopeOccurrenceId → ScopeOccurrenceId} {h : OccurrenceId → OccurrenceId}
variable {awaits : OpenItem → Prop}

/-! ## The begin of each element kind -/

/-- A held occurrence touches no condition. -/
theorem Upkept.holds {awaits : OpenItem → Prop} (kept : Upkept ctx awaits (Excused ctx) s) {host : Occurrence} (unhung : Unhung s host.id) :
    Upkept ctx awaits (Excused ctx) (s.hold host) :=
  have held := hold_rekinds unhung
  kept.same held.1 held.2

/-- Nothing hangs on a begun occurrence bare of items. -/
theorem unhung_bare {host : Occurrence} (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id) : Unhung s host.id :=
  fun item inside at_ => (bare item inside).1 (by unfold OpenItem.attachedTo; rw [at_]; rfl)

theorem enterInputs_slots (framed : Bool) (header : Header) (inputs : List (String × Value)) (host : Occurrence) :
    (Feature.Work.enterInputs framed header inputs host s).slots = s.slots := by
  rw [Laws.Work.enterInputs_eq]
  split
  · rfl
  · rw [enterScope_eq]; unfold State.recordOwned; rw [recordWrites_eq]

theorem enterInputs_items (framed : Bool) (header : Header) (inputs : List (String × Value)) (host : Occurrence) :
    (Feature.Work.enterInputs framed header inputs host s).openItems = s.openItems := by
  rw [Laws.Work.enterInputs_eq]
  split
  · rfl
  · rw [enterScope_eq]; unfold State.recordOwned; rw [recordWrites_eq]

/-- An Activity's entry opens and closes nothing. -/
theorem enterActivity_items {header : Header} {payload : ActivityPayload} {host : Occurrence} {result : Option (List (String × Value))}
    (ran : Feature.Work.enterActivity Feature.Data.writeOutputs ctx header payload host s = .ok (t, result)) : t.openItems = s.openItems := by
  have locals : ∀ {u : State} {inputs}, u.openItems = s.openItems →
      (Feature.Work.enterLocal ctx.program header payload inputs host u).openItems = s.openItems := fun {u inputs} same => by
    unfold Feature.Work.enterLocal
    split
    · unfold State.bindLocals; rw [recordWrites_eq]; exact same
    · rw [enterInputs_items]; exact same
  unfold Feature.Work.enterActivity at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first
    | (rw [Laws.Hooks.hold_eq, putHeld_eq]; done)
    | exact locals rfl
    | exact locals (Laws.Work.enterProperties_keeps (motive := fun u => u.openItems = s.openItems)
        (fun _ _ _ _ _ held wrote => (Laws.Data.writeOutputs_inPlace wrote).2.2.2.2.2.trans held) rfl (by assumption))

/-- An Activity's entry that goes on holds nothing. -/
theorem enterActivity_held {header : Header} {payload : ActivityPayload} {host : Occurrence} {inputs : List (String × Value)}
    (ran : Feature.Work.enterActivity Feature.Data.writeOutputs ctx header payload host s = .ok (t, some inputs)) {id : OccurrenceId}
    (unheld : s.slots.heldMap[id]? = none) : t.slots.heldMap[id]? = none := by
  have locals : ∀ {u : State} {inputs}, u.slots.heldMap[id]? = none →
      (Feature.Work.enterLocal ctx.program header payload inputs host u).slots.heldMap[id]? = none := fun {u inputs} same => by
    unfold Feature.Work.enterLocal
    split
    · unfold State.bindLocals; rw [recordWrites_eq]; exact same
    · rw [enterInputs_slots]; exact same
  unfold Feature.Work.enterActivity at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first
    | exact locals unheld
    | exact locals (Laws.Work.enterProperties_keeps (motive := fun u => u.slots.heldMap[id]? = none)
        (fun _ _ _ _ _ held wrote => (writeOutputs_shrinks wrote).held.absent held) unheld (by assumption))

/-- **An Activity's entry logs no write**, where its User Task has no properties, and queues nothing. -/
theorem enterActivity_logs {header : Header} {payload : ActivityPayload} {host : Occurrence} {inputs : List (String × Value)}
    (none_ : ∀ task, payload.work = .user task → task.properties = [])
    (ran : Feature.Work.enterActivity Feature.Data.writeOutputs ctx header payload host s = .ok (t, some inputs)) : Logged s t := by
  have empty : ((payload.work.user?.map (·.properties)).getD []) = [] := by
    cases work : payload.work <;> simp only [Work.user?, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some]
    exact none_ _ work
  unfold Feature.Work.enterActivity at ran
  dsimp only at ran
  rw [empty] at ran
  simp only [bind, Except.bind, List.isEmpty_nil, ite_true] at ran
  repeat' split at ran
  all_goals cases ran
  unfold Feature.Work.enterLocal
  split
  · unfold State.bindLocals; rw [recordWrites_eq]; exact ⟨rfl, rfl⟩
  · rw [Laws.Work.enterInputs_eq]
    split
    · exact ⟨rfl, rfl⟩
    · rw [enterScope_eq]; unfold State.recordOwned; rw [recordWrites_eq]; exact ⟨rfl, rfl⟩

/-- An interruption logs no write and queues nothing. -/
theorem interruptInside_logs (formed : WellFormed ctx.program s) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) (handled : Option InstanceFailure) :
    Logged s (ctx.interruptInside scope keep handled s) ∧ allSignals (ctx.interruptInside scope keep handled s) = allSignals s := by
  have cut : Cut s (s.withdrawHost scope) := by
    rcases withdrawHost_cases s scope with same | ⟨host, same⟩ <;> rw [same]
    · exact .refl _
    · exact .disarm formed.rangeKeyed formed.attached host
  have cleared : Logged s ((s.withdrawHost scope).clearInside ctx.positionLe scope keep) ∧
      allSignals ((s.withdrawHost scope).clearInside ctx.positionLe scope keep) = allSignals s :=
    ⟨cut.log.trans (by unfold State.clearInside State.recordCancelled; exact ⟨rfl, rfl⟩), (allSignals_clearInside ..).trans cut.queued⟩
  unfold Ctx.interruptInside
  dsimp only
  split <;> split <;> (try rw [handling_eq]) <;> (try rw [interrupt_eq]) <;> exact cleared

/-- **A Scope's entry that goes on logs no write and queues nothing.** -/
theorem enterSubProcess_logs {header : Header} {payload : ScopePayload} {occurrence : Occurrence} {entry : ScopeEntry} {scope : ScopeOccurrenceId}
    (formed : WellFormed ctx.program s) (ran : Feature.Scopes.enterSubProcess ctx header payload occurrence entry s = .ok (t, some scope)) :
    Logged s t ∧ allSignals t = allSignals s := by
  have enters : ∀ {u w : State}, Feature.Scopes.enter ctx header payload occurrence (.ok (w, none)) u = .ok (t, some scope) → Logged u t ∧ allSignals t = allSignals u := by
    intro u w ran
    unfold Feature.Scopes.enter at ran
    simp only [bind, Except.bind] at ran
    repeat' split at ran
    all_goals cases ran
    rw [enterScope_eq]; unfold State.recordOwned; rw [recordWrites_eq]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  unfold Feature.Scopes.enterSubProcess at ran
  dsimp only at ran
  repeat' split at ran
  all_goals first
    | cases ran; done
    | exact enters ran
    | (have clears := interruptInside_logs formed occurrence.scope (occurrence.id :: entry.inner.toList) entry.handled
       have into := enters ran
       exact ⟨clears.1.trans into.1, into.2.trans clears.2⟩)

/-- A Scope's entry that holds its occurrence found an input unavailable. -/
theorem enterSubProcess_waits {header : Header} {payload : ScopePayload} {occurrence : Occurrence} {entry : ScopeEntry}
    (ran : Feature.Scopes.enterSubProcess ctx header payload occurrence entry s = .ok (t, none)) :
    ∃ context, ctx.evaluateMappings context payload.envelope.inputs = .ok none := by
  have enters : ∀ {u : State} {unavailable}, Feature.Scopes.enter ctx header payload occurrence unavailable u = .ok (t, none) →
      ∃ context, ctx.evaluateMappings context payload.envelope.inputs = .ok none := by
    intro u unavailable ran
    unfold Feature.Scopes.enter at ran
    obtain ⟨inputs, evaluated, ran⟩ := Laws.ok_bind ran
    cases inputs with
    | none => exact ⟨_, evaluated⟩
    | some _ => cases ran
  unfold Feature.Scopes.enterSubProcess at ran
  dsimp only at ran
  repeat' split at ran
  all_goals first
    | cases ran; done
    | exact enters ran

/-- **Where an early interruption of a begin may stand**: the begin finds every earlier write offered and carries no offers; the start values it carries, if
any, are written only by a unit that may withdraw by them (`Waits.carries`), which its end state's queue may show. -/
def Early (ctx : Ctx) (element : ElementId) (offers : List WriteEvent) (writes : List (String × Value)) (s t : State) : Prop :=
  s.draft.offered = s.writes.length ∧ offers = [] ∧
    (writes = [] ∨ Unheld ctx element ∧ ((∀ signal ∈ allSignals t, signal ∈ allSignals s ∨ Shot signal) → Waits.carries))

/-- The hooks a begin runs, as `Kernel.Registry.hooks` registers them. -/
structure Begins (ctx : Ctx) (hooks : Hooks) (work : Feature.Work.WorkHooks) : Prop where
  openBegun : hooks.openBegun = openBegun
  evaluateRoot : hooks.evaluateRoot = evaluateRoot
  arriveStart : hooks.arriveStart = Feature.Starts.arriveStart
  enterActivity : hooks.enterActivity = Feature.Work.enterActivity Feature.Data.writeOutputs
  openTimers : hooks.openTimers = Feature.Work.openTimers work
  behaveActivity : hooks.behaveActivity = Feature.Work.behaveActivity work Feature.Data.writeOutputs
  openCalled : work.openCalled = openStarts
  opensArms : hooks.opensArms = Feature.Flow.opensArms
  arriveGateway : hooks.arriveGateway = Feature.Flow.arriveGateway
  arriveLink : hooks.arriveLink = Feature.Flow.arriveLink
  enterEvent : hooks.enterEvent = Feature.Work.enterEvent
  openCatch : hooks.openCatch = openCatch
  behaveCatch : hooks.behaveCatch = behaveCatch
  enterSubProcess : hooks.enterSubProcess = Feature.Scopes.enterSubProcess
  behaveSubProcess : hooks.behaveSubProcess = Feature.Scopes.behaveSubProcess
  standBefore : hooks.standBefore = Feature.Flow.standBefore
  enterBody : hooks.enterBody = Feature.MultiInstance.enterBody
  behaveBody : hooks.behaveBody = Feature.MultiInstance.behaveBody
  arriveThrow : hooks.arriveThrow = Feature.Propagation.arriveThrow
  unheard : ∀ event root s, hooks.processListen ctx event root s = .ok s

/-- What admission says of a program the lane walks. -/
structure Admits (ctx : Ctx) : Prop where
  edge : ctx.program.options.conditionalRetrigger = .edge
  plain : NamesDecide ctx
  apart : Apart ctx
  unbound : ∀ id, (ctx.program.element? id).isSome = true → ctx.program.boundary? id = none
  /-- An instance that is its own frame binds no inputs (`activity.inputMappings`). -/
  unmapped : ∀ id header payload, (ctx.program.element? id).bind (·.activity?) = some (header, payload) →
    Feature.Work.instanceFrames payload = true → payload.envelope.inputs = []
  named : ∀ element ∈ ctx.program.elements, ctx.program.element? element.header.id = some element
  /-- No User Task has properties (`work.user.property`). -/
  unpropertied : ∀ id header payload, (ctx.program.element? id).bind (·.activity?) = some (header, payload) → ∀ task, payload.work = .user task → task.properties = []
  /-- No Terminate End stands as a job (`job.asynchronous.event`). -/
  unmarked : ∀ element, (ctx.program.element? element).any (·.jobBefore) = true → ¬ Terminates ctx element
  ordered : ctx.program.options.branchSchedule = .orderInvariant
  /-- No body holds counters (`profile.multiInstanceCounters.cibLocals.orderInvariant`). -/
  uncounted : ctx.program.options.multiInstanceCounters = .none
  /-- No called start stands as its job (`job.asynchronous.calledStart`). -/
  unstood : ∀ process ∈ ctx.program.processes, ∀ start, ctx.program.calledStart? process = some start → ctx.program.startStands start.id = false

/-- An identity has one occurrence. -/
theorem same_occurrence {program : Program} (formed : WellFormed program s) {one two : Occurrence} (first : one ∈ s.occurrences) (second : two ∈ s.occurrences)
    (same : one.id = two.id) : one = two := by
  obtain ⟨id, at_⟩ := mem_occurrenceList.mp first
  obtain ⟨id', at'⟩ := mem_occurrenceList.mp second
  have keyed := formed.distinct.occurrencesKeyed _ _ at_
  have keyed' := formed.distinct.occurrencesKeyed _ _ at'
  rw [← keyed, same, keyed', at'] at at_
  exact (Option.some.inj at_).symm

/-- **An Activity's begin in the lane**: held, or run to its behaviour. `unhung` holds of a fresh occurrence, on which nothing hangs. -/
theorem beginActivity_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    (ops : Laws.Work.WorkOps ctx.program (WellFormed ctx.program))
    {header : Header} {payload : ActivityPayload} {host : Occurrence} (based : base ctx.program s)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (member : host ∈ s.occurrences) (begun : host.begun = true)
    (unheld : s.slots.heldMap[host.id]? = none) (drained : s.draft.offered = s.writes.length)
    (unstarted : (ctx.program.element? host.element).bind (·.start?) = none) (role : host.role = .element)
    (unowned : Laws.Flow.OwnsNone s host.id) (named : header.id = host.element)
    (activity : (ctx.program.element? host.element).bind (·.activity?) = some (header, payload))
    (unhung : ∀ item ∈ itemList s.openItems, (itemCondition? ctx item).isSome = true → item.kind.view.conditional ≠ none → item.attachedTo = some host.id →
      Step.opensBoundaries payload.envelope = true)
    (ran : Step.runStages hooks ctx host (Step.activityEntry hooks ctx header payload host) s = .ok t) :
    t = s.hold host ∨ Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨entered, _, entering, stages⟩ := Laws.Step.runStages_ok ran
  obtain ⟨inputs, entry, rfl⟩ := Laws.Step.activityEntry_ok entering
  obtain ⟨enteredBase, proceeds⟩ := contract.enterActivity _ _ _ _ _ _ _ based member begun named
    (Laws.Step.unscoped_of Laws.Step.activity?_scope? (by rw [activity]; rfl)) unowned entry
  rw [begins.enterActivity] at entry
  have items := enterActivity_items entry
  have ran_ := entry
  have entered_ := enterActivity_upkept admits.plain (admits.unmapped _ _ _ activity) (kept.awaitsMore fun _ => False.elim)
    (implies _ _ based) (implies _ _ enteredBase) entry
  rcases stages with ⟨nothing, rfl⟩ | ⟨next, proceeding, staged⟩
  · obtain rfl := Option.map_eq_none_iff.mp nothing
    rw [← begins.enterActivity] at entry
    rcases entered_ with ⟨held, -⟩ | -
    · exact .inl held
    · rcases Laws.Work.enterActivity_eq (begins.enterActivity ▸ entry) with ⟨held, -⟩ | ⟨_, _, some_, -⟩
      · exact .inl held
      · cases some_
  obtain ⟨inputs, rfl, rfl⟩ := Option.map_eq_some_iff.mp proceeding
  obtain ⟨stands, standing, roots⟩ := proceeds rfl
  have keptE := entered_.resolve_left fun held => nomatch held.2
  have logs := enterActivity_logs (admits.unpropertied _ _ _ activity) ran_
  refine .inr (afterEntry_upkept implies phases contract pipeline begins.openBegun admits.edge admits.apart (caught := false) enteredBase keptE stands begun standing (enterActivity_held ran_ unheld)
    ⟨fun opens => .inr (by rw [Laws.IL.activity_envelope activity]; exact Laws.Step.opensBoundaries_single opens), fun _ none_ => by cases none_⟩
    (fun item inside => unhung item (items ▸ inside)) (fun item inside same => ⟨rfl, fun condition => by
      obtain ⟨found, present, foundId, element, -⟩ := (implies _ _ enteredBase).owned.itemOccurrences item inside
      obtain rfl := same_occurrence (implies _ _ enteredBase) present stands (foundId.trans same)
      unfold itemCondition? at condition; rw [← element, activity_conditionless admits.unbound activity] at condition; cases condition⟩) nofun
    (.inr (.inl ⟨rfl, by rw [logs.1, logs.2]; exact drained⟩)) (fun _ none_ => by cases none_)
    (fun openedBase frame timing => ?_) (fun armedBase frame keptA behaved => ?_) staged)
  · have framed := (contract.openTimers _ _ _ _ _ _ openedBase (frame.occurrences _ stands) begun (frame.scopeStands standing) activity timing)
    dsimp only at timing
    rw [begins.openTimers] at timing
    exact openTimers_quiet admits.unbound ops (implies _ _ openedBase) (frame.occurrences _ stands) begun activity framed.1 framed.2.1 timing
  · dsimp only at behaved
    rw [begins.behaveActivity] at behaved
    exact behaveActivity_upkept admits.apart admits.plain ops begins.openCalled admits.unstood (keptA.awaitsMore fun _ awaited => nomatch awaited.2) (implies _ _ armedBase)
      (frame.occurrences _ stands) begun unstarted role (roots.of_scopes fun _ inside => frame.scopes ▸ inside) activity behaved

/-- A begin whose entry opens no scope occurrence and arms no Timer, and on whose occurrence nothing hangs, up to its behaviour. -/
theorem beginPlain_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    {host : Occurrence} {boundaries : Bool} {behave : State → Outcome} (based : base ctx.program s)
    (kept : Upkept ctx (opensItem host none · = true) (Excused ctx) s) (member : host ∈ s.occurrences) (begun : host.begun = true)
    (standing : Laws.Step.ScopeStands s host.scope) (unheld : s.slots.heldMap[host.id]? = none) (opens : Laws.Step.Opens ctx.program host s boundaries none)
    (early : boundaries = false ∨ s.draft.offered = s.writes.length)
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (behaves : ∀ {armed after}, base ctx.program armed → Laws.Step.BeginFrame s armed → Upkept ctx (fun _ => False) (Excused ctx) armed →
      behave armed = .ok after → Upkept ctx (fun _ => False) (Excused ctx) after)
    (ran : Step.afterEntry hooks ctx host { boundaries, behave } s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t :=
  afterEntry_upkept implies phases contract pipeline begins.openBegun admits.edge admits.apart (caught := false) based kept member begun standing unheld opens
    (fun item inside _ _ hangs => absurd hangs (bare item inside).1) (fun item inside same => absurd same (bare item inside).2) nofun
    (early.elim (fun none_ => .inl ⟨none_, rfl, rfl⟩) fun paid => .inr (.inl ⟨rfl, paid⟩)) (fun _ none_ => by cases none_)
    (fun _ _ timing => by cases timing; exact .inl rfl)
    (fun armedBase frame keptA behaved => behaves armedBase frame (keptA.awaitsMore fun _ awaited => nomatch awaited.2) behaved) ran

/-- **A Gateway's begin in the lane.** -/
theorem beginGateway_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    {settled : State → OccurrenceId → Prop} (ops : Laws.Flow.JoinOps ctx.program (WellFormed ctx.program) settled)
    {header : Header} {payload : GatewayPayload} {host : Occurrence} (may : ∀ {u : State} {id}, WellFormed ctx.program u → settled u id → Endable ctx u id) (based : base ctx.program s)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (member : host ∈ s.occurrences) (begun : host.begun = true)
    (standing : Laws.Step.ScopeStands s host.scope) (unheld : s.slots.heldMap[host.id]? = none) (drained : s.draft.offered = s.writes.length) (named : (ctx.program.element? host.element).bind (·.gateway?) = some (header, payload))
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (ran : Step.runStages hooks ctx host (Step.gatewayEntry hooks ctx header payload host) s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨element, found, gateway⟩ := Option.bind_eq_some_iff.mp named
  obtain ⟨_, _, entering, stages⟩ := Laws.Step.runStages_ok ran
  rw [Laws.Step.gatewayEntry_eq] at entering
  cases entering
  rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
  · cases absent
  cases proceeding
  refine beginPlain_upkept implies phases contract pipeline begins admits based (kept.awaitsMore fun _ => False.elim) member begun standing unheld
    ⟨fun _ => .inr (by rw [Laws.IL.gateway_envelope named]; rfl), fun _ none_ => by cases none_⟩ (.inr drained) bare (fun armedBase frame keptA arrived => ?_) staged
  rw [begins.arriveGateway] at arrived
  exact (Laws.Flow.arriveGateway_keeps (join_carried ops may) ⟨implies _ _ armedBase, keptA⟩ (frame.occurrences _ member) begun
    ⟨element, gateway, .inl found⟩ arrived).2

/-- **A Link Event's begin in the lane.** -/
theorem beginLink_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    {header : Header} {payload : EventPayload} {host : Occurrence} (based : base ctx.program s)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (member : host ∈ s.occurrences) (begun : host.begun = true)
    (standing : Laws.Step.ScopeStands s host.scope) (unheld : s.slots.heldMap[host.id]? = none)
    (isLink : ∃ name, payload.role = .linkCatch name ∨ payload.role = .linkThrow name)
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (ran : Step.runStages hooks ctx host (Step.eventEntry hooks ctx header payload host) s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨_, _, entering, stages⟩ := Laws.Step.runStages_ok ran
  rw [Laws.Step.eventEntry_link isLink] at entering
  cases entering
  rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
  · cases absent
  cases proceeding
  refine beginPlain_upkept implies phases contract pipeline begins admits based (kept.awaitsMore fun _ => False.elim) member begun standing unheld .nothing (.inl rfl) bare
    (fun armedBase frame keptA linked => ?_) staged
  rw [begins.arriveLink] at linked
  unfold Feature.Flow.arriveLink Feature.Flow.signalComplete at linked
  repeat' split at linked
  all_goals cases linked
  all_goals exact keptA.signal (.complete (endable_begun (implies _ _ armedBase) (frame.occurrences _ member) begun))

/-- An instance's delayed writes offered at its start Event's begin leave every condition accurate or excused. -/
theorem offerEntry_upkept {base : Program → State → Prop} (implies : ∀ program state, base program state → WellFormed program state)
    {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) (edge : ctx.program.options.conditionalRetrigger = .edge) {host : Occurrence} {interrupted : Bool}
    (based : base ctx.program s) (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (member : host ∈ s.occurrences)
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (ran : Step.offerEntry hooks ctx host s = .ok (t, interrupted)) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨offered, offering, rfl⟩ := Laws.Step.offerEntry_ok ran
  obtain ⟨offeredBase, frame, -⟩ := contract.evaluateBegun _ _ _ _ _ _ _ _ based offering
  rw [pipeline.begun] at offering
  obtain ⟨same, settled⟩ := begun_upkept edge (kept.awaitsMore fun _ => False.elim) (implies _ _ based) (implies _ _ offeredBase) member
    (frame.occurrences _ member) (fun _ none_ => by cases none_) (fun item inside _ _ hangs => absurd hangs (bare item inside).1)
    (fun _ none_ => by cases none_) (fun _ _ _ => rfl) (fun item inside _ same => absurd same (bare item inside).2) (fun _ inside => inside)
    (.inr (.inl fun item inside => by unfold opensItem; simp [(bare item inside).1, (bare item inside).2])) offering
  refine ⟨by simp [same.writes], fun item inside trigger condition => ?_, (kept.sorts.rekinds same).marked _⟩
  rcases settled item inside trigger condition with accurate | excused | ⟨own, -⟩
  · exact .inl (accurate.reads rfl rfl rfl rfl)
  · exact .inr (.inr (.inr (excused.moved ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl offered).items⟩ item.kind)))
  · obtain ⟨old, kind, at_, rfl⟩ := same.back (implies _ _ based).distinct.items inside
    exact absurd own (bare old (mem_itemList.mpr ⟨_, at_⟩)).2

/-- **S, off what the items hold**: the scope occurrence of a start's item declares its Event Sub-Process (`StartsPlaced`), and a Conditional
start stands alone (`Sorts.single`). -/
theorem Sorts.findable (sorts : Sorts ctx s) (apart : Apart ctx) (formed : WellFormed ctx.program s) (scope : ScopeOccurrenceId) : Findable ctx s scope := by
  rintro item inside at_ rfl _ met
  refine ⟨?_, fun other inside' element lies passive => sorts.single item inside other inside' at_ (passive_start.mp passive) lies element met⟩
  obtain ⟨child, declared, startOf⟩ := sorts.starts item inside at_
  obtain ⟨placed, listed, start, member, named, under⟩ := formed.startsPlaced item inside at_
  rw [← childrenOf_declaredAt] at listed
  obtain ⟨header, payload, triggered, isScope, starts, found⟩ := startOf
  obtain ⟨start', member', named', under'⟩ := Laws.Subscriptions.startEvent_under found
  obtain rfl := Laws.Admission.Flow.unique_of_nodup_map apart.ids start member start' member' (named.trans named'.symm)
  obtain rfl := Laws.Admission.Flow.unique_of_nodup_map apart.ids child declared placed (children_declared listed)
    (by rw [Laws.Step.scope?_header isScope]; exact Option.some.inj (under'.symm.trans under))
  exact ⟨child, listed, header, payload, triggered, isScope, starts, found⟩

/-- **An instance's start in the lane** (`Step.openInstance`): what stood unevaluated on its root's starts is evaluated. -/
theorem openInstance_settles {hooks : Hooks} {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    {root : ScopeOccurrenceId} {interrupted : Bool} (formed : WellFormed ctx.program s) (bound : s.draft.offered ≤ s.writes.length)
    (settled : ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger →
      Accurate ctx s item trigger ∨ (item.site = .start ∧ item.scope = root) ∨ Excused ctx s item)
    (sorts : Sorts ctx s) (ran : Step.openInstance hooks ctx root s = .ok (t, interrupted)) :
    Settled ctx t ∧ t.draft.offered ≤ t.writes.length ∧ (∀ item ∈ itemList t.openItems, ∃ old ∈ itemList s.openItems, old.id = item.id ∧ old.attachedTo = item.attachedTo) ∧
      Sorts ctx t := by
  rw [Laws.Step.openInstance_eq, begins.unheard, begins.evaluateRoot] at ran
  obtain ⟨heard, listened, ran⟩ := Laws.ok_bind ran
  cases listened
  obtain ⟨⟨evaluated, cut⟩, evaluation, ran⟩ := Laws.ok_bind ran
  obtain ⟨same, each⟩ := root_free admits.edge settled formed (sorts.findable admits.apart formed root) evaluation
  have back : ∀ item ∈ itemList evaluated.openItems, ∃ old ∈ itemList s.openItems, old.id = item.id ∧ old.attachedTo = item.attachedTo :=
    fun item inside => by
      obtain ⟨old, kind, at_, rfl⟩ := same.back formed.distinct.items inside
      exact ⟨old, mem_itemList.mpr ⟨_, at_⟩, rfl, rfl⟩
  cases cut <;> simp only [Bool.false_eq_true, ↓reduceIte] at ran <;> cases ran
  · exact ⟨each, by rw [same.offered, same.writes]; exact bound, back, sorts.rekinds same⟩
  · rw [Laws.Step.markOffered_ran]
    refine ⟨fun item inside trigger condition => (each item inside trigger condition).imp (·.reads rfl rfl rfl rfl) fun excused => ?_, by simp [same.writes], back, (sorts.rekinds same).marked _⟩
    exact excused.moved ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl evaluated).items⟩ item.kind

/-- **A start Event's begin in the lane.** Where it starts its instance, the conditions on its root's starts may stand unevaluated: a called
root's, which the Call opened. The root's own were evaluated before the begin (`Step.beginRoot`), or it armed none (`Laws.Flow.DefersArming`). -/
theorem beginStart_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    (ops : Laws.Starts.StartsOps (WellFormed ctx.program)) {header : Header} {payload : StartPayload} {host : Occurrence} (based : base ctx.program s)
    (bound : s.draft.offered ≤ s.writes.length) (sorts : Sorts ctx s)
    (settled : ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger → Accurate ctx s item trigger ∨
      (item.site = .start ∧ item.scope = host.scope ∧ Step.startsInstance s host.scope = true ∧ (host.scope == State.root && (ctx.program.standingStart? header.id).isNone) = false) ∨
        Excused ctx s item)
    (member : host ∈ s.occurrences) (begun : host.begun = true)
    (standing : Laws.Step.ScopeStands s host.scope) (unheld : s.slots.heldMap[host.id]? = none)
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (ran : Step.runStages hooks ctx host (Step.startEntry hooks ctx header payload host) s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨_, _, entering, stages⟩ := Laws.Step.runStages_ok ran
  rw [Laws.Step.startEntry_eq] at entering
  have arrive : ∀ {u v : State}, base ctx.program u → host ∈ u.occurrences → Upkept ctx (fun _ => False) (Excused ctx) u →
      hooks.arriveStart ctx header payload host u = .ok v → Upkept ctx (fun _ => False) (Excused ctx) v := fun baseU stands keptU arrived => by
    rw [begins.arriveStart] at arrived
    exact (Laws.Starts.arriveStart_keeps (starts_carried ops) ⟨implies _ _ baseU, keptU⟩ stands begun arrived).2
  have delayed : ∀ {u v : State}, base ctx.program u → host ∈ u.occurrences → Upkept ctx (fun _ => False) (Excused ctx) u →
      (∀ item ∈ itemList u.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id) →
      Step.offerDelayed hooks ctx host (hooks.arriveStart ctx header payload host) u = .ok v → Upkept ctx (fun _ => False) (Excused ctx) v :=
    fun baseU stands keptU bareU ran => by
      rw [Laws.Step.offerDelayed_eq] at ran
      obtain ⟨⟨offered, cut⟩, offering, ran⟩ := Laws.ok_bind ran
      obtain ⟨offeredBase, offeredFrame⟩ := Laws.Step.offerEntry_keeps contract phases.offered baseU offering
      have keptO := offerEntry_upkept implies contract pipeline admits.edge baseU keptU stands bareU offering
      dsimp only at ran
      split at ran
      · cases ran; exact keptO
      · exact arrive offeredBase (offeredFrame.occurrences _ stands) keptO ran
  -- A begin of an occurrence that opens nothing hands its behaviour a state whose items are the entered ones'.
  have proceed : ∀ {u : State}, base ctx.program u → host ∈ u.occurrences → Laws.Step.ScopeStands u host.scope → Upkept ctx (fun _ => False) (Excused ctx) u →
      (∀ item ∈ itemList u.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id) →
      Step.afterEntry hooks ctx host { behave := Step.offerDelayed hooks ctx host (hooks.arriveStart ctx header payload host) } u = .ok t →
      Upkept ctx (fun _ => False) (Excused ctx) t := fun {u} baseU stands standingU keptU bareU staged => by
    unfold Step.afterEntry Step.openStage at staged
    exact delayed baseU stands keptU bareU (by simpa [pipeline.silent, bind, Except.bind] using staged)
  split at entering
  · rename_i inner
    cases entering
    rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
    · cases absent
    cases proceeding
    have kept : Upkept ctx (fun _ => False) (Excused ctx) s := Settled.upkept (fun item inside trigger condition =>
      (settled item inside trigger condition).imp_right fun rest => rest.resolve_left fun ⟨_, _, starts, _⟩ => by simp [starts] at inner) bound sorts
    exact beginPlain_upkept implies phases contract pipeline begins admits based (kept.awaitsMore fun _ => False.elim) member begun standing unheld .nothing (.inl rfl) bare
      (fun armedBase frame keptA arrived => arrive armedBase (frame.occurrences _ member) keptA arrived) staged
  rename_i inner
  have opens : Step.startsInstance s host.scope = true := by simpa using inner
  split at entering
  · rename_i evaluated
    cases entering
    rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
    · cases absent
    cases proceeding
    exact proceed based member standing (Settled.upkept (fun item inside trigger condition =>
      (settled item inside trigger condition).imp_right fun rest => rest.resolve_left fun ⟨_, _, _, no⟩ => by rw [evaluated] at no; cases no) bound sorts) bare staged
  obtain ⟨⟨started, interrupted⟩, starting, entering⟩ := Laws.ok_bind entering
  obtain ⟨startedBase, startedFrame⟩ := Laws.Step.openInstance_keeps contract phases based starting
  obtain ⟨each, boundT, back, sorted⟩ := openInstance_settles begins admits (implies _ _ based) bound
    (fun item inside trigger condition => (settled item inside trigger condition).imp_right (·.imp_left fun h => ⟨h.1, h.2.1⟩)) sorts starting
  have bareT : ∀ item ∈ itemList started.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id := fun item inside => by
    obtain ⟨old, was, named, hung⟩ := back item inside
    rw [← hung, ← named]; exact bare old was
  cases interrupted <;> simp only [Bool.false_eq_true, ↓reduceIte] at entering <;> cases entering
  · rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
    · cases absent
    cases proceeding
    exact proceed startedBase (startedFrame.occurrences _ member) (startedFrame.scopeStands standing) (each.upkept boundT sorted) bareT staged
  · rcases stages with ⟨_, rfl⟩ | ⟨_, proceeding, _⟩
    · exact each.upkept boundT sorted
    · cases proceeding

/-- An occurrence's own item, opened: it waits for what the occurrence itself does next. -/
theorem Upkept.waitsOwn {awaits : OpenItem → Prop} (kept : Upkept ctx awaits (Excused ctx) s) (formed : WellFormed ctx.program s) (kind : OpenKind)
    (host : Occurrence) (own : ∀ item : OpenItem, item.id.occurrence = host.id → awaits item) (hears : HearsAt ctx kind host.element)
    (formedT : WellFormed ctx.program (s.openItem kind host)) : Upkept ctx awaits (Excused ctx) (s.openItem kind host) := by
  have keyed := formed.distinct.items
  have fresh : ∀ item ∈ itemList s.openItems, item.id ≠ ⟨host.id, .wait, .fresh s.issuing (s.issueNext + 1)⟩ := fun item inside same => by
    have issued := (formed.issued.items item inside).2.2 s.issuing (s.issueNext + 1) (by rw [same])
    exact absurd (formed.issuer.below _ _ issued) (by omega)
  have adds : ∀ item ∈ itemList (s.openItem kind host).openItems, item ∈ itemList s.openItems ∨
      item.id.occurrence = host.id ∧ item.scope = host.scope ∧ item.site = .wait := fun item inside => by
    rw [openItem_eq, putItem_eq] at inside
    rcases (mem_itemList_insert keyed).mp inside with rfl | ⟨old, -⟩
    · exact .inr ⟨rfl, rfl, rfl⟩
    · exact .inl old
  refine kept.added (scope := host.scope) (site := .wait) keyed ⟨by rw [openItem_eq, putItem_eq], by rw [openItem_eq, putItem_eq], by rw [openItem_eq, putItem_eq],
    by rw [openItem_eq, putItem_eq], by rw [openItem_eq, putItem_eq]; exact ⟨rfl, rfl⟩, by rw [openItem_eq, putItem_eq]; rfl, fun item inside => ?_,
    fun item inside => (adds item inside).imp_right And.right, by rw [openItem_eq, putItem_eq], (·.waits keyed host hears formedT)⟩
    fun item inside _ _ => (adds item inside).imp_right fun new => .inl (own item new.1)
  obtain ⟨_, at_⟩ := mem_itemList.mp inside
  obtain rfl := keyed _ _ at_
  rw [openItem_eq, putItem_eq]; dsimp only
  rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right fun same => fresh item inside (Std.LawfulEqCmp.eq_of_compare same).symm]; exact at_

/-- An Event's frame, entered. -/
theorem enterEvent_upkept {header : Header} {payload : EventPayload} {host : Occurrence}
    (kept : Upkept ctx (opensItem host none · = true) (Excused ctx) s) (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program t)
    (ran : Feature.Work.enterEvent ctx header payload host s = .ok t) :
    Upkept ctx (opensItem host none · = true) (Excused ctx) t ∧ t.openItems = s.openItems ∧ t.slots = s.slots := by
  unfold Feature.Work.enterEvent at ran
  obtain ⟨inputs, -, ran⟩ := Laws.ok_bind ran
  cases ran
  exact ⟨enterInputs_upkept kept formed formed', enterInputs_items .., enterInputs_slots ..⟩

theorem openCatch_opens {subscription : Subscription} {host : Occurrence} (ran : openCatch ctx subscription host s = .ok t) :
    ∃ kind, (∃ arming, waitKind ctx arming subscription = .ok (some kind)) ∧ t = s.openItem kind host := by
  unfold openCatch at ran
  obtain ⟨waits, waited, ran⟩ := Laws.ok_bind ran
  split at ran
  · cases ran; exact ⟨_, ⟨_, waited⟩, rfl⟩
  · cases ran

theorem behaveCatch_rekinds {host : Occurrence} (keyed : KeyedBy s.openItems) (ran : behaveCatch ctx host s = .ok t) : Rekinds s t := by
  unfold behaveCatch at ran
  obtain ⟨⟨mid, fired⟩, evaluation, ran⟩ := Laws.ok_bind ran
  cases ran
  rw [evaluateItems_evaluations] at evaluation
  have whole := (evaluations_rekinds _ _ _ (fun pair inside old at_ met => by
    obtain ⟨item, member, made⟩ := List.mem_filterMap.mp inside
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp made
    rw [Laws.Hooks.ownItems_eq_filter keyed] at member
    obtain ⟨key, stored⟩ := mem_itemList.mp (List.mem_filter.mp member).1
    obtain rfl := keyed _ _ stored
    rw [stored] at at_; cases at_; exact met) evaluation).trans (fired_rekinds mid none [] fired)
  rwa [show mid.recordDropped [] = mid by rw [recordDropped_eq]; simp] at whole

/-- A catch Event's begin runs the stages of the Event its element is. `Laws.Step.Arrives.atCatch` names a payload and not that it is the element's. -/
theorem dispatch_catch {hooks : Hooks} {host : Occurrence} {entry : ScopeEntry} {writes : List (String × Value)}
    (ran : Step.dispatch hooks ctx host entry writes s = .ok t) (caught : (((ctx.program.element? host.element).bind (·.event?)).bind (·.2.catch?)).isSome = true) :
    ∃ header payload subscription, header.id = host.element ∧ (ctx.program.element? host.element).bind (·.event?) = some (header, payload) ∧
      payload.role = .catch subscription ∧ Step.runStages hooks ctx host (Step.eventEntry hooks ctx header payload host) s = .ok t := by
  obtain ⟨subscription, caught⟩ := Option.isSome_iff_exists.mp caught
  obtain ⟨⟨header, payload⟩, carries, catches⟩ := Option.bind_eq_some_iff.mp caught
  obtain ⟨element, known, evented⟩ := Option.bind_eq_some_iff.mp carries
  obtain rfl : element = .event header payload := by cases element <;> simp_all [Element.event?]
  have role : payload.role = .catch subscription := by
    unfold EventPayload.catch? at catches; split at catches <;> cases catches; assumption
  refine ⟨header, payload, subscription, Laws.IL.element?_event known, carries, role, ?_⟩
  unfold Step.dispatch at ran
  obtain ⟨_, _, entering, -⟩ := Laws.Step.runStages_ok ran
  have single : Step.bodyLoop? (.event header payload) host = none := by
    unfold Step.bodyLoop?; split <;> simp [Laws.IL.envelope?_event]
  have same : writes.isEmpty = true := by
    unfold Step.entryOf at entering
    simp only [known, single] at entering
    split at entering
    · assumption
    · cases entering
  rw [← ran]
  exact Laws.Step.runStages_congr (by unfold Step.entryOf; simp only [known, single, same, ite_true])

/-- **A catch Event's begin in the lane**: its own item waits for its behaviour, which evaluates it. -/
theorem beginCatch_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    {header : Header} {payload : EventPayload} {subscription : Subscription} {host : Occurrence} (based : base ctx.program s)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (member : host ∈ s.occurrences) (begun : host.begun = true)
    (standing : Laws.Step.ScopeStands s host.scope) (unheld : s.slots.heldMap[host.id]? = none) (unstarted : (ctx.program.element? host.element).bind (·.start?) = none) (role : host.role = .element)
    (unowned : Laws.Flow.OwnsNone s host.id) (named : header.id = host.element) (isCatch : payload.role = .catch subscription)
    (reservable : Laws.IL.Reservable ctx.program host.element)
    (carries : (ctx.program.element? host.element).bind (·.event?) = some (header, payload))
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (ran : Step.runStages hooks ctx host (Step.eventEntry hooks ctx header payload host) s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have declared : Kernel.subscription? ctx host.element = some subscription := admits.apart.names.caught carries (Laws.IL.catch?_catch isCatch)
  have caught : (((ctx.program.element? host.element).bind (·.event?)).bind (·.2.catch?)).isSome = true := by
    rw [carries, Option.bind_some, Laws.IL.catch?_catch isCatch]; rfl
  obtain ⟨entered, _, entering, stages⟩ := Laws.Step.runStages_ok ran
  obtain ⟨⟨between, order⟩, rfl⟩ := Laws.Step.eventEntry_catch isCatch entering
  obtain ⟨entry, inside, entryNamed⟩ := standing
  have present : host.scope ∈ scopeIds s := List.mem_map.mpr ⟨entry, inside, entryNamed⟩
  have own : ∀ item : OpenItem, item.id.occurrence = host.id → opensItem host none item = true := fun item same => by
    unfold opensItem; simp [same]
  have kept' : Upkept ctx (opensItem host none · = true) (Excused ctx) s := kept.awaitsMore fun _ => False.elim
  have hangs : ∀ {u : State} {kind : OpenKind}, WellFormed ctx.program u → (∀ item ∈ itemList u.openItems, item.attachedTo ≠ some host.id) →
      ∀ item ∈ itemList (u.openItem kind host).openItems, item.attachedTo ≠ some host.id := fun formed free item inside => by
    rw [openItem_eq, putItem_eq] at inside
    rcases (mem_itemList_insert formed.distinct.items).mp inside with rfl | ⟨old, -⟩
    · exact nofun
    · exact free item old
  have free := fun item inside => (bare item inside).1
  obtain ⟨enteredBase, stands, still, keptE, freeE, unheldE⟩ : base ctx.program entered ∧ host ∈ entered.occurrences ∧ host.scope ∈ scopeIds entered ∧
      Upkept ctx (opensItem host none · = true) (Excused ctx) entered ∧ (∀ item ∈ itemList entered.openItems, item.attachedTo ≠ some host.id) ∧ entered.slots.heldMap[host.id]? = none := by
    rcases order with ⟨entering, opening⟩ | ⟨opening, entering⟩
    · obtain ⟨framed, framedStands, framedKept⟩ := contract.enterEvent _ _ _ _ _ _ based member begun named
        (Laws.Step.unscoped_of Laws.Step.event?_scope? (Option.isSome_of_isSome_bind caught)) unowned entering
      obtain ⟨opened, openedStands, scopes⟩ := contract.openCatch _ _ _ _ _ framed framedStands begun unstarted role reservable caught opening
      rw [begins.enterEvent] at entering
      rw [begins.openCatch] at opening
      obtain ⟨keptF, items, slots⟩ := enterEvent_upkept kept' (implies _ _ based) (implies _ _ framed) entering
      obtain ⟨kind, ⟨_, waited⟩, rfl⟩ := openCatch_opens opening
      exact ⟨opened, openedStands, by rw [scopeIds, scopes]; exact framedKept.stand _ present, keptF.waitsOwn (implies _ _ framed) kind host own (.waited waited declared) (implies _ _ opened),
        hangs (implies _ _ framed) (items ▸ free), by rw [openItem_eq, putItem_eq]; dsimp only; rw [slots]; exact unheld⟩
    · obtain ⟨opened, openedStands, scopes⟩ := contract.openCatch _ _ _ _ _ based member begun unstarted role reservable caught opening
      obtain ⟨framed, framedStands, framedKept⟩ := contract.enterEvent _ _ _ _ _ _ opened openedStands begun named
        (Laws.Step.unscoped_of Laws.Step.event?_scope? (Option.isSome_of_isSome_bind caught)) (Laws.Flow.OwnsNone.of_scopes unowned fun _ inside => scopes ▸ inside) entering
      rw [begins.enterEvent] at entering
      rw [begins.openCatch] at opening
      obtain ⟨kind, ⟨_, waited⟩, rfl⟩ := openCatch_opens opening
      obtain ⟨keptF, items, slots⟩ := enterEvent_upkept (kept'.waitsOwn (implies _ _ based) kind host own (.waited waited declared) (implies _ _ opened)) (implies _ _ opened) (implies _ _ framed) entering
      exact ⟨framed, framedStands, framedKept.stand _ (by rw [scopeIds, scopes]; exact present), keptF, items ▸ hangs (implies _ _ based) free,
        by rw [slots, openItem_eq, putItem_eq]; exact unheld⟩
  rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
  · cases absent
  cases proceeding
  refine afterEntry_upkept implies phases contract pipeline begins.openBegun admits.edge admits.apart (caught := true) enteredBase keptE stands begun (List.mem_map.mp still) unheldE
    .nothing (fun item inside _ _ on => absurd on (freeE item inside)) (fun _ _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ => rfl) (.inl ⟨rfl, rfl, rfl⟩) (fun _ none_ => by cases none_)
    (fun _ _ timing => by cases timing; exact .inl rfl) (fun armedBase _ keptA behaved => ?_) staged
  dsimp only at behaved
  rw [begins.behaveCatch] at behaved
  exact catch_settles admits.edge (keptA.awaitsMore fun _ => And.left) (implies _ _ armedBase) behaved fun item kind excused =>
    excused.moved (behaveCatch_rekinds (implies _ _ armedBase).distinct.items behaved) kind

/-- **Nothing of its own is open on a begun Sub-Process's occurrence**: an own item waits for work or a trigger of an Activity or an Event, or on a reservation. -/
theorem scope_itemless (admits : Admits ctx) (formed : WellFormed ctx.program s) {host : Occurrence} (member : host ∈ s.occurrences) (begun : host.begun = true)
    (role : host.role = .element) {found : Header × ScopePayload} (scope : (ctx.program.element? host.element).bind (·.scope?) = some found)
    {item : OpenItem} (inside : item ∈ itemList s.openItems) : item.id.occurrence ≠ host.id := by
  intro same
  obtain ⟨other, present, otherId, element, -⟩ := formed.owned.itemOccurrences item inside
  obtain rfl := same_occurrence formed present member (otherId.trans same)
  obtain ⟨sited, jobs, -, fits⟩ := formed.sited item inside
  obtain ⟨node, located, typed⟩ := Option.bind_eq_some_iff.mp scope
  rw [element] at located
  have unjobbed : item.kind.view.job = none := by
    cases job : item.kind.view.job with
    | none => rfl
    | some job => have := (jobs _ job other member otherId).1; rw [begun] at this; cases this
  have sameRole := formed.itemRoles item inside other member otherId
  have activity : ((ctx.program.element? item.element).bind (·.activity?)).isSome = false := by
    rw [located]; cases node <;> simp_all [Element.activity?, Element.scope?]
  have event : ((ctx.program.element? item.element).bind (·.event?)).isSome = false := by
    rw [located]; cases node <;> simp_all [Element.event?, Element.scope?]
  have caught : (((ctx.program.element? item.element).bind (·.event?)).bind (·.2.catch?)).isSome = false := by
    cases known : (ctx.program.element? item.element).bind (·.event?) with
    | none => rfl
    | some _ => rw [known] at event; cases event
  unfold SiteFits at fits
  cases site : item.site <;> rw [site] at fits sameRole <;> dsimp only at fits
  case job => obtain ⟨job, kind, -⟩ := fits; rw [kind, job_view] at unjobbed; cases unjobbed
  case staged => obtain ⟨job, kind, -⟩ := fits; rw [kind, job_view] at unjobbed; cases unjobbed
  case delivery => obtain ⟨job, kind, -⟩ := fits; rw [kind, job_view] at unjobbed; cases unjobbed
  case timeout => rw [role] at sameRole; simp [ItemSite.role, ItemSite.siteView] at sameRole
  case boundary =>
    have bound := fits.2.1
    simp only [Declares] at bound
    rw [admits.unbound _ (by rw [located]; rfl)] at bound; cases bound
  case arm => have := fits.2.1; simp only [Declares] at this; rw [caught] at this; cases this
  case start =>
    obtain ⟨start, starts, startId, parent⟩ := fits.2
    have := admits.named start starts
    rw [startId, located] at this
    cases this
    cases node <;> simp_all [Element.start?, Element.scope?]
  case wait =>
    have unsubscribed : ¬ Subscribed item.kind := fun subscribed => by
      rcases fits.2 subscribed with is | is
      · rw [activity] at is; cases is
      · simp only [Declares] at is; rw [caught] at is; cases is
    obtain ⟨user, -, -, -, works, -⟩ := sited
    rw [activity] at user works
    rw [event] at works
    unfold Subscribed at unsubscribed
    cases kind : item.kind <;> rw [kind] at unjobbed user works unsubscribed <;>
      first | (rw [job_view] at unjobbed; cases unjobbed) | (simp_all [OpenKind.view] <;> split at unsubscribed <;> simp_all)

/-- A User Task's item withdraws nothing, so its occurrence may end. -/
theorem endable_task (admits : Admits ctx) (formed : WellFormed ctx.program s) {item : OpenItem} (inside : item ∈ itemList s.openItems)
    (task : item.kind.view.userTask.isSome = true) : Endable ctx s item.id.occurrence := by
  refine Endable.reopened formed inside ?_ (endable_fired formed inside)
  obtain ⟨sited, -, -, fits⟩ := formed.sited item inside
  obtain ⟨_, typed⟩ := Option.isSome_iff_exists.mp (sited.1 task)
  obtain ⟨node, located, typed⟩ := Option.bind_eq_some_iff.mp typed
  unfold SiteFits at fits
  cases site : item.site <;> rw [site] at fits <;> dsimp only at fits
  case boundary =>
    have bound := fits.2.1
    simp only [Declares] at bound
    rw [admits.unbound _ (by rw [located]; rfl)] at bound; cases bound
  case arm =>
    have caught := fits.2.1
    simp only [Declares] at caught
    rw [located] at caught
    cases node <;> simp_all [Element.event?, Element.activity?]
  case start =>
    obtain ⟨start, starts, startId, parent⟩ := fits.2
    have := admits.named start starts
    rw [startId, located] at this
    cases this
    cases node <;> simp_all [Element.start?, Element.activity?]
  all_goals exact withdrawal_calm (by rw [site]; trivial)

/-- **A Scope's begin in the lane**: held, or run to its behaviour. -/
theorem beginScope_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    (ops : Laws.Scopes.ScopesOps ctx.program (WellFormed ctx.program)) (flow : Laws.Flow.FlowOps ctx.program (WellFormed ctx.program))
    {header : Header} {payload : ScopePayload} {host : Occurrence} {entry : ScopeEntry} {writes : List (String × Value)} (based : base ctx.program s)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (member : host ∈ s.occurrences) (begun : host.begun = true)
    (role : host.role = .element) (named : header.id = host.element) (unowned : Laws.Flow.OwnsNone s host.id)
    (inScope : (ctx.program.element? host.element).bind (·.scope?) = some (header, payload))
    (enveloped : (ctx.program.element? host.element).bind (·.envelope?) = some payload.envelope)
    (clean : Unhung s host.id) (unheld : s.slots.heldMap[host.id]? = none) (early : Early ctx host.element entry.offers writes s t)
    (itemless : ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ host.id)
    (inner : ∀ id ∈ entry.inner.toList, Laws.State.Beginnable s host.scope id ∧ Laws.State.Unclaimed s id ∧
      ∀ found ∈ s.occurrences, found.id = id → found.scope = host.scope)
    (calm : ∀ id, entry.inner = some id → ¬ Terminates ctx id.element)
    (sole : s.calledRoot host.scope = false → ∀ o, (s.scopeOf? host.scope).bind (·.occurrence) = some o →
      ∀ entry ∈ s.ownedBy o, entry.id = host.scope)
    (unhung : ∀ item ∈ itemList s.openItems, (itemCondition? ctx item).isSome = true → item.kind.view.conditional ≠ none → item.attachedTo = some host.id →
      Step.opensBoundaries payload.envelope = true)
    (ran : Step.runStages hooks ctx host (Step.scopeEntry hooks ctx header payload host entry writes) s = .ok t) :
    Upkept ctx (fun _ => False) (Excused ctx) t := by
  have own : ∀ item ∈ itemList s.openItems, item.id.occurrence ∉ host.id :: entry.inner.toList := fun item inside named => by
    rcases List.mem_cons.mp named with same | among
    · exact itemless item inside same
    · obtain ⟨occurrence, present, id, -⟩ := (implies _ _ based).owned.itemOccurrences item inside
      exact ((inner _ among).1.1.2 occurrence present id).2.1 item inside |>.1 rfl
  obtain ⟨written, _, entering, stages⟩ := Laws.Step.runStages_ok ran
  obtain ⟨entered, scope?, entry_, rest⟩ := Laws.Step.scopeEntry_ok entering
  obtain ⟨enteredBase, proceeds⟩ := contract.enterSubProcess _ _ _ _ _ _ _ _ based member begun named unowned inner entry_
  rw [begins.enterSubProcess] at entry_
  have enters := fun {awaits : OpenItem → Prop} (hangs : scope?.isSome = true → ∀ item ∈ itemList s.openItems, homeOwner item = host.id → awaits item) =>
    enterSubProcess_carried (awaits := awaits) ops ⟨implies _ _ based, kept.awaitsMore fun _ => False.elim⟩ member begun named unowned inner hangs clean own admits.unbound sole entry_
  rcases rest with ⟨rfl, rfl, rfl⟩ | ⟨scope, rfl, write, rfl⟩
  · rcases stages with ⟨_, rfl⟩ | ⟨_, proceeding, _⟩
    · have held : Upkept ctx (fun _ => False) (Excused ctx) entered := (enters fun some_ => by cases some_).1.2
      have settled : writes = [] := early.2.2.resolve_right fun ⟨open_, _⟩ => by
        obtain ⟨context, missing⟩ := enterSubProcess_waits entry_
        exact open_ _ _ inScope context missing
      exact held.same (by rw [holdWrites_eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl entered).items⟩,
        .same rfl rfl rfl rfl fun id entry there => by
          dsimp only at there; rw [Std.ExtTreeMap.getElem?_modify] at there
          split at there
          · rename_i same
            obtain ⟨old, before, rfl⟩ := Option.map_eq_some_iff.mp there
            exact ⟨old, Std.LawfulEqCmp.eq_of_compare same ▸ before, fun _ => settled⟩
          · exact ⟨entry, there, fun none_ => none_⟩⟩) (by rw [holdWrites_eq])
    · cases proceeding
  rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
  · cases absent
  cases proceeding
  obtain ⟨⟨-, keptE⟩, opens⟩ := enters (awaits := fun item => homeOwner item = host.id ∧ item ∈ itemList s.openItems) fun _ item inside home => ⟨home, inside⟩
  obtain ⟨stands, standing, isEntered, ready⟩ := proceeds scope rfl
  have keptE' : Upkept ctx (opensItem host none · = true) (Excused ctx) entered := keptE.awaitsMore fun _ home => opensItem_home home.1
  obtain ⟨logged, signals⟩ := enterSubProcess_logs (implies _ _ based) entry_
  obtain ⟨writtenBase, writtenFrame, keptW, items, soon⟩ : base ctx.program written ∧ Laws.Step.BeginFrame entered written ∧
      Upkept ctx (opensItem host none · = true) (Excused ctx) written ∧ written.openItems = entered.openItems ∧
      (written.draft.offered = written.writes.length ∨ ((∀ signal ∈ allSignals t, signal ∈ allSignals written ∨ Shot signal) → Waits.carries)) := by
    rcases Laws.Step.writeStart_ok write with ⟨_, rfl⟩ | ⟨wrote_, local_, owned, wrote⟩
    · exact ⟨enteredBase, .refl _, keptE', rfl, .inl (by rw [logged.1, logged.2]; exact early.1)⟩
    · have wroteBase := (contract.writeOutputs _ _ _ _ _ _ enteredBase (Proofs.State.stateFacts.localScope _ _ _ owned) wrote).1
      have frame := contract.writeFrame _ _ _ _ _ _ wrote
      rw [pipeline.write] at wrote
      exact ⟨wroteBase, frame, writeOutputs_upkept admits.plain ⟨rfl, rfl⟩ (fun same => by cases same) (implies _ _ enteredBase) keptE' wrote,
        (Laws.Data.writeOutputs_inPlace wrote).2.2.2.2.2, .inr fun only => (early.2.2.resolve_left wrote_).2 fun signal inside => (only signal inside).imp_left fun old => by
          have in_ := Laws.Data.writeOutputs_inPlace wrote
          rw [← signals]; unfold allSignals at old ⊢; rw [← in_.1, ← in_.2.1]; exact old⟩
  have old := fun item inside => (opens scope rfl).1 item (items ▸ inside)
  refine (afterEntry_upkept implies phases contract pipeline begins.openBegun admits.edge admits.apart (caught := false) writtenBase keptW
    (writtenFrame.occurrences _ stands) begun (writtenFrame.scopeStands standing)
    (by rw [writtenFrame.slots]; exact (opens scope rfl).2 _ unheld)
    ⟨fun opens => .inr (by rw [enveloped]; exact Laws.Step.opensBoundaries_single opens), fun _ same => by cases same; exact ⟨role, writtenFrame.entered isEntered⟩⟩
    (fun item inside => unhung item (old item inside).1) (fun item inside same => absurd (same ▸ List.mem_cons_self ..) (own item (old item inside).1)) nofun
    (soon.elim (fun paid => .inr (.inl ⟨early.2.1, paid⟩)) fun soon => .inr (.inr ⟨fun _ _ timing => by cases timing; rfl, soon⟩))
    (fun _ some_ item inside => by cases some_; exact (old item inside).2) (fun _ _ timing => by cases timing; exact .inl rfl)
    (fun {armed after} armedBase frame keptA behaved => ?_) staged)
  dsimp only at behaved
  rw [Laws.Step.scopeBehave_eq] at behaved
  obtain ⟨installed, install, behaved⟩ := Laws.ok_bind behaved
  have keptA' : Upkept ctx (fun _ => False) (Excused ctx) armed := keptA.awaitsMore fun _ awaited => nomatch awaited.2
  have armedEntered := frame.entered (writtenFrame.entered isEntered)
  obtain ⟨installedBase, installFrame, keptI⟩ : base ctx.program installed ∧ Laws.Step.BeginFrame armed installed ∧
      Upkept ctx (fun _ => False) (Excused ctx) installed := by
    rcases Laws.Step.installLocals_ok install with rfl | wrote
    · exact ⟨armedBase, .refl _, keptA'⟩
    · have wroteBase := (contract.writeOutputs _ _ _ _ _ _ armedBase armedEntered.stands wrote).1
      have frame := contract.writeFrame _ _ _ _ _ _ wrote
      rw [pipeline.write] at wrote
      exact ⟨wroteBase, frame, writeOutputs_upkept admits.plain ⟨rfl, rfl⟩ (fun _ => armedEntered.stands) (implies _ _ armedBase) keptA' wrote⟩
  split at behaved
  · rw [begins.standBefore] at behaved
    exact (standBefore_carried flow ⟨implies _ _ installedBase, keptI⟩ (installFrame.entered armedEntered).stands
      (fun _ same => by cases same) (standingScopeStart_calm admits.named (by assumption)) behaved).2
  · have afterBase := contract.behaveSubProcess _ _ _ _ _ _ _ _ installedBase named
      (installFrame.occurrences _ (frame.occurrences _ (writtenFrame.occurrences _ stands))) role (installFrame.entered armedEntered)
      (installFrame.ready (frame.ready (writtenFrame.ready ready))) behaved
    rw [begins.behaveSubProcess] at behaved
    exact (behaveSubProcess_carried admits.named calm ⟨implies _ _ installedBase, keptI⟩ (implies _ _ afterBase) behaved).2

/-- **A loop body's begin in the lane.** -/
theorem beginBody_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    (multi : Laws.MultiInstance.MultiInstanceOps ctx.program (Carried (fun _ => False) ctx) Laws.State.Settled)
    {header : Header} {envelope : Envelope} {loop : MultiInstance} {host : Occurrence} (based : base ctx.program s)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (member : host ∈ s.occurrences) (begun : host.begun = true) (unheld : s.slots.heldMap[host.id]? = none) (drained : s.draft.offered = s.writes.length)
    (body : host.role = .multiInstanceBody) (named : header.id = host.element)
    (looped : ((ctx.program.element? header.id).bind (·.envelope?)).bind (·.multiInstance) = some loop)
    (newest : s.draft.started.getLast?.map (·.occurrence) = some (Laws.State.key s host)) (unentered : Laws.Flow.Unentered s host.id)
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (ran : Step.runStages hooks ctx host (Step.bodyEntry hooks ctx header envelope loop host) s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨entered, _, entering, stages⟩ := Laws.Step.runStages_ok ran
  obtain ⟨scope, entry, rfl⟩ := Laws.Step.bodyEntry_ok entering
  obtain ⟨enteredBase, proceeds⟩ := contract.enterBody _ _ _ _ _ _ _ _ based member begun body named looped newest unentered entry
  rw [begins.enterBody] at entry
  rcases Laws.MultiInstance.enterBody_spec entry with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases stages with ⟨_, rfl⟩ | ⟨_, proceeding, _⟩
    · exact kept.holds (unhung_bare bare)
    · cases proceeding
  rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
  · cases absent
  cases proceeding
  obtain ⟨stands, standing⟩ := proceeds _ rfl
  have keptE : Upkept ctx (opensItem host none · = true) (Excused ctx) (s.enterScope header.id host.scope [] (some host.id)).1 :=
    (kept.awaitsMore fun _ => False.elim).entersHost (implies _ _ based) header.id [] (fun item _ home => opensItem_home home) (implies _ _ enteredBase)
  refine beginPlain_upkept implies phases contract pipeline begins admits enteredBase keptE stands begun standing (by rw [enterScope_eq]; exact unheld)
    ⟨fun _ => .inl body, fun _ none_ => by cases none_⟩ (.inr (by rw [enterScope_eq]; exact drained)) (fun item inside => bare item (by rw [enterScope_eq] at inside; exact inside)) (fun armedBase frame keptA behaved => ?_) staged
  rw [begins.behaveBody] at behaved
  exact (Proofs.MultiInstance.behaveBody_keeps multi looped entry ⟨implies _ _ armedBase, keptA⟩ (frame.occurrences _ stands) begun frame.scopes
    (congrArg (·.multiInstances) frame.slots) unentered.2 behaved).2

/-- A broadcast handed to the population touches no condition. -/
theorem Upkept.intents {awaits : OpenItem → Prop} (kept : Upkept ctx awaits (Excused ctx) s) (intents : List BroadcastIntent) :
    Upkept ctx awaits (Excused ctx) { s with batchIntents := intents } :=
  kept.same ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl s).items⟩, .same rfl rfl rfl rfl⟩ rfl

/-- **A throw's behaviour in the lane.** `quiet`: a Terminate End is reached by a token, and every signal batch comes before every token. -/
theorem arriveThrow_upkept (ops : Laws.Propagation.PropagationOps ctx.program (WellFormed ctx.program)) {header : Header} {payload : EventPayload}
    {thrown : Throw} {host : Occurrence} (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (formed : WellFormed ctx.program s)
    (member : host ∈ s.occurrences) (begun : host.begun = true) (unstarted : (ctx.program.element? host.element).bind (·.start?) = none) (role : host.role = .element)
    (event : ((ctx.program.element? host.element).bind (·.event?)).isSome = true) (quiet : thrown = .terminate → allSignals s = [])
    (own : ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ host.id)
    (ran : Feature.Propagation.arriveThrow ctx header payload thrown host s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have may : Endable ctx s host.id := endable_begun formed member begun
  unfold Feature.Propagation.arriveThrow at ran
  cases thrown with
  | none => cases ran; exact kept.signal (.complete may)
  | terminate =>
    cases ran
    have cleared := (Carried.clearsQuiet (awaits := fun _ => False) ⟨formed, kept⟩ (formed.owned.occurrenceScopes host member) (quiet rfl)
      (fun item inside => by simpa using own item inside) (ops.terminate ctx.positionLe s host formed member begun).1).2
    have still := (clear_shrinks (le := ctx.positionLe) formed (formed.owned.occurrenceScopes host member) [host.id]).ends may
    split
    · exact (cleared.signal (.complete still)).signal (.plain trivial)
    · exact cleared.signal (.complete still)
  | error record =>
    dsimp only at ran
    split at ran
    · cases ran
    · cases ran; exact (kept.signal (.complete may)).signal .raises
  | escalation record =>
    dsimp only at ran
    split at ran
    · cases ran
    · cases ran; exact kept.signal .raises
  | message record =>
    dsimp only at ran
    unfold Feature.Propagation.throwMessage at ran
    simp only [bind, Except.bind] at ran
    repeat' split at ran
    all_goals try cases ran
    · exact kept.signal (.complete may)
    · exact (Carried.waits (awaits := fun _ => False) ⟨formed, kept⟩ host (by simp [OpenKind.created, OpenKind.view])
        (.mute (effect_unsignalled _)) (ops.openEffect _ _ _ formed member begun unstarted role event)).2
  | signal record =>
    dsimp only at ran
    unfold Feature.Propagation.throwSignal at ran
    simp only [bind, Except.bind] at ran
    repeat' split at ran
    all_goals try cases ran
    have fired : ∀ (items : List OpenItem) (fire : OpenItem → Signal) (_ : ∀ item (u : State), Fits ctx u (fire item)) (u : State),
        Upkept ctx (fun _ => False) (Excused ctx) u →
        Upkept ctx (fun _ => False) (Excused ctx) (items.foldl (fun state item => state.signal (fire item)) u) := by
      intro items fire fits
      induction items with
      | nil => exact fun _ kept => kept
      | cons first rest ih => exact fun u kept => ih _ (kept.signal (fits _ _))
    have inert : ∀ (items : List OpenItem) (fire : OpenItem → Signal) (u : State), (items.foldl (fun state item => state.signal (fire item)) u).issued = u.issued ∧
        (items.foldl (fun state item => state.signal (fire item)) u).openItems = u.openItems := by
      intro items fire
      induction items with
      | nil => exact fun _ => ⟨rfl, rfl⟩
      | cons first rest ih => exact fun u => ⟨(ih _).1.trans (by dsimp only; rw [signal_eq]), (ih _).2.trans (by dsimp only; rw [signal_eq])⟩
    refine ((fired _ _ ?_ _ kept).intents _).signal (.complete (may.same (inert _ _ _).1 (inert _ _ _).2))
    exact fun _ _ => .fires
  | compensation record =>
    dsimp only at ran
    unfold Feature.Propagation.throwCompensation at ran
    split at ran
    · cases ran
    · cases ran; exact kept.signal (.plain trivial)
  | cancel => cases ran; exact (kept.signal (.complete may)).signal .raises
  | unlisted _ => cases ran

theorem enterInputs_signals (framed : Bool) (header : Header) (inputs : List (String × Value)) (host : Occurrence) :
    allSignals (Feature.Work.enterInputs framed header inputs host s) = allSignals s := by
  rw [Laws.Work.enterInputs_eq]
  split
  · rfl
  · rw [enterScope_eq]; unfold State.recordOwned; rw [recordWrites_eq]; rfl

/-- **A throw Event's begin in the lane.** Nothing is opened, so its behaviour starts from its entry. -/
theorem beginThrow_upkept {base : Program → State → Prop} (implies : ∀ program state, base program state → WellFormed program state)
    {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work)
    (ops : Laws.Propagation.PropagationOps ctx.program (WellFormed ctx.program))
    {header : Header} {payload : EventPayload} {thrown : Throw} {host : Occurrence} (based : base ctx.program s)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (member : host ∈ s.occurrences) (begun : host.begun = true)
    (unstarted : (ctx.program.element? host.element).bind (·.start?) = none) (role : host.role = .element)
    (unowned : Laws.Flow.OwnsNone s host.id) (named : header.id = host.element) (isThrow : payload.role = .throw thrown)
    (event : (ctx.program.element? host.element).bind (·.event?) = some (header, payload)) (quiet : thrown = .terminate → allSignals s = [])
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (ran : Step.runStages hooks ctx host (Step.eventEntry hooks ctx header payload host) s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨entered, _, entering, stages⟩ := Laws.Step.runStages_ok ran
  obtain ⟨enters, rfl⟩ := Laws.Step.eventEntry_throw isThrow entering
  obtain ⟨enteredBase, stands, -⟩ := contract.enterEvent _ _ _ _ _ _ based member begun named
    (Laws.Step.unscoped_of Laws.Step.event?_scope? (by rw [event]; rfl)) unowned enters
  rw [begins.enterEvent] at enters
  unfold Feature.Work.enterEvent at enters
  obtain ⟨inputs, -, enters⟩ := Laws.ok_bind enters
  cases enters
  have items := enterInputs_items (s := s) (ctx.program.framesElement (.event header payload)) header inputs host
  have keptE : Upkept ctx (fun item => homeOwner item = host.id ∧ item ∈ itemList s.openItems) (Excused ctx)
      (Feature.Work.enterInputs (ctx.program.framesElement (.event header payload)) header inputs host s) :=
    enterInputs_awaits (kept.awaitsMore fun _ => False.elim) (implies _ _ based) (fun item inside home => ⟨home, inside⟩) (implies _ _ enteredBase)
  have bareHome : ∀ item ∈ itemList s.openItems, homeOwner item ≠ host.id := fun item inside home => by
    unfold homeOwner at home
    cases hangs : item.attachedTo with
    | none => rw [hangs] at home; exact (bare item inside).2 home
    | some other => rw [hangs] at home; exact (bare item inside).1 (hangs.trans (congrArg some home))
  rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
  · cases absent
  cases proceeding
  unfold Step.afterEntry Step.openStage at staged
  have arrived : hooks.arriveThrow ctx header payload thrown host
      (Feature.Work.enterInputs (ctx.program.framesElement (.event header payload)) header inputs host s) = .ok t := by simpa [pipeline.silent, bind, Except.bind] using staged
  rw [begins.arriveThrow] at arrived
  exact arriveThrow_upkept ops (keptE.awaitsMore fun item awaited => bareHome item awaited.2 awaited.1) (implies _ _ enteredBase) stands begun unstarted role (by rw [event]; rfl)
    (fun is => by rw [enterInputs_signals]; exact quiet is) (fun item inside => (bare item (items ▸ inside)).2) arrived

/-- The elements a begin of `request` may begin: the one it names, or its reservation's. -/
def BeginsElement (s : State) (request : BeginRequest) (element : ElementId) : Prop :=
  element = request.element ∨ ∃ reserved ∈ s.occurrences, request.reserved = some reserved.id ∧ element = reserved.element

/-- The owner of the uncalled scope occurrence `scope` owns no other. Not every owner is one: a Call with inputs owns its frame and its called root. -/
def SoleAt (s : State) (scope : ScopeOccurrenceId) : Prop :=
  s.calledRoot scope = false → ∀ o, (s.scopeOf? scope).bind (·.occurrence) = some o → ∀ entry ∈ s.ownedBy o, entry.id = scope

/-- A Scope that begins or is released in `scope` lies in the only scope occurrence of its owner: that owner is a Scope too, never a Call. -/
def ScopeAlone (ctx : Ctx) (s : State) (element : ElementId) (scope : ScopeOccurrenceId) : Prop :=
  ((ctx.program.element? element).bind (·.scope?)).isSome = true → SoleAt s scope

theorem SoleAt.same {scope : ScopeOccurrenceId} (sole : SoleAt s scope) (scopes : t.scopeMap = s.scopeMap) (owners : t.owners = s.owners) : SoleAt t scope :=
  fun uncalled o owner below member => sole (by rw [← calledRoot_same scopes]; exact uncalled) o (by rw [← scopeOf?_congr scopes]; exact owner) below (by
    unfold State.ownedBy at member ⊢; rw [scopes, owners] at member; exact member)

theorem SoleOwners.same (sole : SoleOwners s) (scopes : t.scopeMap = s.scopeMap) (items : t.openItems = s.openItems) : SoleOwners t := by
  unfold SoleOwners at sole ⊢; rw [items, scopes_congr scopes]; exact sole

/-- **What a begun occurrence's dispatch ran, with what element it is of** (`Laws.Step.dispatch_unstarted`, whose first case does not say it): only a start Event runs a
start's entry. -/
theorem dispatch_ran {hooks : Hooks} {host : Occurrence} {entry : ScopeEntry} {writes : List (String × Value)}
    (ran : Step.dispatch hooks ctx host entry writes s = .ok t) :
    (∃ header payload, ((ctx.program.element? host.element).bind (·.start?)).isSome = true ∧
      Step.runStages hooks ctx host (Step.startEntry hooks ctx header payload host) s = .ok t) ∨
    ((ctx.program.element? host.element).bind (·.start?) = none ∧ (Laws.Step.BodyArrives hooks ctx host s t ∨ Laws.Step.Arrives hooks ctx host entry writes s t ∧
        (host.role = .multiInstanceBody → ((ctx.program.element? host.element).bind (·.envelope?)).bind (·.multiInstance) = none))) := by
  cases started : (ctx.program.element? host.element).bind (·.start?) with
  | some found =>
    obtain ⟨element, known, typed⟩ := Option.bind_eq_some_iff.mp started
    rcases Laws.Step.dispatch_unstarted ran with ⟨header, payload, ran⟩ | ⟨_, _, _, _, named, looped, -⟩ | ⟨unstarted, -⟩
    · exact .inl ⟨header, payload, rfl, ran⟩
    · rw [named, known] at looped
      cases element <;> simp_all [Element.start?, Element.envelope?]
    · rw [started] at unstarted; cases unstarted
  | none =>
    refine .inr ⟨rfl, ?_⟩
    have stages := ran
    unfold Step.dispatch at stages
    have staged : ∀ {enter : State → Except Failure (State × Option Step.Proceeds)}, Step.entryOf hooks ctx host entry writes s = enter s →
        Step.runStages hooks ctx host enter s = .ok t := fun same => Laws.Step.runStages_congr same ▸ stages
    obtain ⟨_, _, entering, -⟩ := Laws.Step.runStages_ok stages
    unfold Step.entryOf at entering staged
    dsimp only at entering staged
    have unwritten : ∀ {entered : Except Failure (State × Option Step.Proceeds)} {found}, (if writes.isEmpty then entered
        else .error (.semanticFailure .invariant "start-writes-without-scope")) = .ok found → writes.isEmpty = true := fun ran => by
      split at ran; assumption; cases ran
    cases known : ctx.program.element? host.element with
    | none => simp [known] at entering
    | some element =>
      simp only [known] at entering staged
      cases loop : Step.bodyLoop? element host with
      | some pair =>
        simp only [loop] at entering staged
        simp only [unwritten entering, ite_true] at staged
        unfold Step.bodyLoop? at loop; split at loop
        · obtain ⟨_, found, picked⟩ := Option.bind_eq_some_iff.mp loop
          obtain ⟨_, carried, rfl⟩ := Option.map_eq_some_iff.mp picked
          have named := Laws.IL.element?_header known
          exact .inl ⟨_, _, _, beq_iff_eq.mp ‹_›, named, by simp [named, known, found, carried], staged rfl⟩
        · cases loop
      | none =>
        simp only [loop] at entering staged
        have single : host.role = .multiInstanceBody → ((some element).bind (·.envelope?)).bind (·.multiInstance) = none := fun body => by
          simpa [Step.bodyLoop?, body] using loop
        refine .inr ⟨?_, single⟩
        cases element with
        | start header payload => rw [known] at started; simp [Element.start?] at started
        | activity header payload =>
          simp only [unwritten entering, ite_true] at staged
          exact .atActivity (Laws.IL.header_activity header payload ▸ Laws.IL.element?_header known) (by rw [known]; exact Laws.IL.activity?_activity header payload) (staged rfl)
        | scope header payload =>
          exact .atScope (Laws.IL.header_scope header payload ▸ Laws.IL.element?_header known) (by rw [known]; exact Laws.IL.scope?_scope header payload) (staged rfl)
        | gateway header payload =>
          simp only [unwritten entering, ite_true] at staged
          exact .atGateway (by rw [known]; exact Laws.IL.gateway?_gateway header payload) (staged rfl)
        | event header payload =>
          simp only [unwritten entering, ite_true] at staged
          have named := Laws.IL.element?_event known
          cases role : payload.role with
          | «catch» subscription =>
            exact .atCatch named (.inr ⟨_, Laws.IL.element?_mem known, Laws.IL.element?_header known,
              Laws.IL.envelope?_event header payload, .inl (by simp [Laws.IL.event?_event, Laws.IL.catch?_catch role])⟩)
              (by simp [known, Laws.IL.event?_event, Laws.IL.catch?_catch role]) role (staged rfl)
          | «throw» thrown => exact .atThrow named (by rw [known, Option.bind_some, Laws.IL.event?_event]) role (staged rfl)
          | linkCatch name => exact .atLink ⟨_, known, Laws.IL.header_event _ _⟩ ⟨name, .inl role⟩ (staged rfl)
          | linkThrow name => exact .atLink ⟨_, known, Laws.IL.header_event _ _⟩ ⟨name, .inr role⟩ (staged rfl)

/-- The registered laws the walk of a begin reads, all over `WellFormed`. -/
structure Lawful (ctx : Ctx) (settled : State → OccurrenceId → Prop) : Prop where
  work : Laws.Work.WorkOps ctx.program (WellFormed ctx.program)
  scopes : Laws.Scopes.ScopesOps ctx.program (WellFormed ctx.program)
  flow : Laws.Flow.FlowOps ctx.program (WellFormed ctx.program)
  join : Laws.Flow.JoinOps ctx.program (WellFormed ctx.program) settled
  ends : ∀ {u : State} {id}, WellFormed ctx.program u → settled u id → Endable ctx u id
  starts : Laws.Starts.StartsOps (WellFormed ctx.program)
  propagation : Laws.Propagation.PropagationOps ctx.program (WellFormed ctx.program)
  multi : Laws.MultiInstance.MultiInstanceOps ctx.program (WellFormed ctx.program) Laws.State.Settled

/-- Multi-Instance's record in the walk, from the one of `WellFormed` and the admission. -/
theorem Lawful.instances {settled : State → OccurrenceId → Prop} (laws : Lawful ctx settled) (admits : Admits ctx) :
    Laws.MultiInstance.MultiInstanceOps ctx.program (Carried (fun _ => False) ctx) Laws.State.Settled :=
  multiInstance_carried laws.multi admits.unbound admits.uncounted admits.ordered

theorem startsInstance_called {scope : ScopeOccurrenceId} (called : s.calledRoot scope = true) : Step.startsInstance s scope = true := by
  rw [calledRoot_eq] at called
  unfold Step.startsInstance
  cases found : s.scopeOf? scope with
  | none => rw [found] at called; cases called
  | some entry => rw [found] at called; simp_all

/-- **A begun occurrence's dispatch in the lane.** -/
theorem dispatch_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    {settled : State → OccurrenceId → Prop} (laws : Lawful ctx settled) {host : Occurrence} {entry : ScopeEntry} {writes : List (String × Value)}
    (based : base ctx.program s)
    (kept : Waiting ctx (fun item => item.site = .start ∧ item.scope = host.scope ∧ (s.calledRoot host.scope = true ∧ host.scope ≠ State.root) ∧
      ((ctx.program.element? host.element).bind (·.start?)).isSome = true) s)
    (member : host ∈ s.occurrences) (begun : host.begun = true) (standing : Laws.Step.ScopeStands s host.scope) (unheld : s.slots.heldMap[host.id]? = none)
    (inner : ∀ id ∈ entry.inner.toList, Laws.State.Beginnable s host.scope id ∧ Laws.State.Unclaimed s id ∧
      ∀ found ∈ s.occurrences, found.id = id → found.scope = host.scope)
    (calm : ∀ id, entry.inner = some id → ¬ Terminates ctx id.element)
    (bodied : host.role = .multiInstanceBody → (((ctx.program.element? host.element).bind (·.envelope?)).bind (·.multiInstance)).isSome = true)
    (newest : s.draft.started.getLast?.map (·.occurrence) = some (Laws.State.key s host))
    (unrun : ∀ run ∈ s.slots.multiInstances, run.occurrence ≠ host.id) (unowned : ∀ scope ∈ s.scopes, scope.occurrence ≠ some host.id)
    (flowNode : host.role.isFlowNode = true) (sole : ScopeAlone ctx s host.element host.scope) (quiet : Terminates ctx host.element → allSignals s = [])
    (early : (ctx.program.element? host.element).bind (·.start?) = none → Early ctx host.element entry.offers writes s t)
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (ran : Step.dispatch hooks ctx host entry writes s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have element : (((ctx.program.element? host.element).bind (·.envelope?)).bind (·.multiInstance) = none ∨ host.role ≠ .multiInstanceBody) → host.role = .element := fun single => by
    cases body : host.role
    · rfl
    · rcases single with single | other
      · have := bodied body; rw [single] at this; cases this
      · exact absurd body other
    · simp [body] at flowNode
    · simp [body] at flowNode
  have plain : (ctx.program.element? host.element).bind (·.start?) = none → Upkept ctx (fun _ => False) (Excused ctx) s := fun unstarted =>
    kept.upkept fun item awaited => by rw [unstarted] at awaited; cases awaited.2.2.2
  rcases dispatch_ran ran with ⟨header, payload, isStart, ran⟩ | ⟨unstarted, arrives⟩
  · exact beginStart_upkept implies phases contract pipeline begins admits laws.starts based kept.1 kept.2.2 (fun item inside trigger condition =>
      (kept.2.1 item inside trigger condition).imp_right fun h => h.imp_left fun ⟨at_, lies, called, _⟩ => ⟨at_, lies, startsInstance_called called.1, by simp [called.2]⟩) member begun standing unheld bare ran
  have kept' := plain unstarted
  rcases arrives with ⟨header, envelope, loop, body, named, looped, ran⟩ | ⟨arrives, single⟩
  · exact beginBody_upkept implies phases contract pipeline begins admits (laws.instances admits) based kept' member begun unheld (early unstarted).1 body named looped newest ⟨unowned, unrun⟩ bare ran
  have role : host.role = .element := element (by
    by_cases body : host.role = .multiInstanceBody
    · exact .inl (single body)
    · exact .inr body)
  cases arrives with
  | atActivity named activity ran =>
    rcases beginActivity_upkept implies phases contract pipeline begins admits laws.work based kept' member begun unheld (early unstarted).1 unstarted role unowned named activity
      (fun item inside _ _ hangs => absurd hangs (bare item inside).1) ran with rfl | done
    · exact kept'.holds (unhung_bare bare)
    · exact done
  | atScope named inScope ran =>
    exact beginScope_upkept implies phases contract pipeline begins admits laws.scopes laws.flow based kept' member begun role named unowned inScope (Laws.IL.scope_envelope inScope) (unhung_bare bare) unheld (early unstarted)
      (fun item inside => (bare item inside).2) inner calm (sole (by rw [inScope]; rfl)) (fun item inside _ _ hangs => absurd hangs (bare item inside).1) ran
  | atGateway named ran => exact beginGateway_upkept implies phases contract pipeline begins admits laws.join laws.ends based kept' member begun standing unheld (early unstarted).1 named bare ran
  | atCatch _ reservable caught _ _ =>
    obtain ⟨_, _, _, named, carries, isCatch, stages⟩ := dispatch_catch ran caught
    exact beginCatch_upkept implies phases contract pipeline begins admits based kept' member begun standing unheld unstarted role unowned named isCatch reservable carries bare stages
  | atThrow named event isThrow ran =>
    exact beginThrow_upkept implies contract pipeline begins laws.propagation based kept' member begun unstarted role unowned named isThrow event
      (fun is => quiet ⟨_, _, event, by rw [isThrow, is]⟩) bare ran
  | atLink _ isLink ran => exact beginLink_upkept implies phases contract pipeline begins admits based kept' member begun standing unheld isLink bare ran

/-! ## A begin, and a release -/

theorem beginOccurrence_logs (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    (s.beginOccurrence request role sourceType).1.owners = s.owners ∧ (s.beginOccurrence request role sourceType).1.writes = s.writes ∧
      (s.beginOccurrence request role sourceType).1.draft.offered = s.draft.offered := by
  simp only [State.beginOccurrence, State.recordStart]
  (split <;> try split) <;> simp [State.activate, State.issueOccurrence, State.issue]

theorem beginOccurrence_transients (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    (s.beginOccurrence request role sourceType).1.transients = s.transients := by
  simp only [State.beginOccurrence, State.recordStart]
  (split <;> try split) <;> simp [State.activate, State.issueOccurrence, State.issue]

/-- Beginning an occurrence touches no condition. -/
theorem beginOccurrence_rekinds (formed : WellFormed program s) (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    Rekinds s (s.beginOccurrence request role sourceType).1 := by
  have begins := beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
  have logs := beginOccurrence_logs (s := s) request role sourceType
  refine ⟨⟨begins.scopeMap, logs.1, begins.variables, (beginOccurrence_keeps s request role sourceType).2.2, logs.2.1, logs.2.2,
    fun _ inside => by rw [begins.signals]; exact inside, by rw [begins.itemMap.1]; exact (Rekinds.refl s).items⟩,
    .issues begins.signals begins.tokens (fun issue found => ?_) begins.itemMap.1 (.of begins.slots) (beginOccurrence_transients request role sourceType)⟩
  simp only [State.beginOccurrence, State.recordStart]
  (split <;> try split) <;> simp only [State.activate, State.issueOccurrence, State.issue] <;>
    first | exact found | exact tabled_insert _ _ _ _ found | exact tabled_insert _ _ _ _ (tabled_insert _ _ _ _ found)

/-- **Nothing hangs on, or is, a begun occurrence's own**: it is fresh, or a reservation a begin may name. -/
theorem begun_bare (formed : WellFormed program s) (request : BeginRequest) (role : ActivationRole) (sourceType : String) (stands : request.scope ∈ scopeIds s)
    (admitted : ∀ id ∈ names request, Startable s request.scope id ∧ Unclaimed s id) :
    ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some (s.beginOccurrence request role sourceType).2.id ∧
      item.id.occurrence ≠ (s.beginOccurrence request role sourceType).2.id := by
  have begins := beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
  have fresh : (∀ o ∈ s.occurrences, o.id ≠ (s.beginOccurrence request role sourceType).2.id) ∨
      ∃ reserved ∈ s.occurrences, reserved.id = (s.beginOccurrence request role sourceType).2.id ∧ request.reserved = some reserved.id := by
    rcases begins.source with ⟨reserved, facts⟩ | ⟨_, rekeyed⟩ | issued
    · exact .inr ⟨reserved, facts.member, facts.id.symm, facts.named⟩
    · exact .inl fun o inside same => rekeyed.fresh formed.issuer stands (same ▸ formed.issued.occurrences o inside)
    · exact .inl fun o inside same => issued.fresh formed.issuer stands (same ▸ formed.issued.occurrences o inside)
  intro item inside
  rcases fresh with fresh | ⟨reserved, member, same, named⟩
  · refine ⟨fun hangs => ?_, fun own => ?_⟩
    · obtain ⟨o, present, id, -⟩ := formed.owned.attachments item inside _ hangs
      exact fresh o present id
    · obtain ⟨o, present, id, -⟩ := formed.owned.itemOccurrences item inside
      exact fresh o present (id.trans own)
  · have := ((admitted reserved.id (by simp [names, named])).1.2 reserved member rfl).2.1 item inside
    rw [← same]; exact ⟨this.2, this.1⟩

theorem Waiting.same {awaits : OpenItem → Prop} (waiting : Waiting ctx awaits s) (same : Rekinds s t) (items : t.openItems = s.openItems) : Waiting ctx awaits t :=
  ⟨by rw [same.writes, same.offered]; exact waiting.1, fun item inside trigger condition =>
    (waiting.2.1 item (items ▸ inside) trigger condition).imp (·.reads same.scopes same.variables same.owners same.clock)
      (·.imp_right fun excused => excused.moved same item.kind), waiting.2.2.rekinds same⟩

/-- **A begin keeps every condition accurate or excused.** `quiet` is the one fact of reached states it reads (K in the README). -/
theorem begin_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    {settled : State → OccurrenceId → Prop} (laws : Lawful ctx settled) {request : BeginRequest} (based : base ctx.program s)
    (kept : Waiting ctx (fun item => item.site = .start ∧ item.scope = request.scope ∧ (s.calledRoot request.scope = true ∧ request.scope ≠ State.root) ∧
      ((ctx.program.element? request.element).bind (·.start?)).isSome = true ∧ request.reserved = none) s)
    (held : Laws.State.HeldBegun s) (admitted : Laws.Step.Admitted s request) (origin : Laws.Step.BeginOrigin pick base ctx.program s request)
    (sole : ∀ element, BeginsElement s request element → ScopeAlone ctx s element request.scope)
    (calm : ∀ id, request.inner = some id → ¬ Terminates ctx id.element)
    (quiet : ∀ element, BeginsElement s request element → Terminates ctx element → allSignals s = [])
    (early : ∀ element, BeginsElement s request element → (ctx.program.element? element).bind (·.start?) = none → Early ctx element request.offers request.writes s t)
    (ran : Step.begin hooks ctx request s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have formed := implies _ _ based
  obtain ⟨sourceType, begun, host, -, made, dispatched⟩ := Laws.Step.begin_ok ran
  have standing := Laws.Step.begin_scope ran
  have stands : request.scope ∈ scopeIds s := by obtain ⟨entry, inside, named⟩ := standing; exact named ▸ List.mem_map_of_mem inside
  have flowNode : host.role.isFlowNode = true := by
    have named : (s.beginOccurrence request (Step.roleOf ctx.program request) sourceType).2 = host := by rw [made]
    cases found : request.reserved.bind s.occurrence? with
    | none => rw [← named, Laws.State.beginOccurrence_role_fresh _ _ found]; exact Laws.Step.roleOf_isFlowNode
    | some reserved =>
      obtain ⟨id, reservedId, lookup⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨member, sameId⟩ := Laws.State.occurrence?_some lookup
      rw [← named, Laws.State.beginOccurrence_role_reserved _ _ found]
      exact ((admitted.2.1 id (by simp [Laws.State.names, reservedId])).1.2 reserved member sameId).2.2.2
  have facts := Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) (Step.roleOf ctx.program request) sourceType
  have same := beginOccurrence_rekinds formed request (Step.roleOf ctx.program request) sourceType
  have bare := begun_bare formed request (Step.roleOf ctx.program request) sourceType stands admitted.2.1
  have begunHolds := phases.begin _ s request (Step.roleOf ctx.program request) sourceType based standing admitted
    Laws.Step.roleOf_event (fun body => (Laws.Step.roleOf_body.mp body).1) rfl origin
  have begunMember := Proofs.State.stateFacts.begun s request (Step.roleOf ctx.program request) sourceType
  have newest := phases.newest _ s request (Step.roleOf ctx.program request) sourceType based
  have unrun := phases.unrun _ s request (Step.roleOf ctx.program request) sourceType based standing admitted
  have unowned := phases.unowned _ s request (Step.roleOf ctx.program request) sourceType based standing admitted
  have unheld := Laws.State.begin_unheld formed held (Step.roleOf ctx.program request) sourceType stands
    fun id reserved occurrence there same => ((admitted.2.1 id (by simp [Laws.State.names, reserved])).1.2 occurrence there same).1
  simp only [made] at unheld facts same bare begunHolds begunMember newest unrun unowned
  have items := facts.itemMap.1
  have scope := facts.scope
  have named : BeginsElement s request host.element := by
    rcases facts.source with ⟨reserved, is⟩ | ⟨reserved, is⟩ | is
    · exact .inr ⟨reserved, is.member, is.named, is.element⟩
    · exact .inr ⟨reserved, is.member, is.named, is.element⟩
    · exact .inl is.element
  have fresh : request.reserved = none → host.element = request.element := fun none_ => by
    rcases named with same | ⟨_, _, some_, _⟩
    · exact same
    · rw [none_] at some_; cases some_
  obtain ⟨entry, inside, id⟩ := standing
  refine dispatch_upkept implies phases contract pipeline begins admits laws begunHolds.1 ?_ begunMember.1 begunMember.2.1
    ⟨entry, begunMember.2.2.2 ▸ inside, id.trans scope.symm⟩ unheld begunHolds.2 calm (phases.bodied _ _ _ begunHolds.1 begunMember.1) newest unrun unowned flowNode ?_
    (fun terminates => by rw [facts.signals]; exact quiet _ named terminates) (fun unstarted => by
      have mine := early _ named unstarted
      unfold Early at mine ⊢; rw [same.writes, same.offered, facts.signals]; exact mine) (by rw [items]; exact bare) dispatched
  · have moved := kept.same same items
    refine ⟨moved.1, fun item here trigger condition => (moved.2.1 item here trigger condition).imp_right (·.imp_left fun ⟨at_, lies, called, isStart, none_⟩ => ?_), moved.2.2⟩
    rw [scope, calledRoot_same facts.scopeMap, fresh none_]
    exact ⟨at_, lies, called, isStart⟩
  · exact fun inScope => scope ▸ (sole _ named inScope).same facts.scopeMap same.owners

/-- **J, off what the items hold**: a condition's item hangs on an Activity or a Scope as its boundary alone; an arm hangs on a Gateway, and a
timeout or a delivery job is no condition's. -/
theorem unhung_condition (formed : WellFormed ctx.program s) {host : Occurrence} (member : host ∈ s.occurrences) (clean : Unhung s host.id)
    {envelope : Envelope} (enveloped : (ctx.program.element? host.element).bind (·.envelope?) = some envelope) {item : OpenItem}
    (inside : item ∈ itemList s.openItems) (met : item.kind.view.conditional ≠ none) : item.attachedTo ≠ some host.id := by
  intro hangs
  have fits := (formed.sited item inside).2.2.2
  unfold SiteFits at fits
  unfold OpenItem.attachedTo at hangs
  cases site : item.site <;> rw [site] at hangs fits <;> dsimp only at fits <;> try cases hangs
  · exact clean item inside site
  · have gateway : ((ctx.program.element? host.id.element).bind (·.gateway?)).isSome = true := fits.2.2
    rw [formed.owned.occurrenceElements host member] at gateway
    generalize ctx.program.element? host.element = found at gateway enveloped
    cases found with
    | none => cases enveloped
    | some element => cases element <;> simp_all [Element.gateway?, Element.envelope?]
  · obtain ⟨⟨timer, kind⟩, -⟩ := fits; exact met (by rw [kind]; cases open_ : timer.incidentOpen <;> simp [OpenKind.view, open_])
  · obtain ⟨job, kind, -⟩ := fits; exact met (by rw [kind]; cases open_ : job.incidentOpen <;> simp [OpenKind.view, open_])

theorem takeHeld_rekinds (s : State) (id : OccurrenceId) : Rekinds s (s.takeHeld id) ∧ (s.takeHeld id).openItems = s.openItems := by
  rw [takeHeld_def, dropHeld_eq]
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl s).items⟩, .same rfl rfl rfl rfl fun _ entry there => ⟨entry, by
    dsimp only at there; rw [Std.ExtTreeMap.getElem?_filter'] at there; exact (Option.filter_eq_some_iff.mp there).1, fun none_ => none_⟩⟩, rfl⟩

/-- **A release keeps every condition accurate or excused.** It runs the entry of an occurrence that is not fresh: its boundaries may be open already. -/
theorem releaseHeld_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    {settled : State → OccurrenceId → Prop} (laws : Lawful ctx settled) {id : OccurrenceId} (based : base ctx.program s)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (drained : s.draft.offered = s.writes.length)
    (silent : ∀ held, s.slots.heldMap[id]? = some held → held.writes = [])
    (sole : ∀ host ∈ s.occurrences, ScopeAlone ctx s host.element host.scope)
    (ran : Step.releaseHeld hooks ctx id s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  rcases Laws.Step.releaseHeld_ok ran with rfl | ⟨held, host, next, there, found, begun, role, listed, arrived, rfl⟩
  · exact kept
  obtain ⟨same, items⟩ := takeHeld_rekinds s id
  have keptT := kept.same same items
  have drainedT : (s.takeHeld id).draft.offered = (s.takeHeld id).writes.length := by rw [same.writes, same.offered]; exact drained
  have taken := phases.takeHeld _ _ id based
  have steady := Laws.State.takeHeld_steady s id
  obtain ⟨member, named⟩ := occurrence?_some found
  have stands : host ∈ (s.takeHeld id).occurrences := by rw [steady.occurrences]; exact member
  have owns : ∀ scope ∈ (s.takeHeld id).scopes, scope.occurrence ≠ some host.id := by
    rw [steady.scopes, named]; exact phases.ownsListed _ _ id based listed
  have clean : Unhung (s.takeHeld id) host.id := fun item inside at_ => by
    have none_ := kept.sorts.unhung item (items ▸ inside) _ at_
    rw [named, there] at none_; cases none_
  have unhung : ∀ {envelope}, (ctx.program.element? host.element).bind (·.envelope?) = some envelope → ∀ item ∈ itemList (s.takeHeld id).openItems,
      (itemCondition? ctx item).isSome = true → item.kind.view.conditional ≠ none → item.attachedTo = some host.id → Step.opensBoundaries envelope = true := fun enveloped item inside _ met hangs =>
    absurd hangs (unhung_condition (implies _ _ taken) stands clean enveloped inside met)
  have unheld : (s.takeHeld id).slots.heldMap[host.id]? = none := by
    rw [takeHeld_def, dropHeld_eq, named]; dsimp only
    rw [Std.ExtTreeMap.getElem?_filter', there]; simp [Option.filter]
  suffices done : Upkept ctx (fun _ => False) (Excused ctx) next by
    exact done.same (by rw [Laws.Step.recordActivation_eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl next).items⟩, .same rfl rfl rfl rfl⟩) (by rw [Laws.Step.recordActivation_eq])
  rcases Laws.Step.rearrive_ok arrived with ⟨header, payload, activity, ran⟩ | ⟨header, payload, inScope, ran⟩
  · rcases beginActivity_upkept implies phases contract pipeline begins admits laws.work taken keptT stands begun unheld drainedT (Laws.Step.activity_named activity).2 role owns
      (Laws.Step.activity_named activity).1 activity (unhung (Laws.IL.activity_envelope activity)) ran with rfl | done
    · exact keptT.holds clean
    · exact done
  · exact beginScope_upkept implies phases contract pipeline begins admits laws.scopes laws.flow taken keptT stands begun role (Laws.Step.scope_named inScope) owns inScope
      (Laws.IL.scope_envelope inScope) clean unheld ⟨drainedT, rfl, .inl (silent _ there)⟩ (fun item inside => scope_itemless admits (implies _ _ taken) stands begun role inScope inside) (fun _ inner => by cases inner) (fun _ inner => by cases inner)
      ((sole host member (by rw [inScope]; rfl)).same same.scopes same.owners) (unhung (Laws.IL.scope_envelope inScope)) ran

/-! ## The raise: it queues, and touches nothing a condition reads

In stage one a raise writes nothing: no profile of it selects catch variables, Error-path outputs or a Call's raised outputs, and none compensates an
Error exit. What is left queues signals, drops held entries and marks the draft offered. -/

/-- `t` is `s` but for what no condition, offer or firing reads, its queue grown at most, by what fits. -/
structure Untouched (ctx : Ctx) (s t : State) : Prop where
  requeues : Requeues s t
  items : t.openItems = s.openItems
  sorts : Sorts ctx s → Sorts ctx t
  tabled : ∀ issue : Issue, (s.issued[issue]?).isSome = true → (t.issued[issue]?).isSome = true

theorem Untouched.of (same : Rekinds s t) (items : t.openItems = s.openItems) : Untouched ctx s t :=
  ⟨same.toRequeues, items, fun sorts => sorts.queues same.queues, same.queues.tabled⟩

theorem Untouched.refl (s : State) : Untouched ctx s s := .of (.refl s) rfl

theorem Requeues.trans {u : State} (one : Requeues s t) (two : Requeues t u) : Requeues s u where
  scopes := two.scopes.trans one.scopes
  owners := two.owners.trans one.owners
  variables := two.variables.trans one.variables
  clock := two.clock.trans one.clock
  writes := two.writes.trans one.writes
  offered := two.offered.trans one.offered
  queued signal inside := two.queued signal (one.queued signal inside)
  items id := by
    obtain ⟨first, one⟩ := one.items id
    obtain ⟨second, two⟩ := two.items id
    exact ⟨fun item => second { item with kind := first item }, by rw [two, one, Option.map_map]; rfl⟩

theorem Untouched.trans {u : State} (one : Untouched ctx s t) (two : Untouched ctx t u) : Untouched ctx s u :=
  ⟨one.requeues.trans two.requeues, two.items.trans one.items, two.sorts ∘ one.sorts, fun issue found => two.tabled issue (one.tabled issue found)⟩

theorem Untouched.endable (untouched : Untouched ctx s t) {id : OccurrenceId} (endable : Endable ctx s id) : Endable ctx t id :=
  ⟨fun unit index fresh => untouched.tabled _ (endable.1 unit index fresh), fun item inside => endable.2 item (untouched.items ▸ inside)⟩

theorem Untouched.signal (untouched : Untouched ctx s t) {signal : Signal} (fits : Fits ctx s signal) :
    Untouched ctx s (t.signal signal) :=
  untouched.trans ⟨signal_requeues t signal, by rw [signal_eq], fun sorts => sorts.signal ⟨fits.1, fun id named => untouched.endable (fits.2 id named)⟩,
    by rw [signal_eq]; exact fun _ found => found⟩

/-- What a raise ends may end: its host, its thrower and whatever owns a scope occurrence it passes. -/
structure Raisers (ctx : Ctx) (s : State) (origin : Origin) : Prop where
  host : ∀ id, origin.host = some id → Endable ctx s id
  thrower : ((ctx.program.element? origin.element).bind (·.event?)).isSome = true → ∀ id, origin.thrower = some id → Endable ctx s id
  owner : ∀ entry ∈ s.scopes, ∀ id, entry.occurrence = some id → Endable ctx s id

theorem Raisers.moved {origin : Origin} (may : Raisers ctx s origin) (untouched : Untouched ctx s t) : Raisers ctx t origin :=
  ⟨fun id is => untouched.endable (may.host id is), fun event id is => untouched.endable (may.thrower event id is),
    fun entry inside id is => untouched.endable (may.owner entry (scopes_congr untouched.requeues.scopes ▸ inside) id is)⟩

theorem Untouched.held (untouched : Untouched ctx s t) (scope : ScopeOccurrenceId) : Untouched ctx s (t.withdrawHeld scope) :=
  untouched.trans (.of (by rw [withdrawHeld_eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl t).items⟩, .same rfl rfl rfl rfl (by have less := held_quiet t scope; rw [withdrawHeld_eq] at less; exact less.held)⟩) (by rw [withdrawHeld_eq]))

theorem Untouched.drops (untouched : Untouched ctx s t) (inside : List ScopeOccurrenceId) : Untouched ctx s (t.dropRuns inside) :=
  untouched.trans (.of (by rw [dropRuns_eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl t).items⟩, .same rfl rfl rfl rfl⟩) (by rw [dropRuns_eq]))

/-- Where every write is offered already, carrying the rest carries none. -/
theorem Untouched.carries (untouched : Untouched ctx s t) (drained : s.draft.offered = s.writes.length) (offers : List WriteEvent) :
    Untouched ctx s (t.carryUnoffered offers).1 := by
  refine untouched.trans (.of ?_ (by rw [carryUnoffered_eq]))
  rw [carryUnoffered_eq]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, by show t.writes.length = t.draft.offered; rw [untouched.1.offered, untouched.1.writes, drained],
    fun _ inside => inside, (Rekinds.refl t).items⟩, .same rfl rfl rfl rfl⟩

/-- Where every write is offered already, what is carried on is what was carried. -/
theorem carried_none (drained : s.draft.offered = s.writes.length) {offers : List WriteEvent} (bare : offers = []) : (s.carryUnoffered offers).2 = [] := by
  rw [carryUnoffered_eq]
  dsimp only
  rw [bare, List.nil_append]
  exact List.drop_eq_nil_of_le (Nat.le_of_eq drained.symm)

/-- A catch of this trigger writes nothing. -/
def Silent (ctx : Ctx) (trigger : Trigger) : Prop := ∀ raised caught, ctx.catches raised trigger = some caught → caught.writes = []

/-- What a raise reads of the registered hooks and of admission in stage one. -/
structure Raises (ctx : Ctx) (propagation : Feature.Propagation.PropagationHooks) : Prop where
  mapped : propagation.mappedErrorOutputs = Feature.Work.mappedErrorOutputs Feature.Data.writeOutputs
  drops : propagation.dropRuns = Feature.Compensation.dropWithin
  unmapped : ctx.program.options.errorPathOutputs = .none
  uncalled : ctx.program.options.raisedCallOutputs = .none
  undetoured : ctx.program.options.errorExitCompensation = .drops
  contained : Feature.Propagation.propagatesFromHandler ctx = false
  boundaries : ∀ element, ∀ boundary ∈ Feature.Propagation.boundariesOf ctx element,
    boundary.envelope.asyncBefore = false ∧ Silent ctx boundary.subscription.trigger
  starts : ∀ state occurrence, ∀ start ∈ Feature.Propagation.eventSubProcesses ctx state occurrence, Silent ctx start.2.1.trigger

/-- What the chosen candidate writes is what its catch writes. -/
theorem best?_writes {α : Type} {raised : Raised} {trigger : α → Trigger} {candidates : List α} {chosen : α} {writes : List (String × Value)}
    (found : Feature.Propagation.best? ctx raised trigger candidates = some (chosen, writes)) :
    ∃ caught, ctx.catches raised (trigger chosen) = some caught ∧ writes = caught.writes := by
  unfold Feature.Propagation.best? at found
  obtain ⟨⟨caught, candidate⟩, folded, same⟩ := Option.map_eq_some_iff.mp found
  cases same
  refine ⟨caught, ?_, rfl⟩
  refine Laws.State.foldl_keeps (fun chosen => ∀ pair ∈ chosen, ctx.catches raised (trigger pair.2) = some pair.1) _
    candidates none (fun chosen candidate _ held pair member => ?_) (by simp) _ folded
  split at member
  · exact held pair member
  · cases member; assumption
  · split at member
    · cases member; assumption
    · exact held pair member

section Raise

variable {propagation : Feature.Propagation.PropagationHooks}

theorem mapped_nothing (raises : Raises ctx propagation) {origin : Origin} (ran : propagation.mappedErrorOutputs ctx origin [] s = .ok t) : t = s := by
  rw [raises.mapped] at ran
  unfold Feature.Work.mappedErrorOutputs at ran
  rw [raises.unmapped] at ran
  cases hosted : origin.host with
  | none => rw [hosted] at ran; cases ran
  | some host =>
    rw [hosted] at ran
    obtain ⟨_, -, ran⟩ := Laws.ok_bind ran
    simp only [List.filter_nil, List.isEmpty_nil, ↓reduceIte] at ran
    unfold Feature.Data.writeOutputs at ran
    cases ran
    rfl

theorem hostLeaves_untouched (raises : Raises ctx propagation) {origin : Origin} (may : Raisers ctx s origin) {removed : Option ScopeOccurrenceId}
    (ran : Feature.Propagation.hostLeaves propagation ctx origin removed s = .ok t) : Untouched ctx s t := by
  unfold Feature.Propagation.hostLeaves at ran
  split at ran
  · cases ran; exact .refl _
  · rename_i hosted
    split at ran
    · cases ran; exact .refl _
    · obtain ⟨written, wrote, made⟩ := Laws.ok_map ran
      subst made
      obtain rfl := mapped_nothing raises wrote
      split
      · exact .refl _
      · exact (Untouched.refl _).signal (.complete (may.host _ hosted))

theorem catchDecided_untouched (raises : Raises ctx propagation) {origin : Origin} (may : Raisers ctx s origin) {scope : ScopeOccurrenceId} {removed : Option ScopeOccurrenceId}
    (ran : Feature.Propagation.catchDecided propagation ctx origin scope [] removed s = .ok t) : Untouched ctx s t := by
  unfold Feature.Propagation.catchDecided at ran
  exact hostLeaves_untouched raises may (by simpa [bind, Except.bind] using ran)

theorem throwerLeaves_untouched {origin : Origin} {s : State} (may : Raisers ctx s origin) : Untouched ctx s (Feature.Propagation.throwerLeaves ctx origin s) := by
  unfold Feature.Propagation.throwerLeaves
  dsimp only
  split
  · rename_i standing event
    obtain ⟨id, thrown, found⟩ := Option.bind_eq_some_iff.mp standing
    exact (Untouched.refl _).signal (.complete ((occurrence?_some found).2 ▸ may.thrower (by rw [event]; rfl) id thrown))
  · exact .refl _

theorem fires_untouched (boundary : Boundary) (host : Option OccurrenceId) (scope : ScopeOccurrenceId) (offers : List WriteEvent) (s : State)
    (may : ∀ id, host = some id → Endable ctx s id) :
    Untouched ctx s (boundary.fire host none scope [] offers s) := by
  rw [Laws.Hooks.fire_eq]
  refine Untouched.signal ?_ (.plain trivial)
  split
  · cases host with
    | none => exact .refl _
    | some owner => exact (Untouched.refl _).signal (.cancel (may owner rfl))
  · exact .refl _

theorem undetoured_none (raises : Raises ctx propagation) {raised : Raised} {origin : Origin} {catcher : ScopeOccurrenceId} {element : ElementId}
    {inclusive : Bool} : Feature.Propagation.exitDetour propagation ctx raised origin catcher element inclusive s = none := by
  unfold Feature.Propagation.exitDetour
  rw [raises.undetoured]

theorem interrupted_untouched (raises : Raises ctx propagation) {occurrence : ScopeOccurrence} {parent : ScopeOccurrenceId}
    (ran : Feature.Propagation.interruptedOutputs ctx occurrence parent s = .ok t) : t = s := by
  unfold Feature.Propagation.interruptedOutputs at ran
  rw [raises.unmapped] at ran
  cases ran; rfl

theorem dropped_untouched (raises : Raises ctx propagation) (scope : ScopeOccurrenceId) (s : State) :
    Untouched ctx s ((propagation.dropRuns ctx scope s).withdrawHeld scope) := by
  rw [raises.drops]
  exact ((Untouched.refl s).drops _).held _

theorem leaves_untouched (raises : Raises ctx propagation) {raised : Raised} (uncancelled : raised.isCancel = false) {origin : Origin} (may : Raisers ctx s origin)
    {occurrence : ScopeOccurrence} {parent : ScopeOccurrenceId} {boundary : Boundary} {carried : Bool} (drained : s.draft.offered = s.writes.length)
    (inside : occurrence ∈ s.scopes) (unmarked : boundary.envelope.asyncBefore = false)
    (ran : Feature.Propagation.leaveOccurrence propagation ctx raised origin occurrence parent boundary [] s = .ok (t, carried)) : Untouched ctx s t := by
  unfold Feature.Propagation.leaveOccurrence at ran
  rw [uncancelled, undetoured_none raises, unmarked] at ran
  simp only [Bool.false_eq_true, ↓reduceIte] at ran
  split at ran
  · obtain ⟨decided, decision, ran⟩ := Laws.ok_bind ran
    obtain ⟨outputs, out, made⟩ := Laws.ok_map ran
    cases made
    obtain rfl := interrupted_untouched raises out
    have dropped := dropped_untouched raises occurrence.id s
    have before := (dropped.trans (catchDecided_untouched raises (may.moved dropped) decision)).carries drained origin.offers
    exact before.trans (fires_untouched _ _ _ _ _ fun id is => before.endable (may.owner occurrence inside id is))
  · obtain ⟨decided, decision, ran⟩ := Laws.ok_bind ran
    cases ran
    have before := catchDecided_untouched raises may decision
    have fired := before.trans (fires_untouched boundary occurrence.occurrence parent origin.offers decided fun id is => before.endable (may.owner occurrence inside id is))
    exact fired.trans (throwerLeaves_untouched (may.moved fired))

theorem exhausted_untouched (raises : Raises ctx propagation) {raised : Raised} {origin : Origin} (may : Raisers ctx s origin) {handler : Option ScopeOccurrenceId}
    (ran : Feature.Propagation.exhausted propagation ctx raised origin handler s = .ok t) : Untouched ctx s t := by
  unfold Feature.Propagation.exhausted at ran
  split at ran
  · obtain ⟨left, leaves, ran⟩ := Laws.ok_bind ran
    obtain ⟨_, -, ran⟩ := Laws.ok_bind ran
    cases ran
    exact (hostLeaves_untouched raises may leaves).signal (.plain trivial)
  · unfold Feature.Propagation.unhandledError at ran
    split at ran
    · obtain ⟨left, leaves, made⟩ := Laws.ok_map ran
      subst made
      exact (hostLeaves_untouched raises may leaves).signal (.plain trivial)
    · obtain ⟨left, leaves, ran⟩ := Laws.ok_bind ran
      split at ran
      · simp at ran
      · split at ran
        · cases ran; exact hostLeaves_untouched raises may leaves
        · simp at ran
  · obtain ⟨left, leaves, made⟩ := Laws.ok_map ran
    subst made
    have before := hostLeaves_untouched raises may leaves
    exact before.trans (throwerLeaves_untouched (may.moved before))
  · simp at ran

theorem level_starts {origin : Origin} {occurrence : ScopeOccurrence} {jumped : Option (Option ElementId)} {start : ElementId × Subscription × Bool}
    (inside : start ∈ Feature.Propagation.levelCandidates ctx origin s occurrence jumped) :
    start ∈ Feature.Propagation.eventSubProcesses ctx s occurrence := by
  unfold Feature.Propagation.levelCandidates at inside
  split at inside
  · unfold Feature.Propagation.handlerCandidates at inside
    dsimp only at inside
    split at inside
    · cases inside
    · split at inside
      · exact inside
      · split at inside
        · cases inside
        · exact (List.mem_filter.mp inside).1
  · unfold Feature.Propagation.jumpCandidates at inside
    dsimp only at inside
    split at inside
    · cases inside
    · exact inside

/-- An Event Sub-Process is a Scope, so no Terminate End. -/
theorem level_calm (names : ∀ element ∈ ctx.program.elements, ctx.program.element? element.header.id = some element) {occurrence : ScopeOccurrence}
    {start : ElementId × Subscription × Bool} (inside : start ∈ Feature.Propagation.eventSubProcesses ctx s occurrence) : ¬ Terminates ctx start.1 := by
  unfold Feature.Propagation.eventSubProcesses Feature.Propagation.startsOf at inside
  obtain ⟨child, listed, made⟩ := List.mem_filterMap.mp inside
  obtain ⟨⟨header, payload⟩, typed, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp made
  have present : child ∈ ctx.program.elements := by
    rcases Laws.State.childrenOf_mem listed with ⟨_, _, there⟩ | ⟨_, there⟩
    · obtain ⟨_, -, found⟩ := List.mem_filterMap.mp there
      exact Laws.IL.element?_mem found
    · exact (List.mem_filter.mp there).1
  refine unterminated_scope ?_
  dsimp only
  rw [← Laws.Step.scope?_header typed, names child present, Option.bind_some, typed]; rfl

theorem search_untouched (raises : Raises ctx propagation) (names : ∀ element ∈ ctx.program.elements, ctx.program.element? element.header.id = some element) {raised : Raised} (uncancelled : raised.isCancel = false) {origin : Origin} (may : Raisers ctx s origin)
    (drained : s.draft.offered = s.writes.length) (bare : origin.offers = []) {carried : Bool} : ∀ fuel jumped current,
      Feature.Propagation.searchScopes propagation ctx raised origin s fuel jumped current = .ok (t, carried) → Untouched ctx s t
  | 0, _, _, ran => exhausted_untouched raises may (Laws.Propagation.uncarried_ok (by simpa [Feature.Propagation.searchScopes] using ran)).1
  | _ + 1, _, none, ran => exhausted_untouched raises may (Laws.Propagation.uncarried_ok (by simpa [Feature.Propagation.searchScopes] using ran)).1
  | fuel + 1, jumped, some current, ran => by
    unfold Feature.Propagation.searchScopes at ran
    split at ran
    · simp at ran
    · rename_i occurrence found
      dsimp only at ran
      split at ran
      · rw [raises.contained] at ran
        exact exhausted_untouched raises may (Laws.Propagation.uncarried_ok ran).1
      · obtain ⟨passed, pass, ran⟩ := Laws.ok_bind ran
        obtain rfl : s = passed := by
          unfold Feature.Propagation.passCallOutputs at pass
          rw [raises.uncalled] at pass
          cases pass; rfl
        split at ran
        · rename_i element start interrupting writes handled
          obtain ⟨caught, catches, rfl⟩ := best?_writes handled
          have calm := level_calm names (level_starts (Laws.Propagation.decidedOnly_mem (Laws.Propagation.best?_mem handled)))
          have silent := raises.starts _ _ _ (level_starts (Laws.Propagation.decidedOnly_mem (Laws.Propagation.best?_mem handled))) _ _ catches
          rw [silent] at ran
          have undetoured : (if interrupting then Feature.Propagation.exitDetour propagation ctx raised origin occurrence.id element false s else none) = none := by
            split
            · exact undetoured_none raises
            · rfl
          simp only [undetoured] at ran
          obtain ⟨decided, decision, ran⟩ := Laws.ok_bind ran
          cases ran
          cases interrupting
          · have before := (catchDecided_untouched raises may decision).signal
              (.begins (request := { element, scope := occurrence.id, handled := Feature.Propagation.handledFailure decided raised origin, offers := origin.offers }) calm nofun nofun ⟨bare, .inl rfl⟩)
            exact before.trans (throwerLeaves_untouched (may.moved before))
          · have dropped := dropped_untouched raises occurrence.id s
            have decidedU := dropped.trans (catchDecided_untouched raises (may.moved dropped) decision)
            exact (decidedU.carries drained _).signal (.begins calm nofun nofun
              ⟨carried_none (by rw [decidedU.1.offered, decidedU.1.writes]; exact drained) bare, .inl rfl⟩)
        · rename_i boundary writes parent _ bounded _
          obtain ⟨caught, catches, rfl⟩ := best?_writes bounded
          have offered := Laws.Propagation.decidedOnly_mem (Laws.Propagation.best?_mem bounded)
          have ⟨unmarked, silent⟩ : boundary.envelope.asyncBefore = false ∧ Silent ctx boundary.subscription.trigger := by
            split at offered
            · split at offered
              · cases offered
              · exact raises.boundaries _ _ offered
            · cases offered
          rw [silent _ _ catches] at ran
          exact leaves_untouched raises uncancelled may drained (scopeOf?_some found).1 unmarked ran
        · exact search_untouched raises names uncancelled may drained bare fuel _ _ ran

/-- **A raise touches nothing a condition reads.** `drained`: a unit starts with every write offered. -/
theorem raise_untouched (raises : Raises ctx propagation) (names : ∀ element ∈ ctx.program.elements, ctx.program.element? element.header.id = some element) {raised : Raised} (uncancelled : raised.isCancel = false) {origin : Origin} (may : Raisers ctx s origin)
    (drained : s.draft.offered = s.writes.length) (bare : origin.offers = []) {carried : Bool}
    (ran : Feature.Propagation.raise propagation ctx raised origin s = .ok (t, carried)) : Untouched ctx s t := by
  unfold Feature.Propagation.raise at ran
  dsimp only at ran
  split at ran
  · rename_i host boundary writes hosted bounded
    obtain ⟨caught, catches, rfl⟩ := best?_writes bounded
    have offered := Laws.Propagation.decidedOnly_mem (Laws.Propagation.best?_mem bounded)
    have ⟨unmarked, silent⟩ : boundary.envelope.asyncBefore = false ∧ Silent ctx boundary.subscription.trigger := by
      split at offered
      · cases offered
      · exact raises.boundaries _ _ offered
    rw [silent _ _ catches, unmarked, show lastWrites ([] : List (String × Value)) = [] by simp [lastWrites, keyed]] at ran
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨left, leaves, made⟩ := Laws.ok_map ran
    cases made
    obtain rfl := mapped_nothing raises leaves
    exact (((Untouched.refl _).carries drained _).signal (.complete (may.host _ hosted))).trans (fires_untouched _ _ _ _ _ nofun)
  · exact search_untouched raises names uncancelled may drained bare _ _ _ ran

end Raise

/-! ## The signals no hook of a begin or a completion runs -/

/-- **`Hooks.written` after a raise in the lane**: whatever it offers, an item is accurate, still owed a write or excused. -/
theorem offerWrites_upkept (edge : ctx.program.options.conditionalRetrigger = .edge) {writes : List WriteEvent}
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (formed : WellFormed ctx.program s)
    (ran : offerWrites ctx writes s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  unfold offerWrites at ran
  obtain ⟨⟨after, fired⟩, offered, ran⟩ := Laws.ok_bind ran
  cases ran
  obtain ⟨-, moved, -⟩ := offerBeside_settles edge (skip := fun _ => false) (fun _ _ => rfl) _ formed offered
  refine ⟨by rw [moved.writes, moved.offered]; exact kept.1, fun item inside trigger condition => ?_, kept.sorts.rekinds moved⟩
  rcases (kept.awaitsMore (more := fun _ => (false : Bool) = true) fun _ => False.elim).offersAny edge (skip := fun _ => false) (fun _ _ => rfl) formed offered
      (fun _ kind doom => doom.moved moved kind) item inside trigger condition with accurate | ⟨write, waits, -, to⟩ | skipped | doom
  · exact .inl accurate
  · exact .inr (.inl ⟨write, by rw [moved.writes, moved.offered]; exact waits, to⟩)
  · cases skipped
  · exact .inr (.inr (.inr doom))

/-- **`Hooks.removeVariables` of Data in the lane**: a deletion owes every condition that reads it. -/
theorem removeVariables_upkept (plain : NamesDecide ctx) {scope : ScopeOccurrenceId} {names : List String} {source : WriteSource}
    (formed : WellFormed ctx.program s) (kept : Upkept ctx (fun _ => False) (Excused ctx) s)
    (ran : Feature.Data.removeVariables ctx scope names source s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  unfold Feature.Data.removeVariables at ran
  cases ran
  induction names generalizing s with
  | nil => exact kept
  | cons name rest next =>
    simp only [List.foldl_cons]
    have both := Laws.Data.removeAt_induction (source := source) (state := s) (name := name) (owner := Feature.Data.itemOwner? ctx s scope name <|> s.owner? scope name)
      (fun u => WellFormed ctx.program u ∧ Upkept ctx (fun _ => False) (Excused ctx) u)
      (fun u target name ⟨formed, kept⟩ => ⟨removeVariable_wellFormed formed, kept.wrote (queues := by unfold State.removeVariable; exact .same rfl rfl rfl rfl) formed plain (removeVariable_wrote u target name) (removeVariable_alone u target name) rfl rfl fun item excused => by
        have same : (u.removeVariable target name).scopeMap = u.scopeMap ∧ (u.removeVariable target name).owners = u.owners ∧
            (u.removeVariable target name).openItems = u.openItems ∧ allSignals (u.removeVariable target name) = allSignals u := by
          unfold State.removeVariable; exact ⟨rfl, rfl, rfl, rfl⟩
        rcases excused with ⟨key, write, may, queued, f, withdraw, stored, withdraws, taken⟩ | waits
        · exact .inl ⟨key, write, may, by rw [same.2.2.2]; exact queued, f, withdraw, by rw [same.2.2.1]; exact stored, withdraws, taken.congr same.1 same.2.1 rfl rfl rfl⟩
        · exact .inr (waits.congr rfl rfl (fun root => by rw [calledRoot_same same.1]; exact root) fun _ inside => by rw [same.2.2.2]; exact inside)⟩)
      (fun u facts ⟨formed, kept⟩ => ⟨recordWrites_wellFormed formed facts, kept.records facts⟩) ⟨formed, kept⟩
    exact next both.1 both.2

/-- What a cut whose removed firings doomed nothing left open keeps: `Upkept.cut` asks that no withdrawing item goes at all. -/
theorem Upkept.cutBy {awaits : OpenItem → Prop} (kept : Upkept ctx awaits (Excused ctx) s) (formed : WellFormed ctx.program s) (formedT : WellFormed ctx.program t)
    (cut : Cut s t) (spares : ∀ f ∈ itemList s.openItems, ∀ withdraw, withdrawal ctx f = some withdraw → ∀ x ∈ itemList t.openItems, Taken s x withdraw →
      t.openItems[f.id]? = some f) : Upkept ctx awaits (Excused ctx) t := by
  have old : ∀ x ∈ itemList t.openItems, x ∈ itemList s.openItems := fun x inside => by
    obtain ⟨key, at_⟩ := mem_itemList.mp inside
    exact mem_itemList.mpr ⟨key, (cut.items key).elim (fun gone => by rw [gone] at at_; cases at_) fun same => same ▸ at_⟩
  refine kept.moved formed formedT cut.log.1 cut.log.2 cut.clock (fun x inside _ _ doom => ?_) (sorts := cut.sorts) fun x inside =>
    .inr ⟨old x inside, by unfold homeScope State.ownScope State.localScope? State.ownedBy; rw [cut.scopes, cut.owners],
      fun over _ => ⟨scopeOf?_congr cut.scopes over, by rw [cut.variables]⟩⟩
  rcases doom with ⟨key, write, may, queued, f, withdraw, stored, withdraws, struck⟩ | waits
  · obtain rfl : f.id = key := formed.distinct.items _ _ stored
    exact .inl ⟨f.id, write, may, by rw [cut.queued]; exact queued, f, withdraw, spares f (mem_itemList.mpr ⟨_, stored⟩) withdraw withdraws x inside struck, withdraws,
      struck.congr cut.scopes cut.owners rfl rfl rfl⟩
  · exact .inr (waits.congr rfl rfl (fun root => by rw [calledRoot_same cut.scopes]; exact root) fun request queued => by rw [cut.queued]; exact queued)

/-- **A queued cancellation keeps the lane's invariant**: what a firing it takes along would have withdrawn, it takes too. `bare`: no item the
occurrence itself holds withdraws anything (C in the README). -/
theorem cancel_upkept {le : Issue → Issue → Bool} {id : OccurrenceId} (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (formed : WellFormed ctx.program s)
    (bare : ∀ item ∈ itemList s.openItems, item.id.occurrence = id → withdrawal ctx item = none) :
    Upkept ctx (fun _ => False) (Excused ctx) (s.cancelOccurrence le id) := by
  cases found : s.occurrence? id with
  | none => rw [cancelOccurrence_absent found]; exact kept
  | some occurrence =>
    obtain ⟨member, named⟩ := occurrence?_some found
    have cut : Cut s (s.withdrawOccurrence id) := .withdraw formed (.host id)
    have closed := closeOwnItems_wellFormed formed id
    obtain ⟨withdrawn, -, same⟩ := withdrawAll (((s.closeOwnItems id).disarm id).scopes.filter (·.occurrence == some id)) _ (disarm_wellFormed closed id)
    rw [← withdrawOccurrence_eq formed.owners] at withdrawn same
    have old : ∀ x ∈ itemList (s.withdrawOccurrence id).openItems, s.openItems[x.id]? = some x ∧ (s.withdrawOccurrence id).openItems[x.id]? = some x := fun x inside => by
      obtain ⟨key, at_⟩ := mem_itemList.mp inside
      obtain rfl := withdrawn.distinct.items _ _ at_
      exact ⟨(cut.items x.id).elim (fun gone => by rw [gone] at at_; cases at_) fun same => same ▸ at_, at_⟩
    have spared : ∀ x ∈ itemList (s.withdrawOccurrence id).openItems, ¬ Taken s x (.host id) := fun x inside taken => by
      have none_ := (taken_iff formed (old x inside).1 (.host id)).mpr taken
      rw [show (Withdrawal.host id).withdrawFrom s = s.withdrawOccurrence id from rfl, (old x inside).2] at none_
      cases none_
    have keptW : Upkept ctx (fun _ => False) (Excused ctx) (s.withdrawOccurrence id) := kept.cutBy formed withdrawn cut fun f openF withdraw withdraws x inside struck => by
      obtain ⟨_, atF⟩ := mem_itemList.mp openF
      obtain rfl := formed.distinct.items _ _ atF
      refine (cut.items f.id).elim (fun gone => ?_) fun same => same.trans atF
      refine absurd ?_ (spared x inside)
      have openX : x ∈ itemList s.openItems := mem_itemList.mpr ⟨_, (old x inside).1⟩
      have hanging : f.attachedTo = some id → Taken s x (.host id) := fun hangs => by
        rcases withdrawal_of withdraws with ⟨p, rfl, onF⟩ | ⟨p, rfl, onF⟩ | ⟨-, onF, -⟩
        · obtain rfl := Option.some.inj (onF.symm.trans hangs); exact struck
        · obtain rfl := Option.some.inj (onF.symm.trans hangs); exact .inr (.inl struck)
        · rw [onF] at hangs; cases hangs
      rcases (taken_iff formed atF (.host id)).mp gone with own | hangs | ⟨entry, owned, lies⟩
      · rw [bare f openF own] at withdraws; cases withdraws
      · exact hanging hangs
      · by_cases hangs : f.attachedTo = some id
        · exact hanging hangs
        · obtain ⟨inside_, owns⟩ := mem_ownedBy owned
          rcases struck_inside formed openF openX withdraws (by rw [scopeOf?_of_mem formed.distinct.scopesKeyed inside_]; exact owns) hangs lies struck with within | on
          · exact .inr (.inr ⟨entry, owned, within⟩)
          · exact .inr (.inl on)
    have free : ∀ item ∈ itemList (s.withdrawOccurrence id).openItems, item.id.occurrence ≠ occurrence.id ∧ item.attachedTo ≠ some occurrence.id := fun item inside =>
      ⟨fun own => spared item inside (.inl (own.trans named)), fun on => spared item inside (.inr (.inl (named ▸ on)))⟩
    have parting : Upkept ctx (fun _ => False) (Parting ctx occurrence.id) (s.withdrawOccurrence id) :=
      ⟨keptW.1, fun item inside trigger condition => (keptW.2 item inside trigger condition).imp_right (·.imp_right (·.imp_right .inl)), keptW.sorts⟩
    have cancels := cancelOccurrence_some (le := le) found
    obtain ⟨ended, cancelled, made⟩ := cancels
    rw [made]
    have stays : occurrence ∈ (s.withdrawOccurrence id).occurrences := by
      rw [same, disarm_eq closed.rangeKeyed closed.attached]
      refine mem_occurrenceList_filter_val.mpr ⟨by rw [closeOwnItems_def]; exact member, ?_⟩
      cases begunFlag : occurrence.begun
      · rw [Bool.false_or, Bool.not_eq_true', List.any_eq_false]
        intro reserving held _
        obtain ⟨heldOld, attached⟩ := List.mem_filter.mp held
        obtain ⟨host, hosted, hostNamed, rest⟩ := closed.owned.attachments reserving heldOld _ (by simpa only [beq_iff_eq] using attached)
        rw [closeOwnItems_def] at hosted
        rw [nodup_map_eq formed.distinct.occurrences hosted member (hostNamed.trans named.symm)] at rest
        simp only [rest.1, Bool.true_eq_false] at begunFlag
      · simp only [List.any_filter, Bool.true_or]
    have removed := parting.removes (le := le) withdrawn stays free
    rw [named] at removed
    exact removed.same ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl _).items⟩, .same rfl rfl rfl rfl⟩ rfl

/-- An instance's end leaves nothing open. -/
theorem ended_empty {le : Issue → Issue → Bool} {status : InstanceStatus} {failure : Option InstanceFailure} {program : Program} (formed : WellFormed program s) :
    ∀ item, item ∉ itemList (Step.endInstance le status failure s).openItems := fun item inside => by
  obtain ⟨present, -, reach⟩ := formed.rooted
  rw [show (Step.endInstance le status failure s).openItems = (s.clearInside le State.root).openItems by rw [Laws.Step.endInstance_eq]] at inside
  obtain ⟨old, outside | kept⟩ := ((clearInside_cleared (le := le) formed present []).items item).mp inside
  · obtain ⟨entry, member, named⟩ := List.mem_map.mp (formed.owned.itemScopes item old)
    exact absurd (named ▸ reach entry member) outside
  · cases kept

/-- **An instance's end leaves no condition open.** -/
theorem endInstance_upkept {le : Issue → Issue → Bool} {status : InstanceStatus} {failure : Option InstanceFailure} (formed : WellFormed ctx.program s)
    (bound : s.draft.offered ≤ s.writes.length) (sorts : Sorts ctx s) : Upkept ctx (fun _ => False) (Excused ctx) (Step.endInstance le status failure s) := by
  obtain ⟨present, -, reach⟩ := formed.rooted
  have cleared := clearInside_cleared (le := le) formed present []
  have log : (Step.endInstance le status failure s).writes = s.writes ∧ (Step.endInstance le status failure s).draft.offered = s.draft.offered ∧
      (Step.endInstance le status failure s).openItems = (s.clearInside le State.root).openItems := by
    rw [Laws.Step.endInstance_eq]; unfold State.clearInside State.recordCancelled; exact ⟨rfl, rfl, rfl⟩
  refine ⟨by rw [log.1, log.2.1]; exact bound, fun item inside => ?_, by
    rw [Laws.Step.endInstance_eq]
    exact ((clear_shrinks (le := le) formed present []).sorts sorts).same rfl rfl rfl rfl⟩
  rw [log.2.2] at inside
  obtain ⟨old, outside | kept⟩ := (cleared.items item).mp inside
  · obtain ⟨entry, member, named⟩ := List.mem_map.mp (formed.owned.itemScopes item old)
    exact absurd (named ▸ reach entry member) outside
  · cases kept

/-! ## The unit of a queued signal -/

/-- What a queued firing ran: its item's, where it is still open, else nothing. `Laws.Step.Performed` names neither. -/
theorem fire_ran {hooks : Hooks} {key : ItemKey} {fired : Fired} {p : State} (ran : Step.dispatchSignal hooks ctx (.fire key fired) p = .ok t) :
    (∃ item, p.openItems[key]? = some item ∧ Step.fireItem hooks ctx item fired p = .ok t) ∨ p.openItems[key]? = none ∧ t = p := by
  obtain ⟨-, -, ran⟩ := Laws.Step.perform_ok (Laws.Step.dispatchSignal_eq ▸ ran)
  simp only [Step.signalWork] at ran
  split at ran
  · rename_i item found; exact .inl ⟨item, found, ran⟩
  · rename_i found; exact .inr ⟨found, (Except.ok.inj ran).symm⟩

/-- What the walk reads of a reached state between two units beside its conditions and its queues: each a fact of the reached
states of an admitted program that another invariant keeps (`EntersOnce`, `Unframed`, `HeldBegun`, `Absence`). -/
structure Standing (ctx : Ctx) (s : State) : Prop where
  /-- The owner of a scope occurrence an Event Sub-Process start stands in owns no other. -/
  owners : SoleOwners s
  begins : ∀ request, Signal.begin request ∈ allSignals s → ∀ element, BeginsElement s request element → ScopeAlone ctx s element request.scope
  taken : ∀ flow scope source, Token.flow flow scope source ∈ allQueuedTokens s → ∀ target, ctx.program.target? flow = some target → ScopeAlone ctx s target scope
  released : ∀ host ∈ s.occurrences, ScopeAlone ctx s host.element host.scope
  /-- An occurrence owns one uncalled scope occurrence at most, which the commit reads. -/
  once : ∀ a ∈ s.scopes, ∀ b ∈ s.scopes, ∀ o, a.occurrence = some o → b.occurrence = some o → a.calledInstance = none → b.calledInstance = none → a.id = b.id
  held : Laws.State.HeldBegun s
  uncancelled : ∀ raised origin, Signal.raise raised origin ∈ allSignals s → raised.isCancel = false
  uncompensated : ∀ scope activity trigger leave resume, Signal.compensate scope activity trigger leave resume ∉ allSignals s
  unready : ∀ scope trigger ordinal, Signal.compensationReady scope trigger ordinal ∉ allSignals s

/-- No work lies in a Call's frame, so the owner of the scope occurrence it lies in owns no other. -/
theorem soleAt_of (kept : Proofs.Concurrency.Sole.EntersOnce ctx.program s) {scope : ScopeOccurrenceId}
    (free : Proofs.Concurrency.Unframed.NoFrame s scope) : SoleAt s scope := by
  intro uncalled o owner entry owned
  obtain ⟨holder, at_, owns⟩ := Option.bind_eq_some_iff.mp owner
  obtain ⟨stands, named⟩ := scopeOf?_some at_
  obtain ⟨inside, ownsEntry⟩ := mem_ownedBy owned
  have none_ : holder.calledInstance = none := by
    rw [calledRoot_eq, at_] at uncalled
    cases called : holder.calledInstance <;> simp_all
  rw [← named]
  exact kept.lone holder stands entry inside o owns ownsEntry none_ (free.open_ holder stands named)

/-- **What a unit reads of the state it starts from, from the invariants that hold there**, where no batch runs. -/
theorem standing_of (formed : WellFormed ctx.program s) (nested : Laws.IL.ILNested ctx.program) (kept : Proofs.Concurrency.Sole.EntersOnce ctx.program s)
    (unframed : Proofs.Concurrency.Unframed.Unframed ctx.program s) (held : HeldBegun s) (excluded : Proofs.Concurrency.Schedules.Excluded s) (batch : s.batchSignals = []) :
    Standing ctx s where
  owners item inside site entry stands named uncalled o owns := Proofs.Concurrency.Sole.owner_sole formed kept nested inside site stands named uncalled owns
  begins request inside _ _ _ := soleAt_of kept (unframed.names _ (.begins (.inl inside) rfl))
  taken flow scope source inside _ _ _ := soleAt_of kept (unframed.names _ (.flow inside))
  released host member _ := soleAt_of kept (unframed.names _ (.occurrence member rfl))
  once := kept.once
  held := held
  uncancelled raised origin inside := by
    cases cancels : raised.isCancel with
    | false => rfl
    | true =>
      have carried : Sum.inr origin ∈ Laws.Step.triggersOf (allSignals s) := List.mem_filterMap.mpr ⟨_, inside, by simp [cancels]⟩
      rw [excluded.free.queued] at carried; cases carried
  uncompensated scope activity trigger leave resume inside := by
    have carried : Sum.inl trigger ∈ Laws.Step.triggersOf (allSignals s) := List.mem_filterMap.mpr ⟨_, inside, rfl⟩
    rw [excluded.free.queued] at carried; cases carried
  unready scope trigger ordinal inside := by
    simp only [allSignals, batch, List.append_nil] at inside
    obtain ⟨key, found⟩ := mem_values.mp inside
    exact excluded.unready key scope trigger ordinal found

/-- The hooks a signal's work runs beside a begin's and a completion's. -/
structure Signals (ctx : Ctx) (hooks : Hooks) (subscriptions : SubscriptionsHooks) (work : Feature.Work.WorkHooks)
    (propagation : Feature.Propagation.PropagationHooks) : Prop where
  trigger : hooks.trigger = trigger subscriptions
  flow : subscriptions.standBefore = Feature.Flow.standBefore
  activities : hooks.triggerActivity = Feature.Work.triggerActivity work Feature.Data.writeOutputs
  raise : hooks.raise = Feature.Propagation.raise propagation
  written : hooks.written = offerWrites
  remove : hooks.removeVariables = Feature.Data.removeVariables
  /-- No Signal carries variables. -/
  bare : ctx.program.options.signalPayload = .none

/-- A queued firing hands a start nothing: a Conditional's has no values, a Signal's no variables. -/
theorem Signals.valued {hooks : Hooks} {subscriptions : SubscriptionsHooks} {work : Feature.Work.WorkHooks}
    {propagation : Feature.Propagation.PropagationHooks} (signals : Signals ctx hooks subscriptions work propagation) {g : OpenItem} {fired : Fired} {p : State}
    (firing : (∃ write, fired = .condition write) ∨ ∃ firing, fired = .signal firing) : Valued subscriptions ctx g fired p := by
  intro _ _ subscription interrupting state values _ admitted _
  refine .inl ?_
  rcases firing with ⟨write, rfl⟩ | ⟨firing, rfl⟩ <;> unfold admitFiring at admitted <;> dsimp only at admitted
  · split at admitted <;> cases admitted; rfl
  · repeat' split at admitted
    all_goals first | cases admitted; done | skip
    unfold signalVariables at admitted
    rw [signals.bare] at admitted
    dsimp only at admitted
    split at admitted <;> cases admitted; rfl

/-- Popping a signal leaves every other one queued. -/
theorem popped_signals {unit : UnitKey} {next : Signal} (found : s.queuedSignals[unit]? = some next) :
    ∀ signal ∈ allSignals s, signal = next ∨ signal ∈ allSignals { s with queuedSignals := s.queuedSignals.erase unit } := by
  intro signal inside
  rcases List.mem_append.mp inside with keyed | batch
  · obtain ⟨key, at_⟩ := mem_values.mp keyed
    by_cases same : key = unit
    · subst same; rw [found] at at_; exact .inl (Option.some.inj at_).symm
    · refine .inr (List.mem_append_left _ (mem_values.mpr ⟨key, ?_⟩))
      rw [Std.ExtTreeMap.getElem?_erase, ite_eq_right fun equal => same (Std.LawfulEqCmp.eq_of_compare equal).symm]; exact at_
  · exact .inr (List.mem_append_right _ batch)

/-- **Popping a signal that is neither a firing nor a begin** leaves every condition accurate or excused. -/
theorem Settled.pops (settled : Settled ctx s) {unit : UnitKey} {next : Signal} (found : s.queuedSignals[unit]? = some next)
    (firing : ∀ key fired, next ≠ .fire key fired) (begins : ∀ request, next ≠ .begin request) :
    Settled ctx { s with queuedSignals := s.queuedSignals.erase unit } := fun item inside trigger condition => by
  have popped := popped_signals found
  rcases settled item inside trigger condition with accurate | ⟨key, write, may, queued, f, withdraw, stored, withdraws, struck⟩ | ⟨at_, root, other, queued, lies⟩
  · exact .inl (accurate.reads rfl rfl rfl rfl)
  · exact .inr (.inl ⟨key, write, may, (popped _ queued).resolve_left fun same => firing _ _ same.symm, f, withdraw, stored, withdraws, struck.congr rfl rfl rfl rfl rfl⟩)
  · exact .inr (.inr ⟨at_, by rw [calledRoot_same rfl]; exact root, other, (popped _ queued).resolve_left fun same => begins _ same.symm, lies⟩)

theorem reserve_untouched (s : State) (element : ElementId) (scope : ScopeOccurrenceId) : Untouched ctx s (s.reserve element scope).1 := by
  simp only [State.reserve, State.activate, State.issueOccurrence, State.issue]
  exact .of ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl s).items⟩,
    .issues rfl rfl (fun _ found => tabled_insert _ _ _ _ (tabled_insert _ _ _ _ found)) rfl⟩ rfl

/-- Everything the walk of the closure's units takes: the registered hooks, their contract over `base`, and what admission says. -/
structure Lane (ctx : Ctx) (base : Program → State → Prop) (pick : Laws.Step.Pick) (hooks : Hooks) (hookWrites : Laws.Step.PipelineWrites)
    (work : Feature.Work.WorkHooks) (subscriptions : SubscriptionsHooks) (propagation : Feature.Propagation.PropagationHooks)
    (settledAt : State → OccurrenceId → Prop) : Prop where
  implies : ∀ program state, base program state → WellFormed program state
  phases : Laws.Step.BodyPhases base pick
  pipes : Laws.Step.PipelinePhases base
  contract : Laws.Step.HookContract hooks hookWrites base
  pipeline : Pipeline hooks ctx
  begins : Begins ctx hooks work
  signals : Signals ctx hooks subscriptions work propagation
  admits : Admits ctx
  raises : Raises ctx propagation
  laws : Lawful ctx settledAt
  unheld : ∀ state, base ctx.program state → ∀ scope, state.slots.compensation.holder? scope = none

section Lane

variable {base : Program → State → Prop} {pick : Laws.Step.Pick} {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}
  {work : Feature.Work.WorkHooks} {subscriptions : SubscriptionsHooks} {propagation : Feature.Propagation.PropagationHooks}
  {settledAt : State → OccurrenceId → Prop} (lane : Lane ctx base pick hooks hookWrites work subscriptions propagation settledAt)

include lane

theorem Lane.continues {occurrence : Occurrence} {leave : Leave} {writes : List (String × Value)} {u v : State} (based : base ctx.program u)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) u) (stands : Laws.Step.ScopeStands u occurrence.scope)
    (leaves : Laws.Flow.LeavesFrom (base ctx.program) ctx.program u occurrence leave)
    (ran : Step.continueAfter hooks ctx occurrence leave writes u = .ok v) : Upkept ctx (fun _ => False) (Excused ctx) v :=
  continueAfter_upkept lane.pipeline lane.admits.edge (flow_carried lane.laws.flow) (lane.laws.instances lane.admits) (lane.implies _ _ based)
    (lane.unheld _ based) kept stands (leaves.mono fun _ held => lane.implies _ _ held) ran

/-- The unit of a queued completion, popped. -/
theorem Lane.completes {id : OccurrenceId} {leave : Leave} {outputs : Outputs} {rule : WriteRule} {unit : UnitKey} {p : State} (based : base ctx.program s)
    (is : p = { s with queuedSignals := s.queuedSignals.erase unit }) (poppedBase : base ctx.program p)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) p) (head : Signal.complete id leave outputs rule ∈ allSignals s)
    (bare : ∀ item ∈ itemList p.openItems, item.id.occurrence = id → withdrawal ctx item = none)
    (ran : Step.complete hooks ctx id leave outputs rule [] p = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have free := lane.phases.completeQueued _ _ _ _ _ _ based head
  refine complete_upkept lane.implies lane.phases lane.pipes lane.contract lane.pipeline lane.admits.edge lane.admits.plain kept poppedBase
    ?_ ?_ ?_ ?_ bare (.inl rfl) lane.continues ran
  · exact fun request queued => free.1 request (Laws.State.Queued.shrink (before := s) (after := p) (is ▸ allSignals_unqueue)
      (is ▸ fun _ inside => inside) queued)
  · subst is; exact free.2
  · subst is
    exact fun occurrence member named => ⟨s, based, fun _ _ kept => kept, fun _ kept => kept,
      .inl ⟨⟨occurrence, member, rfl, rfl, rfl, rfl⟩, fun selected same flow inside => .inr ⟨selected, _, _, inside, by rw [named, ← same]; exact head⟩⟩⟩
  · subst is; exact .inl ⟨s, based, ⟨_, _, _, head⟩, _, _, rfl⟩

/-- The unit of a queued occurrence, popped: a fresh one, on which nothing hangs. -/
theorem Lane.occurs {element : ElementId} {scope : ScopeOccurrenceId} {leave : Leave} {writes : List (String × Value)} {rule : WriteRule}
    {offers : List WriteEvent} {unit : UnitKey} {p : State} (based : base ctx.program s) (is : p = { s with queuedSignals := s.queuedSignals.erase unit })
    (poppedBase : base ctx.program p) (kept : Upkept ctx (fun _ => False) (Excused ctx) p) (drained : p.draft.offered = p.writes.length)
    (found : s.queuedSignals[unit]? = some (.occur element scope leave writes rule offers)) (stands : Laws.Step.ScopeStands p scope)
    (ran : Step.complete hooks ctx (p.reserve element scope).2.id leave (.values writes) rule offers (p.reserve element scope).1 = .ok t) :
    Upkept ctx (fun _ => False) (Excused ctx) t := by
  have facts := Proofs.State.stateFacts
  have head : Signal.occur element scope leave writes rule offers ∈ allSignals s := mem_allSignals_of found
  have taken : ∃ leave writes rule offers, Laws.State.Popped (base ctx.program) (.occur element scope leave writes rule offers) p :=
    ⟨_, _, _, _, s, unit, based, found, is⟩
  obtain ⟨reserved, free⟩ := lane.phases.reserve _ _ element scope poppedBase stands ⟨s, based, .inl ⟨_, _, _, _, _, head⟩⟩ taken
  obtain ⟨occurrences, elementIs, scopeIs, fresh, scopes, instances, flows⟩ := facts.reserve p element scope
  have formedP := lane.implies _ _ poppedBase
  have unissued := fresh (lane.phases.issuer _ _ poppedBase) stands.mem
  have untouched := reserve_untouched (ctx := ctx) p element scope
  have free_ : ∀ occurrence ∈ p.occurrences, occurrence.id ≠ (p.reserve element scope).2.id := fun occurrence old same =>
    unissued (same ▸ lane.phases.issued _ _ _ poppedBase old)
  refine complete_upkept lane.implies lane.phases lane.pipes lane.contract lane.pipeline lane.admits.edge lane.admits.plain
    (kept.requeued untouched.requeues untouched.items untouched.sorts) reserved free (fun occurrence member named staged => ?_) (fun occurrence member named => ?_)
    (.inr ⟨p, element, scope, poppedBase, stands, rfl, rfl, taken⟩) (fun item inside own => ?_) (.inr ⟨?_, fun item inside hangs => ?_⟩) lane.continues ran
  · rcases occurrences _ member with old | new
    · exact absurd named (free_ _ old)
    · obtain ⟨-, -, body, continues⟩ := staged
      rw [new, flows] at continues
      cases continues
  · rcases occurrences _ member with old | new
    · exact absurd named (free_ _ old)
    rw [new]
    refine ⟨s, based, fun _ _ kept => ?_, fun entry kept => ?_,
      .inr ⟨_, _, _, _, by rw [elementIs, scopeIs]; exact head, flows, fun selected same flow inside => .inr ⟨selected, same, inside⟩⟩⟩
    · rw [instances, is] at kept; exact kept
    · rw [scopes, is] at kept; exact kept
  · obtain ⟨occurrence, old, named, -⟩ := formedP.owned.itemOccurrences item (untouched.2 ▸ inside)
    exact absurd (named.trans own) (free_ _ old)
  · rw [untouched.1.writes, untouched.1.offered]
    exact List.drop_eq_nil_of_le (Nat.le_of_eq drained.symm)
  · obtain ⟨occurrence, old, named, -⟩ := formedP.owned.attachments item (untouched.2 ▸ inside) _ hangs
    exact free_ _ old named

/-- The unit of a queued raise, popped. -/
theorem Lane.raised {raised : Raised} {origin : Origin} {unit : UnitKey} {p r : State} {carried : Bool} (based : base ctx.program s)
    (is : p = { s with queuedSignals := s.queuedSignals.erase unit }) (poppedBase : base ctx.program p) (kept : Upkept ctx (fun _ => False) (Excused ctx) p)
    (drained : p.draft.offered = p.writes.length) (uncancelled : raised.isCancel = false) (bare : origin.offers = []) (found : s.queuedSignals[unit]? = some (.raise raised origin))
    (ran : hooks.raise ctx raised origin p = .ok (r, carried)) (wrote : t = r ∨ hooks.written ctx origin.offers r = .ok t) :
    Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨raisable, settledHost⟩ := lane.phases.raisable _ _ _ _ _ based found
  rw [← is] at raisable settledHost
  have after := lane.contract.raise _ _ _ _ _ _ poppedBase raisable settledHost ⟨s, unit, based, found, is⟩ ran
  rw [lane.signals.raise] at ran
  have formedP := lane.implies _ _ poppedBase
  have untouched := raise_untouched lane.raises lane.admits.named uncancelled
    ⟨fun id is => have settled := settledHost id is; endable_of formedP settled.1 settled.2.1,
      fun event id is => endable_of formedP ((raisable event).2.1 id is) fun o there same => (raisable event).2.2 o there (is.trans (congrArg some same.symm)),
      fun entry inside id is => endable_owner formedP inside is⟩ drained bare ran
  have keptR := kept.requeued untouched.requeues untouched.items untouched.sorts
  rcases wrote with rfl | wrote
  · exact keptR
  · rw [lane.signals.written] at wrote
    exact offerWrites_upkept lane.admits.edge keptR (lane.implies _ _ after) wrote

/-- **A queued signal's unit keeps every condition accurate, owed or excused**, whichever signal it is. -/
theorem Lane.signal {next : Signal} {unit : UnitKey} {p : State} (based : base ctx.program s) (settled : Settled ctx s) (still : s.draft.offered = s.writes.length) (sorted : Sorts ctx p)
    (fits : @Fits Waits.all ctx s next)
    (loaded : ∀ request, next = .begin request → request.writes = [] ∨ ((∀ signal ∈ allSignals t, signal ∈ allSignals p ∨ Shot signal) → Waits.carries))
    (standing : Standing ctx s)
    (issuer : s.issuing = unit) (picked : pick.TakesSignal s.queuedSignals unit next) (is : p = { s with queuedSignals := s.queuedSignals.erase unit })
    (ran : Step.dispatchSignal hooks ctx next p = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have formed := lane.implies _ _ based
  have bound : s.draft.offered ≤ s.writes.length := Nat.le_of_eq still
  have poppedBase : base ctx.program p := is ▸ lane.phases.unqueue _ _ _ issuer based
  have formedP := lane.implies _ _ poppedBase
  have found := picked.queued
  have head : next ∈ allSignals s := mem_allSignals_of found
  have popped : ∀ signal ∈ allSignals s, signal = next ∨ signal ∈ allSignals p := is ▸ popped_signals found
  have fewer : ∀ signal ∈ allSignals p, signal ∈ allSignals s := is ▸ allSignals_unqueue
  have items : p.openItems = s.openItems := by rw [is]
  have scopes : p.scopeMap = s.scopeMap := by rw [is]
  have owners : p.owners = s.owners := by rw [is]
  have variables : p.variables = s.variables := by rw [is]
  have clock : p.logicalTimeMs = s.logicalTimeMs := by rw [is]
  have slots : p.slots = s.slots := by rw [is]
  have standingOccurrences : p.occurrences = s.occurrences := by rw [is]
  have log : Logged s p := by rw [is]; exact ⟨rfl, rfl⟩
  have drained : p.draft.offered = p.writes.length := by rw [log.1, log.2]; exact still
  have quietly : (∀ key fired, next ≠ .fire key fired) → (∀ request, next ≠ .begin request) → Upkept ctx (fun _ => False) (Excused ctx) p :=
    fun firing begins => (show Settled ctx p from is ▸ settled.pops found firing begins).upkept (Nat.le_of_eq drained) sorted
  have begins : ∀ request, next = .begin request → ¬ Terminates ctx request.element ∧ (∀ id, request.reserved = some id → ¬ Terminates ctx id.element) ∧
      ∀ id, request.inner = some id → ¬ Terminates ctx id.element := @Sorted.begins Waits.all _ _ fits.1
  have early : ∀ request, next = .begin request → request.offers = [] ∧ (request.writes = [] ∨ Unheld ctx request.element ∧ request.reserved = none) := fun request same =>
    ⟨(@Sorted.early Waits.all _ _ fits.1 request same).1, (@Sorted.early Waits.all _ _ fits.1 request same).2.imp_right (·.2)⟩
  have bare : ∀ raised origin, next = .raise raised origin → origin.offers = [] := @Sorted.bare Waits.all _ _ fits.1
  have offered : ∀ scope writes writer, next = .write scope writes writer → writer.offered = true ∧ writer.transients = [] := @Sorted.offered Waits.all _ _ fits.1
  have firing : ∀ key fired, next = .fire key fired → (∃ write, fired = .condition write) ∨ ∃ firing, fired = .signal firing := @Sorted.firing Waits.all _ _ fits.1
  cases Laws.Step.dispatchSignal_ok ran with
  | onRaise ran wrote =>
    exact lane.raised based is poppedBase (quietly (fun _ _ is => by cases is) (fun _ is => by cases is)) drained (standing.uncancelled _ _ head) (bare _ _ rfl) found ran wrote
  | onBegin begun =>
    have admitted := lane.phases.admittedSignal _ _ _ _ based found
    rw [← is] at admitted
    refine begin_upkept lane.implies lane.phases lane.contract lane.pipeline lane.begins lane.admits lane.laws poppedBase
      (settled.begins bound sorted log items scopes owners variables clock popped) (by rw [is]; exact standing.held) admitted
      (.inr ⟨s, based, .inl ⟨unit, picked, is⟩, Laws.Step.dispatchBegin_stands ran⟩) (fun element names inScope => (standing.begins _ head element (by unfold BeginsElement at names ⊢; rwa [standingOccurrences] at names) inScope).same scopes owners)
      (begins _ rfl).2.2
      (fun element names terminates => absurd terminates (by
        rcases names with rfl | ⟨reserved, there, named, rfl⟩
        · exact (begins _ rfl).1
        · rw [← formedP.owned.occurrenceElements reserved there]; exact (begins _ rfl).2.1 _ named))
      (fun element names unstarted => ⟨drained, (early _ rfl).1, (loaded _ rfl).elim .inl fun free => (early _ rfl).2.imp_right fun held =>
        ⟨(by
          rcases names with rfl | ⟨reserved, there, named, rfl⟩
          · exact held.1
          · rw [held.2] at named; cases named), free⟩⟩) begun
  | onComplete ran =>
    exact lane.completes based is poppedBase (quietly (fun _ _ is => by cases is) (fun _ is => by cases is)) head (items ▸ (fits.2 _ (.inl ⟨_, _, _, rfl⟩)).2) ran
  | onWrite stands ran =>
    rw [lane.pipeline.write] at ran
    exact writeOutputs_upkept lane.admits.plain (offered _ _ _ rfl) (fun _ => stands) formedP (quietly (fun _ _ is => by cases is) (fun _ is => by cases is)) ran
  | onRemove stands ran =>
    rw [lane.signals.remove] at ran
    exact removeVariables_upkept lane.admits.plain formedP (quietly (fun _ _ is => by cases is) (fun _ is => by cases is)) ran
  | onOccur stands ran => exact lane.occurs based is poppedBase (quietly (fun _ _ is => by cases is) (fun _ is => by cases is)) drained found stands ran
  | onCancel => exact cancel_upkept (quietly (fun _ _ is => by cases is) (fun _ is => by cases is)) formedP (items ▸ (fits.2 _ (.inr rfl)).2)
  | onFire fired =>
    have hosts := hosts_of formed standing.owners lane.admits.unbound
    rcases fire_ran ran with ⟨item, stored, fires⟩ | ⟨gone, same⟩
    · rw [items] at stored
      obtain rfl := formed.distinct.items _ _ stored
      exact fireItem_upkept lane.admits.plain lane.signals.trigger lane.signals.flow lane.signals.activities lane.admits.unbound formed hosts (settled.but _ _) bound
        (mem_itemList.mpr ⟨_, stored⟩) sorted (.inr ⟨(firing _ _ rfl).elim (fun ⟨write, is⟩ => ⟨write, .inl is⟩) fun is => ⟨none, .inr is⟩, ⟨scopes.symm, owners.symm, variables.symm, clock.symm, log.1.symm, log.2.symm, fewer,
          by rw [items]; exact (Rekinds.refl s).items⟩, items, formedP, popped⟩) (lane.signals.valued (firing _ _ rfl)) fires
    · subst same
      refine Settled.upkept (fun item inside trigger condition => ?_) (Nat.le_of_eq drained) sorted
      rcases settled item (items ▸ inside) trigger condition with accurate | ⟨key, write, may, queued, f, withdraw, stored, withdraws, struck⟩ | ⟨at_, root, other, queued, lies⟩
      · exact .inl (accurate.reads scopes variables owners clock)
      · refine .inr (.inl ⟨key, write, may, (popped _ queued).resolve_left fun is => ?_, f, withdraw, items ▸ stored, withdraws, struck.congr scopes owners rfl rfl rfl⟩)
        cases is; rw [items, stored] at gone; cases gone
      · exact .inr (.inr ⟨at_, by rw [calledRoot_same scopes]; exact root, other, (popped _ queued).resolve_left nofun, lies⟩)
  | onEndInstance => exact endInstance_upkept formedP (Nat.le_of_eq drained) sorted
  | onCompensate _ _ => exact absurd head (standing.uncompensated _ _ _ _ _)
  | onCompensationReady _ _ => exact absurd head (standing.unready _ _ _)
  | onRelease ran =>
    refine releaseHeld_upkept lane.implies lane.phases lane.contract lane.pipeline lane.begins lane.admits lane.laws poppedBase (quietly (fun _ _ is => by cases is) (fun _ is => by cases is))
      drained (fun held there => sorted.silent _ held there)
      (fun host member inScope => (standing.released host (standingOccurrences ▸ member) inScope).same scopes owners) ran

end Lane

/-! ## The end of a unit -/

/-- What the end of a unit reads of the hooks beside `Lane`: no listener of an Activity's cancellation or of a process runs, since admission
refuses them, and the hooks keep the transitions and the issuer a body started from. -/
structure Concludes (hooks : Hooks) (hookWrites : Laws.Step.PipelineWrites) (ctx : Ctx) : Prop where
  /-- A cancelled Call's called root is copied back into the draft's removed frames, although no listener wrote it. -/
  uncalled : ∀ occurrence s t, hooks.cancelled ctx occurrence s = .ok t → ∃ frames, t = { s with draft := { s.draft with frames } }
  unheard : ∀ event root s t, hooks.processListen ctx event root s = .ok t → t = s
  framing : Laws.Step.Framing hooks hookWrites WellFormed

theorem Settled.same (settled : Settled ctx s) (items : t.openItems = s.openItems) (scopes : t.scopeMap = s.scopeMap) (owners : t.owners = s.owners)
    (variables : t.variables = s.variables) (clock : t.logicalTimeMs = s.logicalTimeMs) (queued : ∀ signal ∈ allSignals s, signal ∈ allSignals t) :
    Settled ctx t := fun item inside trigger condition => by
  rcases settled item (items ▸ inside) trigger condition with accurate | ⟨key, write, may, waits, f, withdraw, stored, withdraws, struck⟩ | waits
  · exact .inl (accurate.reads scopes variables owners clock)
  · exact .inr (.inl ⟨key, write, may, queued _ waits, f, withdraw, items ▸ stored, withdraws, struck.congr scopes owners rfl rfl rfl⟩)
  · exact .inr (.inr (waits.congr rfl rfl (fun root => by rw [calledRoot_same scopes]; exact root) fun _ => queued _))

/-- A list no longer than one it holds part of holds all of it. -/
theorem fewer_all {α : Type} {after before : List α} (fewer : Laws.State.Fewer after before) (long : before.length ≤ after.length) :
    ∀ x ∈ before, x ∈ after := by
  obtain ⟨kept, perm, sub⟩ := fewer
  have same := sub.eq_of_length_le (by rw [← perm.length_eq]; exact long)
  exact fun x inside => perm.mem_iff.mpr (same ▸ inside)

/-- A conclusion's notices change at most the draft's removed frames where no listener runs. -/
theorem Concludes.notified {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (ends : Concludes hooks hookWrites ctx) {start folded : State}
    (framed : Laws.Step.Framed WellFormed start ctx.program s) (notified : Laws.Step.Notified hooks ctx s folded) :
    Laws.Step.Framed WellFormed start ctx.program folded ∧ ∃ frames, folded = { s with draft := { s.draft with frames } } :=
  Laws.Step.notified_keeps (P := fun t => Laws.Step.Framed WellFormed start ctx.program t ∧ ∃ frames, t = { s with draft := { s.draft with frames } })
    (fun _ _ _ held ran => ⟨(ends.framing.contract _).cancelled _ _ _ _ held.1 ran, by
      obtain ⟨_, rfl⟩ := held.2
      obtain ⟨frames, rfl⟩ := ends.uncalled _ _ _ ran
      exact ⟨frames, rfl⟩⟩)
    (fun _ _ _ held ran => by rw [ends.unheard _ _ _ _ ran]; exact held) ⟨framed, _, rfl⟩ notified

/-- What stands between two units: every condition accurate or excused, every write offered and no batch running. -/
structure Rests (ctx : Ctx) (s : State) : Prop where
  settled : Settled ctx s
  drained : s.draft.offered = s.writes.length
  sorts : Sorts ctx s
  batches : s.batchSignals = [] ∧ s.batchTokens = [] ∧ s.batchIntents = []

/-- **A unit's end leaves every condition accurate or excused**: it offers every write no stage offered, so what an item was owed it reads. -/
theorem Concludes.settles {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (ends : Concludes hooks hookWrites ctx)
    (written : hooks.written = offerWrites) (edge : ctx.program.options.conditionalRetrigger = .edge) {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {mid after : State}
    (framed : Laws.Step.Framed WellFormed { s with issuing := unit, issueNext := 0 } ctx.program mid) (formed : WellFormed ctx.program s)
    (unrun : s.transitions.contains unit = false) (unseeded : unit ≠ .ofRoot .seed)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) mid) (ran : Step.conclude hooks ctx unit cause element owner mid = .ok after) : Rests ctx after := by
  obtain ⟨-, folded, wrote, grouped, notified, offers, rfl, -, -, signals, -⟩ :=
    Laws.Step.conclude_grows ends.framing framed formed.queues unrun unseeded ran
  obtain ⟨framed, frames, same⟩ := ends.notified framed notified
  replace kept : Upkept ctx (fun _ => False) (Excused ctx) folded :=
    same ▸ kept.same ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl mid).items⟩, .same rfl rfl rfl rfl⟩ rfl
  obtain ⟨offered, offering, rfl⟩ := offers
  have fresh : folded.transitions.contains unit = false := by rw [framed.2.1.1]; exact unrun
  have formedJ := ends.framing.phases.journal _ folded unit (folded.draft.transition cause element owner) framed.1
    (Laws.State.getElem?_of_contains fresh) (Laws.State.transition_started ..) (Laws.State.transition_ended ..)
  rw [written] at offering
  have settled : Settled ctx offered ∧ offered.draft.offered = offered.writes.length ∧ Sorts ctx offered := by
    have moves : Rekinds { folded with transitions := folded.transitions.insert unit (folded.draft.transition cause element owner), offerRounds := folded.offerCounted unit, draft := {}, writes := [] } offered := by
      have ran := offering
      unfold offerWrites at ran
      obtain ⟨⟨_, _⟩, beside, ran⟩ := Laws.ok_bind ran
      cases ran
      exact (offerBeside_settles edge (skip := fun _ => false) (fun _ _ => rfl) _ formedJ beside).2.1
    have sortsJ : Sorts ctx { folded with transitions := folded.transitions.insert unit (folded.draft.transition cause element owner), offerRounds := folded.offerCounted unit, draft := {}, writes := [] } :=
      kept.sorts.same rfl rfl rfl rfl
    refine ⟨(written_settles (journalled := { folded with transitions := folded.transitions.insert unit (folded.draft.transition cause element owner), offerRounds := folded.offerCounted unit, draft := {}, writes := [] })
      edge kept ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ rfl formedJ offering (fun item kind doom => Excused.moved moves.toRequeues
      (doom.imp (fun ⟨key, write, may, waits, f, withdraw, stored, withdraws, struck⟩ => ⟨key, write, may, waits, f, withdraw, stored, withdraws, struck.congr rfl rfl rfl rfl rfl⟩)
        fun waits => waits.congr rfl rfl (fun root => by rw [calledRoot_same rfl]; exact root) fun _ => id) kind)).2, by rw [moves.offered, moves.writes]; rfl,
      sortsJ.rekinds moves⟩
  have queued : Settled ctx (Step.queueReleases ctx folded.writes offered) := by
    rw [Laws.Step.queueReleases_eq]
    exact settled.1.same rfl rfl rfl rfl rfl fun signal inside => by
      rw [allSignals_append]; exact List.mem_append_left _ inside
  have sorted : Sorts ctx ((Step.queueReleases ctx folded.writes offered).queueBatch unit grouped) := by
    have among : ∀ {α : Type} {after before : List α}, Laws.State.Fewer after before → ∀ x ∈ after, x ∈ before := fun ⟨_, perm, sub⟩ x inside => sub.subset (perm.mem_iff.mp inside)
    refine Shrinks.sorts (s := Step.queueReleases ctx folded.writes offered) ⟨among (Laws.State.allSignals_queueBatch _ unit grouped), among (Laws.State.allQueuedTokens_queueBatch _ unit grouped),
      by rw [Laws.State.queueBatch_grouped_eq], by rw [Laws.State.queueBatch_grouped_eq]; exact fun _ inside => inside,
      by rw [Laws.State.queueBatch_grouped_eq]; exact .of rfl, by rw [Laws.State.queueBatch_grouped_eq]⟩ ?_
    exact Laws.Step.queueReleases_induction (Sorts ctx) (fun _ _ held => held.signal (.plain trivial)) ctx folded.writes offered settled.2.2
  have empty := (Laws.State.queueBatch_unbatched (Step.queueReleases ctx folded.writes offered) unit grouped).1
  have long : (allSignals (Step.queueReleases ctx folded.writes offered)).length ≤ (allSignals ((Step.queueReleases ctx folded.writes offered).queueBatch unit grouped)).length := by
    rw [allSignals, allSignals, List.length_append, List.length_append, empty, List.length_nil, List.length_map, List.length_map,
      Std.ExtTreeMap.length_toList, Std.ExtTreeMap.length_toList]
    exact Nat.le_of_eq signals.symm
  have all := fewer_all (Laws.State.allSignals_queueBatch _ unit grouped) long
  refine ⟨(queued.same (t := (Step.queueReleases ctx folded.writes offered).queueBatch unit grouped) ?_ ?_ ?_ ?_ ?_ all).same rfl rfl rfl rfl rfl fun _ inside => inside,
    ?_, sorted.same rfl rfl rfl rfl, Laws.State.queueBatch_unbatched (Step.queueReleases ctx folded.writes offered) unit grouped⟩
  case refine_6 =>
    show ((Step.queueReleases ctx folded.writes offered).queueBatch unit grouped).draft.offered = ((Step.queueReleases ctx folded.writes offered).queueBatch unit grouped).writes.length
    rw [Laws.State.queueBatch_grouped_eq, Laws.Step.queueReleases_eq]
    exact settled.2.1
  all_goals rw [Laws.State.queueBatch_grouped_eq]

section Unit

variable {base : Program → State → Prop} {pick : Laws.Step.Pick} {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}
  {work : Feature.Work.WorkHooks} {subscriptions : SubscriptionsHooks} {propagation : Feature.Propagation.PropagationHooks}
  {settledAt : State → OccurrenceId → Prop} (lane : Lane ctx base pick hooks hookWrites work subscriptions propagation settledAt)

include lane

/-- **The sole completion a unit queued, run within it** (`Step.absorb`). -/
theorem Lane.absorbs {before : Nat} {u v : State} (based : base ctx.program u) (kept : Upkept ctx (fun _ => False) (Excused ctx) u)
    (ran : Step.absorb hooks ctx before u = .ok v) : Upkept ctx (fun _ => False) (Excused ctx) v := by
  rcases Laws.Step.absorb_ok ran with rfl | ⟨id, leave, writes, rule, sole, completed⟩
  · exact kept
  have head : Signal.complete id leave writes rule ∈ allSignals u :=
    List.mem_append_right _ (List.mem_of_mem_drop (i := before) (sole ▸ List.mem_singleton_self _))
  have fewer := Laws.State.allSignals_batch (s := u) (List.take_sublist before u.batchSignals)
  have still : ∀ signal ∈ allSignals u, signal = .complete id leave writes rule ∨ signal ∈ allSignals { u with batchSignals := u.batchSignals.take before } := by
    intro signal inside
    rcases List.mem_append.mp inside with keyed | batch
    · exact .inr (List.mem_append_left _ keyed)
    · rw [← List.take_append_drop before u.batchSignals, sole] at batch
      rcases List.mem_append.mp batch with early | late
      · exact .inr (List.mem_append_right _ early)
      · exact .inl (List.mem_singleton.mp late)
  have dropped : Upkept ctx (fun _ => False) (Excused ctx) { u with batchSignals := u.batchSignals.take before } := by
    refine ⟨kept.1, fun item inside trigger condition => ?_, kept.sorts.taken fewer (fun _ inside => inside) rfl fun _ inside => inside⟩
    rcases kept.2 item inside trigger condition with accurate | ⟨write, waits, to⟩ | awaited | ⟨key, write, may, queued, f, withdraw, stored, withdraws, struck⟩ | ⟨at_, root, other, queued, lies⟩
    · exact .inl (accurate.reads rfl rfl rfl rfl)
    · exact .inr (.inl ⟨write, waits, to.1, (offer_congr (s := u) (t := { u with batchSignals := u.batchSignals.take before }) rfl rfl write item).trans to.2⟩)
    · cases awaited
    · exact .inr (.inr (.inr (.inl ⟨key, write, may, (still _ queued).resolve_left nofun, f, withdraw, stored, withdraws, struck.congr rfl rfl rfl rfl rfl⟩)))
    · exact .inr (.inr (.inr (.inr ⟨at_, by rw [calledRoot_same rfl]; exact root, other, (still _ queued).resolve_left nofun, lies⟩)))
  have free := lane.phases.completeQueued _ _ _ _ _ _ based head
  refine complete_upkept lane.implies lane.phases lane.pipes lane.contract lane.pipeline lane.admits.edge lane.admits.plain dropped
    (lane.phases.dequeue _ _ _ based (Laws.Step.unqueues_take sole)) ?_ free.2 ?_ (.inl ⟨u, based, ⟨_, _, _, head⟩, _, _, rfl⟩) ((kept.sorts.signals _ head).2 _ (.inl ⟨_, _, _, rfl⟩)).2
    (.inl rfl) lane.continues completed
  · exact fun request queued => free.1 request (Laws.State.Queued.shrink (before := u) (after := { u with batchSignals := u.batchSignals.take before }) fewer
      (fun _ inside => inside) queued)
  · exact fun occurrence member named => ⟨u, based, fun _ _ kept => kept, fun _ kept => kept,
      .inl ⟨⟨occurrence, member, rfl, rfl, rfl, rfl⟩, fun selected same flow inside => .inr ⟨selected, _, _, inside, by rw [named, ← same]; exact head⟩⟩⟩

/-- **One micro-step, whatever its body**: where the body keeps `base`, the conditions and the frame of a state `b`
with the same journal (`b` still queues what the unit took), its end leaves every condition accurate or
excused. -/
theorem Lane.unit (ends : Concludes hooks hookWrites ctx)
    {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {body : State → Outcome} {after : State}
    {b : State} (formed : WellFormed ctx.program b) (journal : b.transitions = s.transitions)
    (byBody : ∀ next, body { s with issuing := unit, issueNext := 0 } = .ok next → base ctx.program next ∧
      Laws.Step.Framed WellFormed { b with issuing := unit, issueNext := 0 } ctx.program next ∧ Upkept ctx (fun _ => False) (Excused ctx) next)
    (ran : Step.microStep hooks ctx unit cause element owner body s = .ok after) : Rests ctx after := by
  obtain ⟨unrun, unseeded, next, mid, ran, absorbed, concluded⟩ := Laws.Step.microStep_ok ran
  obtain ⟨based, framed, kept⟩ := byBody _ ran
  exact ends.settles lane.signals.written lane.admits.edge
    (Laws.Step.absorb_keeps (ends.framing.body _) (ends.framing.pipeline _) framed absorbed) formed (journal ▸ unrun) unseeded
    (lane.absorbs based kept absorbed) concluded

end Unit

/-! ## The units that are no signal -/

/-- What the units that are no signal read beside `Lane`: the hooks of an idle scope occurrence, that no flow and no called process has a
listener, and that no flow targets a start Event (`Kernel.Admission.Flow`). -/
structure Idles (ctx : Ctx) (hooks : Hooks) (work : Feature.Work.WorkHooks) : Prop where
  scope : hooks.completeScope = Feature.Scopes.completeScope
  call : hooks.completeCall = Feature.Work.completeCall work Feature.Data.writeOutputs
  body : hooks.completeBody = Feature.MultiInstance.completeBody
  unlistened : ∀ process ∈ ctx.program.processes, ∀ event root s t, work.calledListen ctx process event root s = .ok t → t = s
  untaken : ∀ flow scope source s taken listened, hooks.take ctx flow scope source s = .ok (taken, listened) → taken = s ∧ listened = .silent

/-- An Activity's own completion writes owe every condition that reads them. -/
theorem completionLocals_upkept (plain : NamesDecide ctx) {inLoop : Bool} {place : Feature.Work.LocalPlace} {source : WriteSource}
    {scope : ScopeOccurrenceId} {locals : List (String × Value)} (formed : WellFormed ctx.program s) (kept : Upkept ctx (fun _ => False) (Excused ctx) s)
    (ran : Feature.Work.completionLocals Feature.Data.writeOutputs ctx inLoop place source scope locals s = .ok t) :
    Upkept ctx (fun _ => False) (Excused ctx) t := by
  unfold Feature.Work.completionLocals at ran
  split at ran
  · unfold Feature.Work.localWrites at ran
    simp only [bind, Except.bind] at ran
    repeat' split at ran
    all_goals first
      | (cases ran; done)
      | (cases ran; exact kept)
      | (cases ran; exact kept.signal (.write ⟨rfl, rfl⟩))
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals first
    | (cases ran; done)
    | (cases ran; exact kept)
    | exact writeOutputs_upkept plain ⟨rfl, rfl⟩ (fun _ => Laws.State.mem_of_stands ‹_›) formed kept ran

/-- What may end may still end behind an Activity's own completion writes. -/
theorem completionLocals_ends {inLoop : Bool} {place : Feature.Work.LocalPlace} {source : WriteSource}
    {scope : ScopeOccurrenceId} {locals : List (String × Value)} {id : OccurrenceId} (may : Endable ctx s id)
    (ran : Feature.Work.completionLocals Feature.Data.writeOutputs ctx inLoop place source scope locals s = .ok t) : Endable ctx t id := by
  unfold Feature.Work.completionLocals at ran
  split at ran
  · unfold Feature.Work.localWrites at ran
    simp only [bind, Except.bind] at ran
    repeat' split at ran
    all_goals first
      | (cases ran; done)
      | (cases ran; exact may)
      | (cases ran; exact may.signal _)
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals first
    | (cases ran; done)
    | (cases ran; exact may)
    | exact (writeOutputs_shrinks ran).ends may

section Unit

variable {base : Program → State → Prop} {pick : Laws.Step.Pick} {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}
  {work : Feature.Work.WorkHooks} {subscriptions : SubscriptionsHooks} {propagation : Feature.Propagation.PropagationHooks}
  {settledAt : State → OccurrenceId → Prop} (lane : Lane ctx base pick hooks hookWrites work subscriptions propagation settledAt)
  (idles : Idles ctx hooks work)

include lane idles

/-- **An idle scope occurrence's unit**: a Scope's end, a Call's return or a loop body's end. -/
theorem Lane.idle {scope : ScopeOccurrence} (based : base ctx.program s) (kept : Upkept ctx (fun _ => False) (Excused ctx) s)
    (member : scope ∈ s.scopes) (ran : Step.completeIdleScope hooks ctx scope s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have formed := lane.implies _ _ based
  obtain ⟨_, occurrence, link, found, completed⟩ := Laws.Step.completeIdleScope_ok ran
  obtain ⟨owned, named⟩ := Proofs.State.stateFacts.found _ _ _ found
  rw [← named] at link
  have may : Endable ctx s occurrence.id := endable_owner formed member link
  rcases completed with ⟨_, _, ran⟩ | ⟨_, _, ran⟩ | ⟨_, _, _, ran⟩
  · have after := lane.implies _ _ (lane.contract.completeScope _ _ _ _ _ _ _ based member owned link ran)
    rw [idles.scope] at ran
    exact (completeScope_carried ⟨formed, kept⟩ may after ran).2
  · rw [idles.call] at ran
    unfold Feature.Work.completeCall at ran
    split at ran
    · unfold Feature.Work.Call.returnFromCall at ran
      obtain ⟨process, called, listening⟩ := Laws.ok_bind ran
      obtain ⟨heard, listened, copying⟩ := Laws.ok_bind listening
      rw [idles.unlistened _ (Laws.Work.calledProcess_mem called) _ _ _ _ listened] at copying
      obtain ⟨_, -, writing⟩ := Laws.ok_bind copying
      split at writing
      case h_2 => cases writing
      obtain ⟨first, made, localizing⟩ := Laws.ok_bind writing
      obtain ⟨passed, wrote, completing⟩ := Laws.ok_bind localizing
      cases completing
      have firstKept : WellFormed ctx.program first ∧ Upkept ctx (fun _ => False) (Excused ctx) first ∧ Endable ctx first occurrence.id := by
        split at made
        · cases made; exact ⟨formed, kept, may⟩
        · split at made
          · exact ⟨(Laws.Data.writeOutputs_keeps (Proofs.Step.dataOps Proofs.State.operations Proofs.State.stateFacts ctx.program) formed (fun same => by cases same) made).1,
              writeOutputs_upkept lane.admits.plain ⟨rfl, rfl⟩ (fun same => by cases same) formed kept made,
              (writeOutputs_shrinks made).ends may⟩
          · cases made; exact ⟨lane.laws.work.write _ _ _ _ formed, kept.signal (.write ⟨rfl, rfl⟩), may.signal _⟩
      exact (completionLocals_upkept lane.admits.plain firstKept.1 firstKept.2.1 wrote).signal (.complete (completionLocals_ends firstKept.2.2 wrote))
    all_goals cases ran
  · rw [idles.body] at ran
    exact (Proofs.MultiInstance.completeBody_keeps (lane.laws.instances lane.admits) ⟨formed, kept⟩ ran).2

omit idles in
/-- **An offered join's unit.** -/
theorem Lane.offers {waiting : Parked} {slot : List Parked} {gateway : ElementId} {scope : ScopeOccurrenceId} {named : OccurrenceId} {unit : UnitKey}
    (listed : ∀ w ∈ slot, w ∈ s.slots.parked) (based : base ctx.program { s with issuing := unit, issueNext := 0 })
    (kept : Upkept ctx (fun _ => False) (Excused ctx) { s with issuing := unit, issueNext := 0 })
    (ran : Step.offerParked hooks ctx s waiting slot = .ok (some (gateway, scope, named, t)))
    (keyed : UnitKey.offerUnit? named (Step.offerRound s named) = some unit) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨_, occurrence, _, _, ⟨waiting, parked, named, element, targeted, isGateway⟩, found, rfl, offerUnit, keyedOffer, offering⟩ :=
    Laws.Step.offerParked_ok listed ran
  obtain rfl : offerUnit = unit := Option.some.inj (keyedOffer.symm.trans keyed)
  obtain ⟨member, same⟩ := Proofs.State.stateFacts.found _ _ _ found
  rw [lane.begins.arriveGateway] at offering
  exact (Laws.Flow.arriveGateway_keeps (join_carried lane.laws.join lane.laws.ends) ⟨lane.implies _ _ based, kept⟩ member
    (lane.phases.parkedBegun _ _ _ _ based parked member (same.trans named.symm))
    ⟨element, isGateway, .inr ⟨waiting, parked, named.trans same.symm, targeted⟩⟩ offering).2

/-- **A flow token's unit**: its target's job, or its target's begin. A token moves only where no signal is queued. -/
theorem Lane.arrives {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} (based : base ctx.program s)
    (settled : Settled ctx s) (still : s.draft.offered = s.writes.length) (sorts : Sorts ctx s)
    (sole : ∀ target, ctx.program.target? flow = some target → ScopeAlone ctx s target scope) (held : Laws.State.HeldBegun s) (quiet : allSignals s = [])
    (present : Laws.Step.TakenFlow (base ctx.program) ctx.program flow scope source s) (ran : Step.arrive hooks ctx flow scope source s = .ok t) :
    Upkept ctx (fun _ => False) (Excused ctx) t := by
  have bound : s.draft.offered ≤ s.writes.length := Nat.le_of_eq still
  obtain ⟨target, ends, taken, goes, ⟨stands, took⟩, rest⟩ := Laws.Step.arrive_ok ran
  obtain ⟨rfl, rfl⟩ : taken = s ∧ goes = true := by
    rcases took with ⟨raised, -⟩ | ⟨silent, went⟩ | ⟨heard, _, _, listening, -⟩
    · cases (idles.untaken _ _ _ _ _ _ raised).2
    · exact ⟨(idles.untaken _ _ _ _ _ _ silent).1, went⟩
    · cases (idles.untaken _ _ _ _ _ _ listening).2
  rcases rest with ⟨off, -⟩ | ⟨-, ⟨marked, stands, opened⟩ | ⟨_, begun⟩⟩
  · cases off
  · rw [lane.begins.standBefore] at opened
    exact (standBefore_carried lane.laws.flow ⟨lane.implies _ _ based, settled.upkept bound sorts⟩ stands
      (fun _ same => by cases same; exact ends) (lane.admits.unmarked _ marked) opened).2
  · exact begin_upkept lane.implies lane.phases lane.contract lane.pipeline lane.begins lane.admits lane.laws based
      ⟨bound, fun item inside trigger condition => (settled item inside trigger condition).imp_right .inr, sorts⟩ held Laws.Step.admitted_fresh
      (.inl ⟨rfl, rfl, .inl ⟨flow, source, ⟨ends, rfl⟩, present⟩⟩)
      (fun element names => by
        rcases names with rfl | ⟨_, _, reserved, _⟩
        · exact sole _ ends
        · cases reserved) nofun (fun _ _ _ => quiet) (fun _ _ _ => ⟨still, rfl, .inl rfl⟩) begun

end Unit

theorem Standing.enters (standing : Standing ctx s) (unit : UnitKey) (next : Nat) : Standing ctx { s with issuing := unit, issueNext := next } where
  owners := standing.owners
  begins := standing.begins
  taken := standing.taken
  released := standing.released
  once := standing.once
  held := standing.held
  uncancelled := standing.uncancelled
  uncompensated := standing.uncompensated
  unready := standing.unready

section Step

variable {base : Program → State → Prop} {pick : Laws.Step.Pick} {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}
  {work : Feature.Work.WorkHooks} {subscriptions : SubscriptionsHooks} {propagation : Feature.Propagation.PropagationHooks}
  {settledAt : State → OccurrenceId → Prop} (lane : Lane ctx base pick hooks hookWrites work subscriptions propagation settledAt)
  (idles : Idles ctx hooks work) (ends : Concludes hooks hookWrites ctx) (pipeline : Laws.Step.PipelineKeeps hooks base)

include lane idles ends pipeline

/-- **One step of the closure, whichever unit it runs, takes a settled state to a settled one.** `standing` are the facts of
reached states the README lists. -/
theorem Lane.step (closing : Laws.Step.ClosurePhases base)
    {unit : UnitKey} {after : State} (based : base ctx.program s) (between : Laws.Step.Between s) (rests : Rests ctx s) (standing : Standing ctx s)
    (ready : Waits.loads → Waits.carries)
    (step : Laws.Step.FireStep pick hooks ctx unit s after) : Rests ctx after := by
  obtain ⟨settled, drained, sorts, batches⟩ := rests
  have formed := lane.implies _ _ based
  have facts := Proofs.State.stateFacts
  have enters : s.transitions.contains unit = false → unit ≠ .ofRoot .seed → base ctx.program { s with issuing := unit, issueNext := 0 } ∧
      Laws.Step.Framed WellFormed { s with issuing := unit, issueNext := 0 } ctx.program { s with issuing := unit, issueNext := 0 } := fun unrun unseeded =>
    ⟨closing.enterUnit _ _ _ based unrun unseeded between, ends.framing.phases.enterUnit _ _ _ formed unrun unseeded between, ⟨rfl, rfl⟩,
      .refl _, .refl _, .refl _⟩
  have settledE : Settled ctx { s with issuing := unit, issueNext := 0 } := settled.same rfl rfl rfl rfl rfl fun _ inside => inside
  have sortsE : Sorts ctx { s with issuing := unit, issueNext := 0 } := sorts.same rfl rfl rfl rfl
  have standingE := standing.enters unit 0
  have bound : s.draft.offered ≤ s.writes.length := Nat.le_of_eq drained
  have kept : Upkept ctx (fun _ => False) (Excused ctx) { s with issuing := unit, issueNext := 0 } := settledE.upkept bound sortsE
  cases step with
  | signal picked ran =>
    have opened := Laws.Step.microStep_ok ran
    obtain ⟨holds, framed⟩ := enters opened.1 opened.2.1
    exact lane.unit (s := { s with queuedSignals := s.queuedSignals.erase unit }) ends formed rfl (fun _ dispatched =>
      ⟨Laws.Step.signal_keeps lane.contract lane.phases facts pipeline holds rfl picked dispatched,
        Laws.Step.signal_keeps (pick := .free) (ends.framing.contract _) (ends.framing.body _) facts (ends.framing.pipeline _) framed rfl picked.queued dispatched,
        lane.signal holds settledE drained (sortsE.taken (allSignals_unqueue (s := { s with issuing := unit, issueNext := 0 })) (fun _ inside => inside) rfl (fun _ inside => inside) (.of rfl) rfl)
          (Fits.mode (two := Waits.all) (fun _ => trivial) (sortsE.signals _ (mem_allSignals_of picked.queued)))
          (fun request same => ((sortsE.signals _ (mem_allSignals_of picked.queued)).1.early request same).2.imp_right fun loaded _ => ready loaded.1)
          standingE rfl picked rfl dispatched⟩) ran
  | token quiet picked ran =>
    rename_i token
    have taken : Laws.Step.TokenTaken pick ctx.program { s with issuing := unit, issueNext := 0 } token
        { (s.takeToken unit) with issuing := unit, issueNext := 0 } :=
      ⟨quiet, unit, picked, by rw [Laws.State.takeToken_eq, Laws.State.takeToken_eq] <;> simp only [Laws.State.reachReported_def]⟩
    cases token with
    | deferred scope action =>
      obtain ⟨_, _, ran⟩ := (Laws.Step.microStep_ok (Laws.Step.moveToken_deferred ran)).2.2
      exact absurd ran.1 Laws.Step.runDeferred_refused
    | begin request => exact absurd rfl (sorts.undeferred _ (List.mem_append_left _ (mem_values.mpr ⟨_, picked.queued⟩)) request)
    | flow flow scope source =>
      have moved := Laws.Step.moveToken_flow ran
      have transitions : s.transitions = (s.takeToken unit).transitions := by rw [Laws.State.takeToken_eq]
      obtain ⟨holds, framed⟩ := enters (transitions ▸ (Laws.Step.microStep_ok moved).1) (Laws.Step.microStep_ok moved).2.1
      have none_ : allSignals s = [] := by simp only [allSignals, Laws.Step.firstBreadth_eq_none.mp quiet, batches.1, List.map_nil, List.append_nil]
      obtain ⟨p, is⟩ : ∃ p, p = { (s.takeToken unit) with issuing := unit, issueNext := 0 } := ⟨_, rfl⟩
      have popped : ∀ {inv : State → Prop}, inv (State.takeToken { s with issuing := unit, issueNext := 0 } unit) → inv p := fun held => by
        rw [is]; exact Laws.State.takeToken_issuing s unit unit 0 ▸ held
      obtain ⟨items, scopes, owners, variables, clock, writes, offered, empty⟩ : p.openItems = s.openItems ∧ p.scopeMap = s.scopeMap ∧ p.owners = s.owners ∧
          p.variables = s.variables ∧ p.logicalTimeMs = s.logicalTimeMs ∧ p.writes = s.writes ∧ p.draft.offered = s.draft.offered ∧ allSignals p = allSignals s := by
        rw [is, Laws.State.takeToken_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have issued : p.issued = s.issued := by rw [is, Laws.State.takeToken_eq]
      have tokens : ∀ token ∈ allQueuedTokens p, token ∈ allQueuedTokens s := fun token inside => by
        rw [is, Laws.State.takeToken_eq] at inside
        rcases List.mem_append.mp inside with keyed | batch
        · obtain ⟨key, at_⟩ := mem_values.mp keyed
          rw [Std.ExtTreeMap.getElem?_erase] at at_
          split at at_
          · cases at_
          · exact List.mem_append_left _ (mem_values.mpr ⟨key, at_⟩)
        · exact List.mem_append_right _ batch
      rw [← is] at taken
      refine lane.unit ends formed transitions (fun _ arrived => ?_) moved
      rw [← is] at arrived
      have holdsP : base ctx.program p := popped (inv := base ctx.program) (lane.phases.untoken _ _ _ rfl holds)
      have framedP := popped (inv := Laws.Step.Framed WellFormed { s with issuing := unit, issueNext := 0 } ctx.program) ((ends.framing.body _).untoken _ _ _ rfl framed)
      have present : Laws.Step.TakenFlow (base ctx.program) ctx.program flow scope source p := ⟨_, _, holds, taken.free, rfl, rfl⟩
      exact ⟨Laws.Step.arrive_keeps lane.contract lane.phases facts holdsP present arrived,
        Laws.Step.arrive_keeps (ends.framing.contract _) (ends.framing.body _) facts framedP ⟨_, _, framed, taken.free, rfl, rfl⟩ arrived,
        lane.arrives idles holdsP (settled.same items scopes owners variables clock (by rw [empty]; exact fun _ inside => inside))
          (by rw [writes, offered]; exact drained)
          (sorts.taken (by rw [empty]; exact fun _ inside => inside) tokens issued (by rw [items]; exact fun _ inside => inside)
            (by rw [is, Laws.State.takeToken_eq]; exact .of rfl) (by rw [is, Laws.State.takeToken_eq])) (fun target ends inScope => (standing.taken _ _ _ (List.mem_append_left _ (mem_values.mpr ⟨_, picked.queued⟩)) target ends inScope).same scopes owners)
          (by rw [is, Laws.State.takeToken_eq]; exact standing.held) (empty.trans none_) present arrived⟩
  | idle member _ ran =>
    have opened := Laws.Step.microStep_ok ran
    obtain ⟨holds, framed⟩ := enters opened.1 opened.2.1
    exact lane.unit ends formed rfl (fun _ completed =>
      ⟨Laws.Step.completeIdleScope_keeps lane.contract facts holds member completed,
        Laws.Step.completeIdleScope_keeps (ends.framing.contract _) facts framed member completed, lane.idle idles holds kept member completed⟩) ran
  | offer listed offered keyed ran =>
    have opened := Laws.Step.microStep_ok ran
    obtain ⟨holds, framed⟩ := enters opened.1 opened.2.1
    exact lane.unit ends formed rfl (fun _ made => by
      simp only [Except.ok.injEq] at made
      subst made
      exact ⟨Laws.Step.offer_keeps lane.contract lane.phases facts listed holds offered keyed,
        Laws.Step.offer_keeps (ends.framing.contract _) (ends.framing.body _) facts listed framed offered keyed,
        lane.offers listed holds kept offered keyed⟩) ran
  | finish ran =>
    have opened := Laws.Step.microStep_ok ran
    obtain ⟨holds, framed⟩ := enters opened.1 opened.2.1
    exact lane.unit ends formed rfl (fun _ ended => by
      simp only [Except.ok.injEq] at ended
      subst ended
      exact ⟨lane.phases.endInstance _ _ _ _ _ holds (by simp [Laws.State.completed_ne_failed]),
        (ends.framing.body _).endInstance _ _ _ _ _ framed (by simp [Laws.State.completed_ne_failed]), endInstance_upkept (lane.implies _ _ holds) bound sortsE⟩) ran

end Step

/-! ## The inputs -/

/-- What the input transitions read: their hooks, and what the admission of `orderInvariant` says of the profile
(`Kernel.Admission.Profile.orderClasses`) and of the work an effect result completes (`Kernel.Admission.Work`). -/
structure Inputs (ctx : Ctx) (hooks : Hooks) : Prop where
  user : hooks.completeUserTask = Feature.Work.completeUserTask Feature.Data.writeOutputs
  update : hooks.updateUserTask = Feature.Work.updateUserTask
  effect : hooks.effectResult = Feature.Work.effectResult Feature.Data.applyOpsAt Feature.Data.writeOutputs
  retry : hooks.retryIncident = Feature.Work.retryIncident
  retries : hooks.setJobRetries = Feature.Subscriptions.setJobRetries
  cancel : hooks.cancelIncidentProcess = Feature.Work.cancelIncidentProcess
  localValues : ctx.program.options.localValues = .outputSet
  submission : ctx.program.options.submission = .outputSet
  failure : ctx.program.options.technicalFailure = .hostFailure
  unmapped : ctx.program.options.errorPathOutputs = .none
  /-- No Script Task is admitted (`work.script`). -/
  unscripted : ∀ id header payload, (ctx.program.element? id).bind (·.activity?) = some (header, payload) →
    payload.work.reader?.any Sum.isLeft = false
  /-- No error definition of an external task has an expression (`work.service.externalErrorDefinition.expression`). -/
  undefined : ∀ id header payload, (ctx.program.element? id).bind (·.activity?) = some (header, payload) →
    ∀ declared, payload.work.service?.bind (·.declared) = some declared → ∀ definition ∈ declared.errorDefinitions, definition.expression = none
  /-- An admitted condition is a Simple Boolean, which reads variables alone (`event.condition.foreign`). -/
  delivered : hooks.delivered = Feature.Subscriptions.delivered
  /-- A Message delivers no variables but its payload's (`DeliveryVariables.mappedOnly`). -/
  mapped : ctx.program.options.deliveryVariables = .mappedOnly
  /-- An Event Sub-Process whose start maps a payload is never held (`Laws.AdmissionRegistry.heldSilent_of_admit`). -/
  unheld : ∀ element header payload, (ctx.program.element? element).bind (·.scope?) = some (header, payload) → ∀ subscription interrupting,
    ctx.eventStart payload = some (subscription, interrupting) → subscription.outputs ≠ [] → Unheld ctx element
  timeless : ∀ element trigger, conditionOf? ctx element = some trigger → ∀ (context : EvalContext) atMs,
    ctx.evaluate { context with nowMs := atMs } trigger.condition = ctx.evaluate context trigger.condition

/-- **Moving the clock changes no condition.** -/
theorem Inputs.clocked {hooks : Hooks} (inputs : Inputs ctx hooks) (settled : Settled ctx s) (atMs : Nat) :
    Settled ctx { s with logicalTimeMs := atMs } := fun item inside trigger condition => by
  rcases settled item inside trigger condition with (other | ⟨detail, value, has, last, reads⟩) | ⟨key, write, may, waits, f, withdraw, stored, withdraws, struck⟩ | waits
  · exact .inl (.inl other)
  · refine .inl (.inr ⟨detail, value, has, last, ?_⟩)
    rw [← reads]
    unfold predicateHolds State.evalContext
    rw [visible_congr (s := s) (t := { s with logicalTimeMs := atMs }) rfl rfl,
      show homeScope { s with logicalTimeMs := atMs } item = homeScope s item from rfl]
    rw [← inputs.timeless _ _ condition { variables := s.visible ctx.program (homeScope s item), nowMs := s.logicalTimeMs, bounds := ctx.program.options.bounds } atMs]
  · exact .inr (.inl ⟨key, write, may, waits, f, withdraw, stored, withdraws, struck.congr rfl rfl rfl rfl rfl⟩)
  · exact .inr (.inr (waits.congr rfl rfl (fun root => by rw [calledRoot_same rfl]; exact root) fun _ => id))

/-- Where no definition has an expression, a worker's report defines no Error. -/
theorem definedError_none {context : EvalContext} {lenient : Bool} : ∀ definitions : List ExternalErrorDefinition,
    (∀ definition ∈ definitions, definition.expression = none) → Feature.Work.definedError ctx context lenient definitions = .ok none
  | [], _ => by simp only [Feature.Work.definedError]
  | definition :: rest, none_ => by
    unfold Feature.Work.definedError
    rw [none_ definition List.mem_cons_self]
    have later := definedError_none (context := context) (lenient := lenient) rest fun other inside => none_ other (List.mem_cons_of_mem _ inside)
    cases definition.errorRef <;> exact later

/-- Where every write is offered, a raise takes none along. -/
theorem Upkept.raises (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (drained : s.draft.offered = s.writes.length) (event : Raised) (origin : Origin) (bare : origin.offers = [] := by rfl) :
    Upkept ctx (fun _ => False) (Excused ctx) (s.raiseCarrying event origin) := by
  have untouched := (Untouched.carries (ctx := ctx) (.refl s) drained origin.offers).signal
    (signal := .raise event { origin with offers := (s.carryUnoffered origin.offers).2 }) (.raises (carried_none drained bare))
  exact kept.requeued untouched.requeues untouched.items untouched.sorts

/-- **An effect's raise carries no write**: nothing was written since the input, and the raise writes nothing. -/
theorem raiseFrom_upkept (unmapped : ctx.program.options.errorPathOutputs = .none) {item : OpenItem} {place : Feature.Work.LocalPlace} {code : String}
    {message : Option String} {patch : List (String × Value)} (drained : s.draft.offered = s.writes.length)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s)
    (ran : Feature.Work.raiseFrom Feature.Data.writeOutputs ctx item place code message [] patch s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have still : ∀ source scope, Feature.Work.raisedLocals Feature.Data.writeOutputs ctx place source scope [] s = .ok s := fun _ _ => by
    unfold Feature.Work.raisedLocals; cases place <;> rfl
  unfold Feature.Work.raiseFrom at ran
  rw [unmapped] at ran
  cases patch with
  | cons => simp [bind, Except.bind] at ran
  | nil =>
    simp only [bind, Except.bind, List.isEmpty_nil, ite_self, ↓reduceIte, Bool.not_true, Bool.false_eq_true, still] at ran
    repeat' split at ran
    all_goals first
      | (cases ran; done)
      | (cases ran
         exact kept.raises drained _ _)

/-- A result's own values owe every condition that reads them. -/
theorem installResult_upkept (plain : NamesDecide ctx) (writes : ∀ state scope values writer, WellFormed ctx.program state → WellFormed ctx.program (state.signal (.write scope values writer)))
    {apply : Ctx → ScopeOccurrenceId → (Unit → Except Failure (Option ScopeOccurrenceId)) → WriteSource → List VariableOp → State → Outcome}
    {inLoop : Bool} {start : ScopeOccurrenceId} {own : Unit → Except Failure (Option ScopeOccurrenceId)} {source : WriteSource}
    {operations : List VariableOp} {values : List (String × Value)} (formed : WellFormed ctx.program s) (kept : Upkept ctx (fun _ => False) (Excused ctx) s)
    (ran : Feature.Work.installResult apply Feature.Data.writeOutputs ctx false inLoop start own source operations values s = .ok t) :
    WellFormed ctx.program t ∧ Upkept ctx (fun _ => False) (Excused ctx) t := by
  unfold Feature.Work.installResult at ran
  simp only [Bool.false_eq_true, ↓reduceIte] at ran
  split at ran
  · cases ran; exact ⟨formed, kept⟩
  split at ran
  · exact ⟨(Laws.Data.writeOutputs_keeps (Proofs.Step.dataOps Proofs.State.operations Proofs.State.stateFacts ctx.program) formed (fun same => by cases same) ran).1,
      writeOutputs_upkept plain ⟨rfl, rfl⟩ (fun same => by cases same) formed kept ran⟩
  · cases ran; exact ⟨writes _ _ _ _ formed, kept.signal (.write ⟨rfl, rfl⟩)⟩

/-- What may end may still end behind a result's own values. -/
theorem installResult_ends {apply : Ctx → ScopeOccurrenceId → (Unit → Except Failure (Option ScopeOccurrenceId)) → WriteSource → List VariableOp → State → Outcome}
    {inLoop : Bool} {start : ScopeOccurrenceId} {own : Unit → Except Failure (Option ScopeOccurrenceId)} {source : WriteSource}
    {operations : List VariableOp} {values : List (String × Value)} {id : OccurrenceId} (may : Endable ctx s id)
    (ran : Feature.Work.installResult apply Feature.Data.writeOutputs ctx false inLoop start own source operations values s = .ok t) : Endable ctx t id := by
  unfold Feature.Work.installResult at ran
  simp only [Bool.false_eq_true, ↓reduceIte] at ran
  split at ran
  · cases ran; exact may
  split at ran
  · exact (writeOutputs_shrinks ran).ends may
  · cases ran; exact may.signal _

theorem effectCompletion_fits {place : Feature.Work.LocalPlace} {rule : LocalValues} {id : OccurrenceId} {writes locals : List (String × Value)} (may : Endable ctx s id) :
    Fits ctx s (Feature.Work.effectCompletion place rule id writes locals) := by
  unfold Feature.Work.effectCompletion
  repeat' split
  all_goals exact .complete may

/-- **An effect's result** queues, writes and completes, or raises, and leaves every condition accurate, owed or excused. -/
theorem effectResult_upkept {hooks : Hooks} (inputs : Inputs ctx hooks) (plain : NamesDecide ctx)
    (writes : ∀ state scope values writer, WellFormed ctx.program state → WellFormed ctx.program (state.signal (.write scope values writer)))
    {item : OpenItem} {outcome : EffectOutcome} (formed : WellFormed ctx.program s) (drained : s.draft.offered = s.writes.length)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (may : Endable ctx s item.id.occurrence) (ran : hooks.effectResult ctx item outcome s = .ok t) :
    Upkept ctx (fun _ => False) (Excused ctx) t := by
  rw [inputs.effect] at ran
  have script : ((((ctx.program.element? item.element).bind (·.activity?)).map (·.2)).bind (·.work.reader?)).any Sum.isLeft = false := by
    cases found : (ctx.program.element? item.element).bind (·.activity?) with
    | none => rfl
    | some pair => exact inputs.unscripted _ _ _ found
  have undefined : ∀ context lenient, Feature.Work.definedError ctx context lenient
      ((((((ctx.program.element? item.element).bind (·.activity?)).map (·.2)).bind (·.work.service?)).bind (·.declared)).elim [] (·.errorDefinitions)) = .ok none := by
    intro context lenient
    refine definedError_none _ ?_
    cases found : (ctx.program.element? item.element).bind (·.activity?) with
    | none => simp
    | some pair =>
      cases declared : pair.2.work.service?.bind (·.declared) with
      | none => simp [declared]
      | some work => simpa [declared] using inputs.undefined _ _ _ found work declared
  have rule : (LocalValues.outputSet == LocalValues.activityLocals) = false := rfl
  have rule' : (LocalValues.outputSet == LocalValues.outputSet) = true := rfl
  unfold Feature.Work.effectResult Feature.Work.technicalFailure at ran
  dsimp only at ran
  rw [inputs.failure, inputs.localValues, script] at ran
  simp only [undefined, rule, rule', Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at ran
  repeat' split at ran
  all_goals (try cases ran)
  all_goals first
    | (have installed := installResult_upkept plain writes formed kept (by assumption)
       refine (completionLocals_upkept plain installed.1 installed.2 (by assumption)).signal (effectCompletion_fits ?_)
       refine completionLocals_ends ?_ (by assumption)
       exact installResult_ends may (by assumption))
    | exact raiseFrom_upkept inputs.unmapped drained kept ran

/-- `Step.offerBegun` offers a result's writes and marks them. -/
theorem offerBegun_upkept {hooks : Hooks} (written : hooks.written = offerWrites) (edge : ctx.program.options.conditionalRetrigger = .edge)
    (formed : WellFormed ctx.program s) (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (ran : Step.offerBegun hooks ctx s = .ok t) :
    Upkept ctx (fun _ => False) (Excused ctx) t := by
  unfold Step.offerBegun at ran
  obtain ⟨offered, offering, ran⟩ := Laws.ok_bind ran
  cases ran
  rw [written] at offering
  have moves : Rekinds s offered := by
    have ran := offering
    unfold offerWrites at ran
    obtain ⟨⟨_, _⟩, beside, ran⟩ := Laws.ok_bind ran
    cases ran
    exact (offerBeside_settles edge (skip := fun _ => false) (fun _ _ => rfl) _ formed beside).2.1
  have settled : Settled ctx offered :=
    (written_settles edge kept ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ rfl formed offering fun item kind doom => Excused.moved moves doom kind).2
  exact (settled.same (t := { offered with draft := { offered.draft with offered := s.writes.length } }) rfl rfl rfl rfl rfl fun _ inside => inside).upkept
    (Nat.le_of_eq (congrArg List.length moves.writes.symm)) ((kept.sorts.rekinds moves).marked _)

/-- **A job's or a Timer's retries** touch no condition: the item stays what it is, and a cycle Timer opens its next occurrence. -/
theorem setJobRetries_upkept {item : OpenItem} {retries : Nat} {failed : Option FailedRun} (formed : WellFormed ctx.program s)
    (formedT : WellFormed ctx.program t) (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (member : item ∈ itemList s.openItems)
    (ran : Feature.Subscriptions.setJobRetries ctx item retries failed s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have carried : Carried (fun _ => False) ctx s := ⟨formed, kept⟩
  have same : ∀ other ∈ itemList s.openItems, other.id = item.id → other = item := fun other inside named => by
    obtain ⟨_, at_⟩ := mem_itemList.mp inside
    obtain ⟨_, at'⟩ := mem_itemList.mp member
    obtain rfl := formed.distinct.items _ _ at_
    obtain rfl := formed.distinct.items _ _ at'
    rw [named, at'] at at_; exact (Option.some.inj at_).symm
  cases job : item.kind.view.job with
  | some detail =>
    obtain ⟨next, rfl, phase, -⟩ := Laws.Subscriptions.setJobRetries_incident job ran
    refine (carried.rekind item.id (job_plain next) (fun other inside named => ?_) (fun detail is other found => ?_) formedT).2
    rotate_left
    · cases is
      obtain rfl := same other (mem_itemList.mpr ⟨_, found⟩) (formed.distinct.items _ _ found)
      exact ⟨_, job_kind job, phase.symm⟩
    rw [same other inside named]
    cases kind : item.kind with
    | conditional => rw [kind] at job; simp [OpenKind.view] at job
    | _ => first | exact job_plain _ | (unfold OpenKind.view; dsimp only; first | rfl | (split <;> rfl)) | rfl
  | none =>
    cases waits : item.kind.view.timer with
    | none => unfold Feature.Subscriptions.setJobRetries at ran; rw [job, waits] at ran; cases ran
    | some timer =>
      have plain : item.kind.view.conditional = none := (conditional_alone _).resolve_right fun none_ => by rw [waits] at none_; cases none_.1
      have timers : ∀ detail : TimerDetail, (OpenKind.timer detail).view.conditional = none := fun detail =>
        (conditional_alone _).resolve_right fun none_ => by have := none_.1; unfold OpenKind.view at this; dsimp only at this; split at this <;> cases this
      obtain ⟨next, armed, rfl, -, -, -, -, -, -, rfl | ⟨following, follows, rfl⟩⟩ := Laws.Subscriptions.setJobRetries_timer job waits ran
      · exact (carried.rekind item.id (timers next) (fun other inside named => same other inside named ▸ plain) nofun formedT).2
      · have timed : item.kind.view.timer.isSome = true := by rw [waits]; rfl
        obtain ⟨reservable, repeating⟩ := (formed.sited item member).1.timer waits
        have sited := timer_sited following reservable fun _ => repeating (followUp_recurs follows)
        have stands := formed.owned.itemScopes item member
        have opened := openSubscription_wellFormed formed (.timer following) item.element stands
          (site := item.site) (fun id hung => formed.owned.attachments item member id (by rwa [openItem_attachedTo_def]))
          (triggers_await.1 following) sited.1
          (jobStands := fun _ found => by rw [sited.2] at found; cases found)
          (timedRole := fun _ => (formed.sited item member).2.2.1 timed)
          (fits := SiteFits.rekindTimer (formed.sited item member).2.2.2 timed following)
          (placed := formed.startsPlaced item member)
        have inside := openSubscription_mem formed member (.timer following) item.element stands item.site
        exact ((carried.opens _ (timers following) (fun _ => nofun) item.element stands item.site
          (kept.sorts.room formed.distinct.items member (timed_plain timed) (timers following) (timer_unsignalled _)) none opened).rekind item.id (timers next)
          (fun other present named => by rw [opened.distinct.items.eq_of_id present inside named]; exact plain) nofun formedT).2

/-- What an input fires: a due item, or the receiver of a delivery. -/
abbrev Picked (hooks : Hooks) (ctx : Ctx) (s : State) (g : OpenItem) (fired : Fired) : Prop :=
  (g ∈ itemList s.openItems ∧ ∃ atMs, fired = .timer atMs) ∨ ∃ data, hooks.delivered ctx data s = .ok (g, fired)

/-- **What an input's firing hands a start**: nothing, or a mapped payload, to an Event Sub-Process that is never held. -/
theorem Inputs.valued {hooks : Hooks} {subscriptions : SubscriptionsHooks} {work : Feature.Work.WorkHooks} {propagation : Feature.Propagation.PropagationHooks}
    (inputs : Inputs ctx hooks) (signals : Signals ctx hooks subscriptions work propagation) (loads : Waits.loads) {g : OpenItem} {fired : Fired}
    (picked : Picked hooks ctx s g fired) : Valued subscriptions ctx g fired s := by
  have carries : ∀ delivery, fired = .message delivery → delivery.variables = [] := by
    rintro delivery rfl
    rcases picked with ⟨-, _, other⟩ | ⟨data, ran⟩
    · cases other
    rw [inputs.delivered] at ran
    unfold Feature.Subscriptions.delivered at ran
    dsimp only at ran
    have off : (ctx.program.options.deliveryVariables == .installs) = false := by rw [inputs.mapped]; rfl
    cases bare : data.variables with
    | cons =>
      rw [bare] at ran
      cases trigger : data.trigger <;> rw [trigger] at ran <;> simp only [off, List.isEmpty_cons, Bool.not_false, Bool.and_true, Bool.true_and] at ran
      · cases ran
      · repeat' split at ran
        all_goals cases ran
    | nil =>
      repeat' split at ran
      all_goals cases ran
      all_goals exact bare
  intro eventSubProcess parent subscription interrupting state values start admitted unstood
  obtain ⟨⟨header, payload⟩, scope, start⟩ := Option.bind_eq_some_iff.mp start
  by_cases outputs : subscription.outputs = []
  · cases fired with
    | condition write => exact signals.valued (.inl ⟨write, rfl⟩) eventSubProcess parent subscription interrupting state values (by rw [scope]; exact start) admitted unstood
    | signal firing => exact signals.valued (.inr ⟨firing, rfl⟩) eventSubProcess parent subscription interrupting state values (by rw [scope]; exact start) admitted unstood
    | timer =>
      refine .inl ?_
      unfold admitFiring at admitted
      dsimp only at admitted
      repeat' split at admitted
      all_goals cases admitted
      all_goals rfl
    | message delivery =>
      refine .inl ?_
      unfold admitFiring at admitted
      dsimp only at admitted
      obtain ⟨_, -, admitted⟩ := Laws.ok_bind admitted
      split at admitted
      · cases admitted
      split at admitted
      · cases admitted
      obtain ⟨_, -, admitted⟩ := Laws.ok_bind admitted
      split at admitted
      · cases admitted
      have empty : ∀ {mapped : List (String × Value)} {payload : Value}, payloadBindings ctx s.logicalTimeMs subscription.outputs payload = .ok mapped → mapped = [] := fun maps => by
        rw [outputs] at maps
        unfold payloadBindings Ctx.requireMappings Ctx.requireMappingsWith at maps
        simp [Ctx.evaluateMappingsWith, lastWrites, keyed, bind, Except.bind, pure, Except.pure] at maps
        exact maps
      split at admitted
      all_goals
        obtain ⟨mapped, maps, admitted⟩ := Laws.ok_bind admitted
        first
        | (cases maps; done)
        | obtain ⟨_, -, admitted⟩ := Laws.ok_bind admitted
          cases admitted
          rw [carries _ rfl, List.append_nil]
          first | exact empty maps | (cases maps; rfl)
  · exact .inr ⟨loads, inputs.unheld _ _ _ scope _ _ start outputs⟩

section Transitions

variable {base : Program → State → Prop} {pick : Laws.Step.Pick} {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}
  {work : Feature.Work.WorkHooks} {subscriptions : SubscriptionsHooks} {propagation : Feature.Propagation.PropagationHooks}
  {settledAt : State → OccurrenceId → Prop} (lane : Lane ctx base pick hooks hookWrites work subscriptions propagation settledAt)
  (inputs : Inputs ctx hooks)

include lane inputs

/-- **A running instance's input**: a command, an effect's result, a job's failure, a delivery or a due job. -/
theorem Lane.transitions {transition : State → Outcome}
    (loads : Waits.loads ∨ ∀ item fired, Picked hooks ctx s item fired → item ∈ itemList s.openItems → Step.fireItem hooks ctx item fired s = .ok t → Valued subscriptions ctx item fired s) (runs : Laws.Step.RunsTransition hooks ctx transition) (based : base ctx.program s)
    (after : base ctx.program t) (settled : Settled ctx s) (drained : s.draft.offered = s.writes.length) (sorts : Sorts ctx s) (sole : SoleOwners s)
    (ran : transition s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have formed := lane.implies _ _ based
  have formedT := lane.implies _ _ after
  have kept : Upkept ctx (fun _ => False) (Excused ctx) s := settled.upkept (Nat.le_of_eq drained) sorts
  have carried : Carried (fun _ => False) ctx s := ⟨formed, kept⟩
  have same : ∀ item ∈ itemList s.openItems, ∀ other ∈ itemList s.openItems, other.id = item.id → other = item := fun item member other inside named => by
    obtain ⟨_, at_⟩ := mem_itemList.mp inside
    obtain ⟨_, at'⟩ := mem_itemList.mp member
    obtain rfl := formed.distinct.items _ _ at_
    obtain rfl := formed.distinct.items _ _ at'
    rw [named, at'] at at_; exact (Option.some.inj at_).symm
  rcases runs with ⟨data, rfl⟩ | ⟨data, rfl⟩ | ⟨data, _, _, rfl⟩ | fires
  · have accepted := Laws.Step.command_ok ran
    clear ran
    cases accepted with
    | completeUserTask open_ task activity ran =>
      rw [inputs.user] at ran
      unfold Feature.Work.completeUserTask at ran
      rw [inputs.submission] at ran
      simp only [bind, Except.bind] at ran
      repeat' split at ran
      all_goals first
        | (cases ran; done)
        | exact absurd ‹(SubmissionRule.outputSet == SubmissionRule.installsVariables) = true› (by decide +kernel)
        | (cases ran; exact kept.signal (.complete (endable_task lane.admits formed open_ (by simp [task]))))
        | (cases ‹Except.ok s = Except.ok _›; cases ran; exact kept.signal (.complete (endable_task lane.admits formed open_ (by simp [task]))))
    | @updateUserTask item task _ open_ is ran =>
      rw [inputs.update] at ran
      unfold Feature.Work.updateUserTask at ran
      obtain ⟨next, -, ran⟩ := Laws.ok_bind ran
      cases ran
      refine (carried.rekind item.id (by simp [OpenKind.view]) (fun other inside named => ?_) (fun _ is => by cases is) formedT).2
      rw [same item open_ other inside named]
      exact (conditional_alone _).resolve_right fun none_ => by rw [is] at none_; cases none_.2.2.2
    | @retryIncident item detail open_ is ran =>
      rw [inputs.retry] at ran
      unfold Feature.Work.retryIncident at ran
      split at ran
      cases ran
      refine (carried.rekind item.id (by simp [OpenKind.view]) (fun other inside named => ?_) (fun _ is => by cases is) formedT).2
      rw [same item open_ other inside named]
      exact (conditional_alone _).resolve_right fun none_ => by rw [is] at none_; cases none_.2.2.1
    | retryJob open_ ran => rw [inputs.retries] at ran; exact setJobRetries_upkept formed formedT kept open_ ran
    | cancelIncidentProcess ran => rw [inputs.cancel] at ran; cases ran; exact kept.signal (.plain trivial)
    | write queued => exact queued ▸ kept.signal (.write ⟨rfl, rfl⟩)
    | remove queued => exact queued ▸ kept.signal (.plain trivial)
  · obtain ⟨_, open_, effect, result, resulted, done⟩ := Laws.Step.deliverEffectResult_ok ran
    have formedR := lane.implies _ _ (lane.contract.effectResult _ _ _ _ _ based open_ effect resulted)
    have keptR := effectResult_upkept inputs lane.admits.plain (fun _ _ _ _ holds => lane.laws.work.write _ _ _ _ holds) formed drained kept
      (endable_worked formed open_ (.inl fun awaits => by rw [awaits.1] at effect; cases effect)) resulted
    rcases done with rfl | offering
    · exact keptR
    · exact offerBegun_upkept lane.signals.written lane.admits.edge formedR keptR offering
  · obtain ⟨item, _, _, found, ran⟩ := Laws.Step.jobFailure_ok ran
    have open_ : item ∈ itemList s.openItems := by
      rcases found with ⟨_, found⟩ | ⟨_, found⟩ <;> exact Laws.Hooks.itemDetail?_mem found
    rw [inputs.retries] at ran
    exact setJobRetries_upkept formed formedT kept open_ ran
  · obtain ⟨item, fired, picked, ran⟩ := fires _ _ ran
    have open_ : item ∈ itemList s.openItems := picked.elim (·.1) fun ⟨_, delivered⟩ => lane.contract.delivered _ _ _ _ _ delivered
    exact fireItem_upkept lane.admits.plain lane.signals.trigger lane.signals.flow lane.signals.activities lane.admits.unbound formed
      (hosts_of formed sole lane.admits.unbound) (settled.but _ _) (Nat.le_of_eq drained) open_ sorts (.inl rfl) (loads.elim (inputs.valued lane.signals · picked) (· _ _ picked open_ ran)) ran

end Transitions

/-! ## An instance's own start -/

/-- What a root start reads beside a running instance's inputs. -/
structure Roots (ctx : Ctx) (hooks : Hooks) : Prop where
  openRoot : hooks.openRoot = Feature.Subscriptions.openRoot
  /-- No root start marked `camunda:asyncBefore` leaves a Conditional handler behind its job (`Laws.AdmissionRegistry.unarmed_of_admit`). -/
  unarmed : ∀ start, (ctx.program.standingStart? start).isSome = true → ∀ child ∈ ctx.program.children none, ∀ id,
    StartOf ctx child id → conditionOf? ctx id = none

/-- A new instance's root holds the one scope occurrence, which no occurrence owns. -/
theorem fresh_sole (bare : ∀ entry ∈ s.scopes, entry.occurrence = none) (scope : ScopeOccurrenceId) : SoleAt s scope := fun _ o owner => by
  cases found : s.scopeOf? scope with
  | none => rw [found] at owner; cases owner
  | some entry => rw [found, Option.bind_some, bare entry (scopeOf?_some found).1] at owner; cases owner

section RootStart

variable {base : Program → State → Prop} {pick : Laws.Step.Pick} {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}
  {work : Feature.Work.WorkHooks} {subscriptions : SubscriptionsHooks} {propagation : Feature.Propagation.PropagationHooks}
  {settledAt : State → OccurrenceId → Prop} (lane : Lane ctx base pick hooks hookWrites work subscriptions propagation settledAt)
  (roots : Roots ctx hooks)

include lane roots

/-- **A new instance's root, open**: every item stands on an Event Sub-Process start of the root, and every write but the trigger's
own is offered. -/
theorem Lane.rootOpens {payload : StartPayload} {trigger : StartTrigger} (based : base ctx.program s) (empty : s.openItems = ∅)
    (stands : Laws.Step.ScopeStands s State.root) (drained : s.draft.offered ≤ s.writes.length)
    (sorts : Sorts ctx s) (ran : Laws.Step.RootOpened hooks ctx payload trigger s t) :
    base ctx.program t ∧ t.scopes = s.scopes ∧ t.scopeMap = s.scopeMap ∧ t.slots = s.slots ∧ t.draft.offered ≤ t.writes.length ∧ Sorts ctx t ∧
      (∀ item ∈ itemList t.openItems, item.scope = State.root) ∧ OnStarts ctx State.root (s.childrenOf ctx.program State.root) t := by
  obtain ⟨kept, scopes⟩ := Laws.Step.rootOpened_keeps lane.contract lane.phases based stands ran
  obtain ⟨started, values, written, valued, wrote, opens⟩ := ran
  obtain ⟨atMs, rfl⟩ := lane.contract.startValues _ _ _ _ _ _ valued
  have clocked := lane.phases.clock _ _ atMs based
  have standsC : Laws.Step.ScopeStands { s with logicalTimeMs := atMs } State.root := stands
  have writtenBase := (lane.contract.writeOutputs _ _ _ _ _ _ clocked standsC wrote).1
  have frame := lane.contract.writeFrame _ _ _ _ _ _ wrote
  rw [lane.pipeline.write] at wrote
  rw [roots.openRoot] at opens
  have place := Laws.Data.writeOutputs_inPlace wrote
  have none_ : written.openItems = ∅ := place.2.2.2.2.2.trans empty
  have standing : State.root ∈ scopeIds written := by
    obtain ⟨entry, inside, named⟩ := frame.scopeStands standsC
    exact named ▸ List.mem_map_of_mem inside
  have added := openStarts_added lane.admits.apart.names (.of_formed (lane.implies _ _ writtenBase)) standing (starts_apart lane.admits.apart.ids lane.admits.apart.listed _) (fun item inside => by
    obtain ⟨_, at_⟩ := mem_itemList.mp inside
    rw [none_] at at_; simp at at_) opens
  have children : written.childrenOf ctx.program State.root = s.childrenOf ctx.program State.root := by
    rw [childrenOf_eq, childrenOf_eq, scopeOf?_congr place.2.2.2.2.1, frame.slots]; rfl
  refine ⟨kept, scopes, added.scopes.trans place.2.2.2.2.1, added.slots.trans frame.slots, ?_, added.sorts ((writeOutputs_shrinks wrote).sorts
      (sorts.same rfl rfl rfl rfl)), fun item inside => ?_, ?_⟩
  · rw [added.log.1, added.log.2]
    exact (writeOutputs_upkept (awaits := fun _ => False) lane.admits.plain ⟨rfl, rfl⟩ (fun same => by cases same) (lane.implies _ _ clocked)
      ⟨drained, fun item inside => by
        obtain ⟨_, at_⟩ := mem_itemList.mp inside
        rw [show ({ s with logicalTimeMs := atMs } : State).openItems = ∅ from empty] at at_; simp at at_, sorts.same rfl rfl rfl rfl⟩ wrote).1
  · rcases added.adds item inside with old | ⟨lies, -⟩
    · obtain ⟨_, at_⟩ := mem_itemList.mp old
      rw [none_] at at_; simp at at_
    · exact lies
  · exact children ▸ openRoot_listed (s := { s with logicalTimeMs := atMs }) empty wrote (starts_apart lane.admits.apart.ids lane.admits.apart.listed _) opens

/-- **A new instance's start**: its job, or its root's first evaluation and the start's begin, leaves every condition accurate, owed or
excused. -/
theorem Lane.starts {start : ElementId} {trigger : StartTrigger} (based : base ctx.program s) (empty : s.openItems = ∅)
    (bare : ∀ entry ∈ s.scopes, entry.occurrence = none ∧ entry.element = none ∧ entry.calledInstance = none)
    (drained : s.draft.offered ≤ s.writes.length) (sorts : Sorts ctx s)
    (unheld : s.slots.held = []) (ran : Step.beginRoot hooks ctx start trigger s = .ok t) :
    Upkept ctx (fun _ => False) (Excused ctx) t := by
  have facts := Proofs.State.stateFacts
  have children : ∀ child ∈ s.childrenOf ctx.program State.root, child ∈ ctx.program.children none := fun child inside => by
    rw [childrenOf_eq] at inside
    cases found : s.scopeOf? State.root with
    | none => simpa [found] using inside
    | some entry =>
      have plain := bare entry (scopeOf?_some found).1
      simpa [found, plain.2.1, plain.2.2] using inside
  rw [Laws.Step.beginRoot_eq] at ran
  split at ran
  · cases ran
  rename_i payload rooted
  have startElement : ((ctx.program.element? start).bind (·.start?)).isSome = true := by
    obtain ⟨child, member, header, carried, typed, named⟩ := Laws.IL.rootStart?_child rooted
    have found := lane.admits.named child (List.mem_filter.mp member).1
    have same : child.header.id = start := by cases child <;> simp_all [Element.start?, Element.header]
    rw [← same, found, Option.bind_some, typed]; rfl
  split at ran
  · rename_i marked
    obtain ⟨stands, opened, rootOpened, stood⟩ := Laws.Step.standRoot_ok ran
    obtain ⟨openedBase, scopes, -, -, -, sorted, inRoot, on⟩ := lane.rootOpens roots based empty stands drained sorts rootOpened
    have standing : (ctx.program.standingStart? start).isSome = true := by
      unfold Program.standingStart?; rw [rooted]; simp [Option.filter, marked]
    have free : ∀ item ∈ itemList opened.openItems, itemCondition? ctx item = none := fun item inside => by
      obtain ⟨-, child, listed, startOf⟩ := on.stands item inside (inRoot item inside)
      exact roots.unarmed start standing child (children child listed) _ startOf
    have markedBase : base ctx.program (Step.markOffered .ran opened opened) := by
      rw [Laws.Step.markOffered_ran]; exact lane.phases.offered _ _ _ openedBase
    have keptM : Upkept ctx (fun _ => False) (Excused ctx) (Step.markOffered .ran opened opened) := by
      rw [Laws.Step.markOffered_ran]
      exact ⟨Nat.le_refl _, fun item inside trigger condition => (by rw [free item inside] at condition; cases condition), sorted.marked _⟩
    have standsM : Laws.Step.ScopeStands (Step.markOffered .ran opened opened) State.root := by
      obtain ⟨entry, inside, named⟩ := stands
      exact ⟨entry, by rw [Laws.Step.markOffered_ran]; exact scopes ▸ inside, named⟩
    rw [lane.begins.standBefore] at stood
    exact (standBefore_carried lane.laws.flow ⟨lane.implies _ _ markedBase, keptM⟩ standsM
      (fun _ same => by cases same) (unterminated_start startElement) stood).2
  · obtain ⟨opened, opening, ran⟩ := Laws.ok_bind ran
    obtain ⟨stands, rootOpened⟩ := Laws.Step.openRootStart_ok opening
    obtain ⟨⟨started, interrupted⟩, starting, ran⟩ := Laws.ok_bind ran
    obtain ⟨openedBase, scopes, scopeMap, slots, bound, sorted, inRoot, on⟩ := lane.rootOpens roots based empty stands drained sorts rootOpened
    have formedO := lane.implies _ _ openedBase
    have starts : ∀ item ∈ itemList opened.openItems, item.site = .start ∧ item.scope = State.root := fun item inside =>
      ⟨passive_start.mp (on.stands item inside (inRoot item inside)).1, inRoot item inside⟩
    obtain ⟨settled, boundT, -, sortedT⟩ := openInstance_settles lane.begins lane.admits formedO bound
      (fun item inside _ _ => .inr (.inl (starts item inside))) sorted starting
    cases interrupted with
    | true => cases ran; exact settled.upkept boundT sortedT
    | false =>
      replace ran : Step.begin hooks ctx { element := start, scope := State.root } started = .ok t := ran
      rw [Laws.Step.openInstance_eq, lane.begins.unheard, lane.begins.evaluateRoot] at starting
      obtain ⟨heard, listened, starting⟩ := Laws.ok_bind starting
      cases listened
      obtain ⟨⟨evaluated, cut⟩, evaluation, starting⟩ := Laws.ok_bind starting
      obtain ⟨evaluatedBase, frame⟩ := lane.contract.evaluateRoot _ _ _ _ _ openedBase (lane.begins.evaluateRoot ▸ evaluation)
      cases cut <;> simp only [Bool.false_eq_true, ↓reduceIte] at starting <;> cases starting
      refine begin_upkept lane.implies lane.phases lane.contract lane.pipeline lane.begins lane.admits lane.laws evaluatedBase
        ⟨boundT, fun item inside trigger condition => (settled item inside trigger condition).imp_right .inr, sortedT⟩ (fun entry inside => by rw [frame.slots, slots, unheld] at inside; cases inside) Laws.Step.admitted_fresh
        (.inl ⟨rfl, rfl, .inr ⟨rfl, rfl, Laws.Step.rootStart?_declared rooted⟩⟩)
        (fun _ _ _ => fresh_sole (fun entry inside => (bare entry (scopes ▸ frame.scopes ▸ inside)).1) _) nofun (fun element names terminates => ?_)
        (fun element names unstarted => by
          rcases names with rfl | ⟨_, _, reserved, _⟩
          · exact absurd startElement (by rw [show (ctx.program.element? _).bind (·.start?) = none from unstarted]; simp)
          · cases reserved) ran
      rcases names with rfl | ⟨_, _, reserved, _⟩
      · obtain ⟨header, thrown, found, -⟩ := terminates
        change ((ctx.program.element? _).bind _) = _ at found
        generalize ctx.program.element? _ = stored at startElement found
        cases stored with
        | none => cases startElement
        | some element => cases element <;> simp_all [Element.start?, Element.event?]
      · cases reserved

end RootStart

/-! ## A whole closure, along any schedule -/

/-- **What else the closure carries**: an invariant its own steps keep, each proved of the hooks apart from the lane, that gives what a unit reads of
the state it starts from (`Standing`). -/
structure Extras (ctx : Ctx) (hooks : Hooks) (extra : State → Prop) : Prop where
  steps : ∀ unit state after, extra state → Laws.Step.Between state → Laws.Step.FireStep .free hooks ctx unit state after → extra after
  cleared : ∀ state, extra state → extra { state with reporting := [] }
  stands : ∀ state, extra state → state.batchSignals = [] → Standing ctx state

/-- What the closure carries of the registered hooks beside the conditions. -/
structure Beside (program : Program) (s : State) : Prop where
  unframed : Proofs.Concurrency.Unframed.Held program s
  unready : Proofs.Concurrency.Schedules.Unready s
  once : Proofs.Concurrency.Sole.Held program s
  held : Laws.Step.HeldInv program s

/-- **The registered hooks carry it.** -/
theorem beside_extras (plain : Proofs.Concurrency.Absence.Plain ctx.program) (il : Laws.IL.ILNested ctx.program) :
    Extras ctx Registry.hooks (Beside ctx.program) where
  steps unit state after beside between step := by
    have unframed := Laws.Step.fireStep_carries Proofs.Concurrency.Unframed.kept_contract Proofs.Concurrency.Unframed.kept_phases.toClosurePhases
      Proofs.State.stateFacts Proofs.Concurrency.Unframed.kept_complete Proofs.Step.registered_framing (fun _ _ kept => kept.1) beside.unframed between step
    have holds := Proofs.Concurrency.Held.held_contract
    exact {
      unframed := unframed.1
      unready := Proofs.Concurrency.Schedules.fireStep_unready Proofs.Concurrency.Absence.absent_contract
        Proofs.Concurrency.Absence.absent_phases.toClosurePhases Proofs.State.stateFacts Proofs.Concurrency.Absence.absent_complete
        Proofs.Step.registered_framing (fun _ _ kept => kept.1) beside.unframed.absence between beside.unready
        (fun key => by rw [Std.ExtTreeMap.get?_eq_getElem?]; exact Proofs.Concurrency.Absence.no_run (unframed.1.absence.2 plain) key) step
      once := (Laws.Step.fireStep_carries Proofs.Concurrency.Sole.once_contract Proofs.Concurrency.Sole.once_phases.toClosurePhases Proofs.State.stateFacts
        Proofs.Concurrency.Sole.once_complete Proofs.Step.registered_framing (fun _ _ kept => kept.1) beside.once between step).1
      held := (Laws.Step.fireStep_carries holds (Laws.Step.phases_held Proofs.Step.phases).toClosurePhases Proofs.State.stateFacts
        (Laws.Step.complete_keeps holds (Laws.Step.bodyPhases_held Proofs.Step.bodyPhases) (Laws.Step.pipelinePhases_held Proofs.Step.pipelinePhases)
          Proofs.State.stateFacts) Proofs.Step.registered_framing (fun _ _ kept => kept.1) beside.held between step).1 }
  cleared state beside := {
    unframed := Proofs.Concurrency.Unframed.kept_phases.toClosurePhases.unreport _ _ beside.unframed
    unready := beside.unready
    once := Proofs.Concurrency.Sole.once_phases.toClosurePhases.unreport _ _ beside.once
    held := (Laws.Step.phases_held Proofs.Step.phases).toClosurePhases.unreport _ _ beside.held }
  stands state beside batch := standing_of beside.once.1 il beside.once.2 (beside.unframed.2.2 plain il) beside.held.2 ⟨beside.unframed.2.1 plain, beside.unready⟩ batch

section Closure

variable {base : Program → State → Prop} {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}
  {work : Feature.Work.WorkHooks} {subscriptions : SubscriptionsHooks} {propagation : Feature.Propagation.PropagationHooks}
  {settledAt : State → OccurrenceId → Prop} (lane : Lane ctx base .free hooks hookWrites work subscriptions propagation settledAt)
  (idles : Idles ctx hooks work) (ends : Concludes hooks hookWrites ctx) (pipeline : Laws.Step.PipelineKeeps hooks base)
  (closing : Laws.Step.ClosurePhases base)
  {extra : State → Prop} (extras : Extras ctx hooks extra)

include lane idles ends pipeline closing extras

/-- **Every micro-step of a closure, whichever unit it runs, leads from rest to rest.** -/
theorem Lane.moves {unit : UnitKey} {after : State} (held : ((base ctx.program s ∧ Laws.Step.Between s) ∧ Rests ctx s) ∧ extra s)
    (ready : Waits.loads → Waits.carries) (step : Laws.Step.FireStep .free hooks ctx unit s after) : ((base ctx.program after ∧ Laws.Step.Between after) ∧ Rests ctx after) ∧ extra after :=
  ⟨⟨Laws.Step.fireStep_carries lane.contract closing Proofs.State.stateFacts pipeline ends.framing lane.implies held.1.1.1 held.1.1.2 step,
    lane.step idles ends pipeline closing held.1.1.1 held.1.1.2 held.1.2 (extras.stands _ held.2 held.1.2.batches.1) ready step⟩, extras.steps _ _ _ held.2 held.1.1.2 step⟩

/-- Emptying the reach reports moves nothing a condition reads. -/
theorem Lane.cleared (held : ((base ctx.program s ∧ Laws.Step.Between s) ∧ Rests ctx s) ∧ extra s) :
    ((base ctx.program { s with reporting := [] } ∧ Laws.Step.Between { s with reporting := [] }) ∧ Rests ctx { s with reporting := [] }) ∧ extra { s with reporting := [] } :=
  ⟨⟨⟨closing.unreport _ _ held.1.1.1, held.1.1.2.untabled, held.1.1.2.seed, held.1.1.2.seeded⟩,
    held.1.2.settled.same rfl rfl rfl rfl rfl fun _ inside => inside, held.1.2.drained, held.1.2.sorts.same rfl rfl rfl rfl, held.1.2.batches⟩,
    extras.cleared _ held.2⟩

/-- **Along every schedule, every point a closure reaches holds each open condition accurate or excused.** -/
theorem Lane.schedules {m m' : Proofs.Concurrency.Metered.Metered} {trace : List Proofs.Concurrency.Metered.Action}
    (ready : Waits.loads → Waits.carries) (reach : Proofs.Concurrency.Metered.MReaches hooks (Proofs.Concurrency.Schedules.general ctx) m trace m')
    (held : ((base ctx.program m.state ∧ Laws.Step.Between m.state) ∧ Rests ctx m.state) ∧ extra m.state) :
    ((base ctx.program m'.state ∧ Laws.Step.Between m'.state) ∧ Rests ctx m'.state) ∧ extra m'.state :=
  Proofs.Concurrency.Schedules.general_keeps (P := fun s => ((base ctx.program s ∧ Laws.Step.Between s) ∧ Rests ctx s) ∧ extra s)
    (fun _ _ _ held step => lane.moves idles ends pipeline closing extras held ready step)
    (fun _ held => lane.cleared idles ends pipeline closing extras held) reach held

/-- The closure `Step.settle` runs, whose context `orderInvariant` keeps the input's (`Laws.Step.settleCtx_orderInvariant`). -/
theorem Lane.settle (ready : Waits.loads → Waits.carries) (context : ∀ log state, Step.settleCtx ctx log state = ctx) {fuel bound : Nat} {log : Step.RunLog} {round : List SlotKey}
    {after : State × Step.RunLog} (held : ((base ctx.program s ∧ Laws.Step.Between s) ∧ Rests ctx s) ∧ extra s)
    (ran : Step.settle hooks ctx fuel bound log round s = .ok after) :
    ((base ctx.program after.1 ∧ Laws.Step.Between after.1) ∧ Rests ctx after.1) ∧ extra after.1 :=
  Laws.Step.settle_induction (fun s => ((base ctx.program s ∧ Laws.Step.Between s) ∧ Rests ctx s) ∧ extra s)
    (fun log _ before _ held step => lane.moves idles ends pipeline closing extras held ready (by
      have fired := step.fire (pick := .free); rwa [context log before] at fired))
    (fun _ held => lane.cleared idles ends pipeline closing extras held) fuel bound log round s after held ran

omit idles extras in
/-- **An input on a running instance opens its closure at rest**: from a state whose every condition is accurate, its journal and draft
reset and its clock advanced (`start`). -/
theorem Lane.input (inputs : Inputs ctx hooks) {transition : State → Outcome} (runs : Laws.Step.RunsTransition hooks ctx transition)
    {cause : Cause} {before start moved : State}
    (loads : Waits.loads ∨ ∀ next, transition { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next → ∀ item fired, Picked hooks ctx { start with issuing := .ofRoot .input, issueNext := 0 } item fired →
      item ∈ itemList start.openItems → Step.fireItem hooks ctx item fired { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next →
        Valued subscriptions ctx item fired { start with issuing := .ofRoot .input, issueNext := 0 }) (settled : Settled ctx before) (sorts : Sorts ctx before) (clock : start = before ∨ ∃ atMs, start = { before with logicalTimeMs := atMs })
    (based : base ctx.program start) (between : Laws.Step.Between start) (first : Laws.State.InputStart start) (drained : start.draft.offered = start.writes.length)
    (sole : SoleOwners start) (ran : Step.microStep hooks ctx (.ofRoot .input) cause none State.root transition start = .ok moved) :
    (base ctx.program moved ∧ Laws.Step.Between moved) ∧ Rests ctx moved := by
  have sortsS : Sorts ctx start := by
    rcases clock with rfl | ⟨atMs, rfl⟩
    · exact sorts
    · exact sorts.same rfl rfl rfl rfl
  have settledS : Settled ctx start := by
    rcases clock with rfl | ⟨atMs, rfl⟩
    · exact settled
    · exact inputs.clocked settled atMs
  have formed := lane.implies _ _ based
  have opened := Laws.Step.microStep_ok ran
  have holds := closing.enterUnit _ _ _ based opened.1 opened.2.1 between
  have framed : Laws.Step.Framed WellFormed { start with issuing := .ofRoot .input, issueNext := 0 } ctx.program { start with issuing := .ofRoot .input, issueNext := 0 } :=
    ⟨ends.framing.phases.enterUnit _ _ _ formed opened.1 opened.2.1 between, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩
  refine ⟨Laws.Step.microStep_carries lane.contract closing pipeline ends.framing lane.implies based between
    (fun _ keeps keepPhases kept _ transitioned => Laws.Step.transition_keeps keeps keepPhases runs kept first transitioned) ran, ?_⟩
  have settledE : Settled ctx { start with issuing := .ofRoot .input, issueNext := 0 } := settledS.same rfl rfl rfl rfl rfl fun _ inside => inside
  refine lane.unit ends formed rfl (fun next made => ?_) ran
  have nextBase := Laws.Step.transition_keeps lane.contract lane.phases runs holds first made
  exact ⟨nextBase, Laws.Step.transition_keeps (ends.framing.contract _) (ends.framing.body _) runs framed first made,
    lane.transitions inputs (loads.imp_right (· _ made)) runs holds nextBase settledE drained (sortsS.same rfl rfl rfl rfl) sole made⟩

omit idles extras in
/-- **A new instance opens its closure at rest.** -/
theorem Lane.began (roots : Roots ctx hooks) {element : ElementId} {trigger : StartTrigger} {cause : Cause} {named : Option ElementId} {start moved : State}
    (based : base ctx.program start) (between : Laws.Step.Between start) (empty : start.openItems = ∅)
    (bare : ∀ entry ∈ start.scopes, entry.occurrence = none ∧ entry.element = none ∧ entry.calledInstance = none)
    (drained : start.draft.offered ≤ start.writes.length) (sorts : Sorts ctx start) (unheld : start.slots.held = [])
    (ran : Step.microStep hooks ctx (.ofRoot .input) cause named State.root (Step.beginRoot hooks ctx element trigger) start = .ok moved) :
    (base ctx.program moved ∧ Laws.Step.Between moved) ∧ Rests ctx moved := by
  have formed := lane.implies _ _ based
  have facts := Proofs.State.stateFacts
  have opened := Laws.Step.microStep_ok ran
  have holds := closing.enterUnit _ _ _ based opened.1 opened.2.1 between
  have framed : Laws.Step.Framed WellFormed { start with issuing := .ofRoot .input, issueNext := 0 } ctx.program { start with issuing := .ofRoot .input, issueNext := 0 } :=
    ⟨ends.framing.phases.enterUnit _ _ _ formed opened.1 opened.2.1 between, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩
  refine ⟨Laws.Step.microStep_carries lane.contract closing pipeline ends.framing lane.implies based between
    (fun _ keeps keepPhases kept _ begun => Laws.Step.beginRoot_keeps keeps keepPhases facts kept begun) ran, ?_⟩
  exact lane.unit ends formed rfl (fun next made => ⟨Laws.Step.beginRoot_keeps lane.contract lane.phases facts holds made,
    Laws.Step.beginRoot_keeps (ends.framing.contract _) (ends.framing.body _) facts framed made,
    lane.starts roots holds empty bare drained (sorts.same rfl rfl rfl rfl) unheld made⟩) ran

/-- **A commit hands the next input a settled state whose items hold what the walk reads**, from a closure that queues no signal. -/
theorem Lane.commits {start : State} {after : State} {schedule : BranchSchedule} {log : Step.RunLog}
    (held : ((base ctx.program s ∧ Laws.Step.Between s) ∧ Rests ctx s) ∧ extra s) (counted : CountersFrom start s)
    (quiet : Step.firstBreadth s.queuedSignals = none) (made : Step.orderJournal schedule start (.ok (s, log)) = .ok after) : Settled ctx after ∧ Sorts ctx after := by
  have formed := lane.implies _ _ held.1.1.1
  have none_ : allSignals s = [] := by simp only [allSignals, Laws.Step.firstBreadth_eq_none.mp quiet, held.1.2.batches.1, List.map_nil, List.append_nil]
  exact ⟨fun item inside trigger condition => .inl (commit_accurate formed counted held.1.2.batches held.1.2.sorts.lasting (extras.stands _ held.2 held.1.2.batches.1).once
    (held.1.2.settled.quiet none_) made item inside trigger condition),
    commit_sorts formed counted held.1.2.batches held.1.2.sorts made⟩

end Closure

/-! ## A whole input: opened, run, committed, and handed to the next -/

open Kernel.Proofs.Concurrency (Absence.Plain)

/-- **What a conclusion opens is nothing**: it rekinds what stands and offers it. -/
theorem Concludes.empties {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (ends : Concludes hooks hookWrites ctx)
    (written : hooks.written = offerWrites) (edge : ctx.program.options.conditionalRetrigger = .edge) {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {mid after : State}
    (framed : Laws.Step.Framed WellFormed { s with issuing := unit, issueNext := 0 } ctx.program mid) (formed : WellFormed ctx.program s)
    (unrun : s.transitions.contains unit = false) (unseeded : unit ≠ .ofRoot .seed)
    (none_ : ∀ item, item ∉ itemList mid.openItems) (ran : Step.conclude hooks ctx unit cause element owner mid = .ok after) :
    ∀ item, item ∉ itemList after.openItems := by
  obtain ⟨-, folded, wrote, grouped, notified, offers, rfl, -⟩ :=
    Laws.Step.conclude_grows ends.framing framed formed.queues unrun unseeded ran
  obtain ⟨framed, frames, same⟩ := ends.notified framed notified
  obtain ⟨offered, offering, rfl⟩ := offers
  have fresh : folded.transitions.contains unit = false := by rw [framed.2.1.1]; exact unrun
  have formedJ := ends.framing.phases.journal _ folded unit (folded.draft.transition cause element owner) framed.1
    (Laws.State.getElem?_of_contains fresh) (Laws.State.transition_started ..) (Laws.State.transition_ended ..)
  rw [written] at offering
  unfold offerWrites at offering
  obtain ⟨⟨_, _⟩, beside, offering⟩ := Laws.ok_bind offering
  cases offering
  have moves := (offerBeside_settles edge (skip := fun _ => false) (fun _ _ => rfl) _ formedJ beside).2.1
  intro item inside
  dsimp only at inside
  rw [Laws.State.queueBatch_grouped_eq, Laws.Step.queueReleases_eq] at inside
  obtain ⟨old, member, -⟩ := moves.queues.items item inside
  exact none_ old (by rw [same] at member; exact member)

/-- **How a closure ends, with what it carries**: stopped, with no signal queued, or by the instance's completion from a state the closure's
invariant holds of (`Laws.Step.settle_ok_settled`, which says no invariant of that state). -/
theorem settle_last {hooks : Hooks} {ctx : Ctx} (invariant : State → Prop)
    (preserved : ∀ log unit before after, invariant before → Laws.Step.ClosureStep hooks ctx log unit before after → invariant after)
    (cleared : ∀ state, invariant state → invariant { state with reporting := [] }) :
    ∀ (fuel work : Nat) (log : Step.RunLog) (round : List SlotKey) (state : State) (after : State × Step.RunLog), invariant state →
      Step.settle hooks ctx fuel work log round state = .ok after → after.1.status ≠ .running ∨ Step.firstBreadth after.1.queuedSignals = none ∨
        ∃ last earlier, invariant last ∧ Step.microStep hooks (Step.settleCtx ctx earlier last) (.ofRoot (.idle [])) (.idle State.root) none State.root
          (fun state => .ok (Step.endInstance (Step.settleCtx ctx earlier last).positionLe .completed none state)) last = .ok after.1 := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro work log round entered after entering ran
    have holds := cleared _ entering
    rcases Laws.Step.settle_entry rfl ran with
      ⟨rfl, stopped | ⟨_, quiet⟩⟩ | ⟨_, _, stepping, ⟨rfl, rfl, _, ends⟩ | ⟨_, _, _, next⟩⟩
    · exact .inl stopped
    · exact .inr (.inl quiet.1.1)
    · obtain ⟨-, -, -, stepped⟩ := ends
      exact .inr (.inr ⟨_, log, holds, stepped⟩)
    · obtain ⟨more, later, _⟩ := next
      subst more; exact ih _ (Nat.lt_succ_self _) _ _ _ _ _ (preserved _ _ _ _ holds stepping) later

/-- **What a committed state hands the next input.** An instance that has ended takes none, so nothing is said of its conditions. -/
structure Handed (ctx : Ctx) (s : State) : Prop where
  settled : s.status = .running → Settled ctx s
  sorts : Sorts ctx s
  beside : Beside ctx.program s
  committed : Laws.State.Committed s
  unbatched : s.batchSignals = []
  rested : Laws.Step.Rested Registry.hooks ctx.program s

/-- **An input's own micro-step keeps what the closure carries beside.** -/
theorem Beside.opens (plain : Proofs.Concurrency.Absence.Plain ctx.program) {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {body : State → Outcome} {start moved : State} (beside : Beside ctx.program start) (between : Laws.Step.Between start)
    (byBody : ∀ {pick : Laws.Step.Pick} (keep : Program → State → Prop), Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites keep →
      Laws.Step.BodyPhases keep pick → keep ctx.program { start with issuing := unit, issueNext := 0 } →
      ∀ next, body { start with issuing := unit, issueNext := 0 } = .ok next → keep ctx.program next)
    (ran : Step.microStep Registry.hooks ctx unit cause element owner body start = .ok moved) : Beside ctx.program moved := by
  have holds := Proofs.Concurrency.Held.held_contract
  have heldPhases := (Laws.Step.phases_held Proofs.Step.phases).toClosurePhases
  have heldKeeps := Laws.Step.complete_keeps holds (Laws.Step.bodyPhases_held Proofs.Step.bodyPhases)
    (Laws.Step.pipelinePhases_held Proofs.Step.pipelinePhases) Proofs.State.stateFacts
  have unframed := (Laws.Step.microStep_carries Proofs.Concurrency.Unframed.kept_contract Proofs.Concurrency.Unframed.kept_phases.toClosurePhases
    Proofs.Concurrency.Unframed.kept_complete Proofs.Step.registered_framing (fun _ _ kept => kept.1) beside.unframed between byBody ran).1
  refine ⟨unframed, ?_, (Laws.Step.microStep_carries Proofs.Concurrency.Sole.once_contract Proofs.Concurrency.Sole.once_phases.toClosurePhases
    Proofs.Concurrency.Sole.once_complete Proofs.Step.registered_framing (fun _ _ kept => kept.1) beside.once between byBody ran).1,
    (Laws.Step.microStep_carries holds heldPhases heldKeeps Proofs.Step.registered_framing (fun _ _ kept => kept.1) beside.held between byBody ran).1⟩
  obtain ⟨unrun, unseeded, -⟩ := Laws.Step.microStep_ok ran
  have framing := Proofs.Step.registered_framing
  have formed := beside.once.1
  have framed : Laws.Step.Framed WellFormed { start with issuing := unit, issueNext := 0 } ctx.program { start with issuing := unit, issueNext := 0 } :=
    ⟨framing.phases.enterUnit _ _ _ formed unrun unseeded between, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩
  have entered := heldPhases.enterUnit _ _ _ beside.held unrun unseeded between
  obtain ⟨mid, ⟨_, framedMid⟩, concluded⟩ := Laws.Step.microStep_concludes heldPhases.toBodyPhases heldKeeps (framing.body _) (framing.pipeline _)
    (fun next made => ⟨byBody _ holds heldPhases.toBodyPhases entered next made, byBody _ (framing.contract _) (framing.body _) framed next made⟩) ran
  exact Proofs.Concurrency.Schedules.conclude_unready framing framedMid unrun concluded beside.unready
    fun key => by rw [Std.ExtTreeMap.get?_eq_getElem?]; exact Proofs.Concurrency.Absence.no_run (unframed.absence.2 plain) key

/-- Moving the clock keeps it. -/
theorem Beside.clocked (beside : Beside program s) {at? : Option Nat} (ran : Step.advanceClock at? s = .ok t) : Beside program t where
  unframed := Laws.Step.advanceClock_keeps Proofs.Concurrency.Unframed.kept_phases.toBodyPhases beside.unframed ran
  unready := by rcases Laws.Step.advanceClock_ok ran with rfl | ⟨_, rfl⟩ <;> exact beside.unready
  once := Laws.Step.advanceClock_keeps Proofs.Concurrency.Sole.once_phases.toBodyPhases beside.once ran
  held := Laws.Step.advanceClock_keeps (Laws.Step.phases_held Proofs.Step.phases).toBodyPhases beside.held ran

/-- The state an input finds, its journal, its draft and its log emptied (`Step.onRunning`). -/
abbrev reset (s : State) : State :=
  { s with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := s.nextOrder }

theorem Beside.reset (beside : Beside program s) (committed : Laws.State.Committed s) : Beside program (reset s) :=
  have formed := Laws.State.reset_wellFormed beside.once.1 committed
  { unframed := ⟨formed, fun plain => (beside.unframed.2.1 plain).same rfl rfl, fun plain nested =>
      Proofs.Concurrency.Unframed.still (beside.unframed.2.2 plain nested)⟩
    unready := beside.unready
    once := ⟨formed, beside.once.2.fewer fun _ inside => inside⟩
    held := ⟨formed, beside.held.2.same rfl rfl⟩ }

/-- A fresh instance has it. -/
theorem Beside.fresh (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    Beside program ((State.initial instanceId variables businessKey).queueBatch (.ofRoot .seed)) where
  unframed := Proofs.Concurrency.Unframed.kept_phases.queueBatch _ _ _ _ (Laws.Step.groupsRoots_none _) (Laws.Step.groupsQueued_initial _ _ _)
    (Laws.State.Journalled.seed _) ⟨Proofs.Step.initial_wellFormed _ instanceId variables businessKey,
      fun _ => Proofs.Concurrency.Absence.free_initial instanceId variables businessKey, fun _ _ => Proofs.Concurrency.Unframed.unframed_initial instanceId variables businessKey⟩
  unready key scope trigger ordinal queued := by
    rw [Laws.State.queueBatch_grouped_eq, Laws.State.initial_eq] at queued
    simp at queued
  once := Proofs.Concurrency.Sole.once_phases.queueBatch _ _ _ _ (Laws.Step.groupsRoots_none _) (Laws.Step.groupsQueued_initial _ _ _)
    (Laws.State.Journalled.seed _) ⟨Proofs.Step.initial_wellFormed _ instanceId variables businessKey, Proofs.Concurrency.Sole.once_initial instanceId variables businessKey⟩
  held := (Laws.Step.phases_held Proofs.Step.phases).queueBatch _ _ _ _ (Laws.Step.groupsRoots_none _) (Laws.Step.groupsQueued_initial _ _ _)
    (Laws.State.Journalled.seed _) (Laws.Step.initial_held _ instanceId variables businessKey)

/-- What a fresh instance holds: nothing but its root. -/
theorem fresh_bare (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) {start : State} {at? : Option Nat}
    (clocked : Step.advanceClock at? ((State.initial instanceId variables businessKey).queueBatch (.ofRoot .seed)) = .ok start) :
    start.openItems = ∅ ∧ (∀ entry ∈ start.scopes, entry.occurrence = none ∧ entry.element = none ∧ entry.calledInstance = none) ∧
      start.draft.offered ≤ start.writes.length ∧ start.slots.held = [] ∧ Sorts ctx start := by
  have shape : (allSignals start = [] ∧ allQueuedTokens start = []) ∧ start.openItems = ∅ ∧
      start.scopes = (State.initial instanceId variables businessKey).scopes ∧ start.draft.offered ≤ start.writes.length ∧ start.slots.held = [] ∧ start.transients = [] := by
    rcases Laws.Step.advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> rw [Laws.State.queueBatch_grouped_eq, Laws.State.initial_eq] <;>
      exact ⟨⟨by simp [allSignals], by simp [allQueuedTokens]⟩, rfl, rfl, Nat.zero_le _, List.eq_nil_iff_forall_not_mem.mpr fun _ inside => by
        rw [Laws.State.held_eq, Laws.State.mem_heldList] at inside; simp at inside, rfl⟩
  obtain ⟨⟨signals, tokens⟩, items, scopes, drained, held, lasting⟩ := shape
  have nothing : ∀ item, item ∉ itemList start.openItems := fun item inside => by
    obtain ⟨_, at_⟩ := mem_itemList.mp inside
    rw [items] at at_; simp at at_
  refine ⟨items, fun entry inside => ?_, drained, held, ?_⟩
  · rw [scopes, Laws.State.initial_eq] at inside
    rcases Laws.State.mem_scopeList_insert_cases inside with old | rfl
    · obtain ⟨_, at_⟩ := Laws.State.mem_scopeList.mp old
      simp at at_
    · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨fun _ inside => (by rw [signals] at inside; cases inside), fun item inside => absurd inside (nothing item), fun _ inside => (by rw [tokens] at inside; cases inside),
      fun item inside => absurd inside (nothing item), fun item inside => absurd inside (nothing item), fun item inside => absurd inside (nothing item), lasting,
      fun id entry there => by
        have listed : (⟨id, entry.scope⟩ : Held) ∈ start.slots.held := by rw [Laws.State.held_eq]; exact Laws.State.mem_heldList.mpr (by rw [there]; rfl)
        rw [held] at listed; exact (nomatch listed), fun item inside => absurd inside (nothing item)⟩

section Input

open Kernel.Proofs.Concurrency.Absence (absent_contract absent_phases absent_complete)

variable {work : Feature.Work.WorkHooks} {subscriptions : SubscriptionsHooks} {propagation : Feature.Propagation.PropagationHooks}
  {settledAt : State → OccurrenceId → Prop}
  (lane : Lane ctx Proofs.Concurrency.Absence.Held .free Registry.hooks Proofs.Step.registeredWrites work subscriptions propagation settledAt)
  (idles : Idles ctx Registry.hooks work) (ends : Concludes Registry.hooks Proofs.Step.registeredWrites ctx)
  (plain : Proofs.Concurrency.Absence.Plain ctx.program) (nested : Laws.IL.ILNested ctx.program)
  (context : ∀ log state, Step.settleCtx ctx log state = ctx)

include lane idles ends plain nested context

/-- **A closure opened at rest commits a state that hands the next input what it read.** -/
theorem Lane.hands (ready : Waits.loads → Waits.carries) {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {body : State → Outcome} {fuel bound : Nat}
    {start moved after : State} {settled : State × Step.RunLog}
    (based : Proofs.Concurrency.Absence.Held ctx.program start) (between : Laws.Step.Between start)
    (unqueued : start.queuedTokens = ∅ ∧ start.transitions = ∅ ∧ Laws.State.IdleTracked start) (seeded : Laws.Step.Seeded Registry.hooks ctx start)
    (keys : ∀ occurrence ∈ start.occurrences, occurrence.id.scope = occurrence.scope)
    (byBody : ∀ {pick : Laws.Step.Pick} (keep : Program → State → Prop), Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites keep →
      Laws.Step.BodyPhases keep pick → keep ctx.program { start with issuing := .ofRoot .input, issueNext := 0 } →
      ∀ next, body { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next → keep ctx.program next)
    (stepped : Step.microStep Registry.hooks ctx (.ofRoot .input) cause element owner body start = .ok moved)
    (held : ((Proofs.Concurrency.Absence.Held ctx.program moved ∧ Laws.Step.Between moved) ∧ Rests ctx moved) ∧ Beside ctx.program moved)
    (settling : Step.settleFrom Registry.hooks ctx fuel bound (.ofRoot .input) start moved = .ok settled)
    (made : Step.orderJournal ctx.program.options.branchSchedule start (.ok settled) = .ok after) : Handed ctx after := by
  have facts := Proofs.State.stateFacts
  have framing := Proofs.Step.registered_framing
  have closing := absent_phases.toClosurePhases
  have extras := beside_extras (ctx := ctx) plain nested
  have over : ∀ program s, Proofs.Concurrency.Absence.Held program s → WellFormed program s := fun _ _ kept => kept.1
  rw [Laws.Step.settleFrom_settle absent_contract closing facts absent_complete framing over based between unqueued seeded byBody stepped] at settling
  have tracked := Laws.Step.first_tracked absent_contract closing facts absent_complete framing over based between unqueued.2.2 byBody stepped settling
  have journalled := Laws.Step.first_journalled absent_contract closing facts absent_complete framing over based between byBody stepped settling
  have last := lane.settle idles ends absent_complete closing extras ready context held settling
  have relative := Proofs.Step.registered_keysAux
  have overKeys : ∀ program s, Proofs.State.KeysAux start program s → WellFormed program s := fun _ _ kept => kept.1
  have movedKeys := Laws.Step.microStep_carries (relative.contract start) (relative.phases start) (relative.pipeline start) framing overKeys
    ⟨over _ _ based, .refl _, keys⟩ between byBody stepped
  have ⟨⟨formed, counted, keyed⟩, _⟩ := Laws.Step.settle_carries (relative.contract start) (relative.phases start) facts (relative.pipeline start) framing overKeys
    _ _ _ _ _ _ movedKeys.1 movedKeys.2 settling
  have batches := last.1.2.batches
  have spec := Laws.Step.orderJournal_spec formed counted batches made
  have quiet := Laws.Step.settle_quiet settling journalled
  have committed := Laws.Step.orderJournal_committed made formed counted batches keyed tracked last.1.1.2.seeded
  have beside := last.2
  refine ⟨fun running => ?_, commit_sorts formed counted batches last.1.2.sorts made, ?_, committed, (Laws.Step.compact_kept spec).batchSignals.trans batches.1,
    Laws.Step.orderJournal_rested framing.offers rfl formed counted batches keyed quiet made⟩
  · have ending := settle_last (fun s => ((Proofs.Concurrency.Absence.Held ctx.program s ∧ Laws.Step.Between s) ∧ Rests ctx s) ∧ Beside ctx.program s)
      (fun log _ before _ held step => lane.moves idles ends absent_complete closing extras held ready (by
        have fired := step.fire (pick := .free); rwa [context log before] at fired))
      (fun _ held => lane.cleared idles ends absent_complete closing extras held) _ _ _ _ _ _ held settling
    rcases ending with stopped | quiet | ⟨before, earlier, rest, ran⟩
    · exact absurd ((Laws.Step.compact_kept spec).status.symm.trans running) stopped
    · exact (lane.commits idles ends absent_complete closing extras last counted quiet made).1
    · have none_ : ∀ item, item ∉ itemList settled.1.openItems := by
        have formedB := rest.1.1.1.1
        rw [context] at ran
        obtain ⟨unrun, unseeded, next, mid, body, absorbed, concluded⟩ := Laws.Step.microStep_ok ran
        cases body
        have framed : Laws.Step.Framed WellFormed { before with issuing := .ofRoot (.idle []), issueNext := 0 } ctx.program
            { before with issuing := .ofRoot (.idle []), issueNext := 0 } :=
          ⟨framing.phases.enterUnit _ _ _ formedB unrun unseeded rest.1.1.2, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩
        have framedE := (framing.body _).endInstance _ ctx.positionLe _ .completed none framed (by simp)
        have still : mid = _ := (Laws.Step.absorb_ok absorbed).resolve_right fun ⟨_, _, _, _, sole, _⟩ => by
          rw [Laws.Step.endInstance_eq] at sole
          dsimp only at sole
          rw [show ∀ s : State, (s.clearInside ctx.positionLe State.root).batchSignals = s.batchSignals from fun _ => by unfold State.clearInside; rfl] at sole
          dsimp only at sole
          rw [rest.1.2.batches.1, List.drop_nil] at sole
          cases sole
        subst still
        refine ends.empties lane.signals.written lane.admits.edge framedE formedB unrun unseeded (fun item inside => ?_) concluded
        exact ended_empty framed.1 item inside
      exact fun item inside => by
        obtain ⟨old, member, -⟩ := Laws.Step.compact_items spec inside
        exact absurd member (none_ old)
  · exact {
      unframed := Proofs.Concurrency.Unframed.kept_phases.runOrder _ _ _ settled.2 beside.unframed counted batches keyed _ made
      unready := fun key scope trigger ordinal queued => by rw [committed.unsignalled] at queued; simp at queued
      once := Proofs.Concurrency.Sole.once_phases.runOrder _ _ _ settled.2 beside.once counted batches keyed _ made
      held := (Laws.Step.phases_held Proofs.Step.phases).runOrder _ _ _ settled.2 beside.held counted batches keyed _ made }

omit lane idles ends plain nested context in
/-- The reset state an input's clock moved: what the walk's opening reads of it. -/
theorem Handed.opened (plain : Proofs.Concurrency.Absence.Plain ctx.program) (nested : Laws.IL.ILNested ctx.program) {before start : State} {at? : Option Nat}
    (handed : Handed ctx before) (clocked : Step.advanceClock at? (reset before) = .ok start) :
    Proofs.Concurrency.Absence.Held ctx.program start ∧ Laws.Step.Between start ∧ Beside ctx.program start ∧ SoleOwners start ∧
      start.draft.offered = start.writes.length ∧ (∀ occurrence ∈ start.occurrences, occurrence.id.scope = occurrence.scope) := by
  have committed := handed.committed
  have beside := (handed.beside.reset committed).clocked clocked
  have between := Laws.Step.advanceClock_between (Laws.Step.reset_between committed) clocked
  have batch : start.batchSignals = [] := by rcases Laws.Step.advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> exact handed.unbatched
  exact ⟨beside.unframed.absence, between, beside, ((beside_extras plain nested).stands _ beside batch).owners,
    by rcases Laws.Step.advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> rfl,
    by rcases Laws.Step.advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> exact committed.keyed⟩

omit idles context in
/-- **An input on a running instance opens its closure at rest** from what the last commit handed on. -/
theorem Lane.enters (inputs : Inputs ctx Registry.hooks) {at? : Option Nat} {cause : Cause}
    {transition : State → Outcome} {before start moved : State}
    (loads : Waits.loads ∨ ∀ next, transition { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next → ∀ item fired, Picked Registry.hooks ctx { start with issuing := .ofRoot .input, issueNext := 0 } item fired →
      item ∈ itemList start.openItems → Step.fireItem Registry.hooks ctx item fired { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next →
        Valued subscriptions ctx item fired { start with issuing := .ofRoot .input, issueNext := 0 }) (handed : Handed ctx before) (running : before.status = .running)
    (runs : Laws.Step.RunsTransition Registry.hooks ctx transition) (clocked : Step.advanceClock at? (reset before) = .ok start)
    (stepped : Step.microStep Registry.hooks ctx (.ofRoot .input) cause none State.root transition start = .ok moved) :
    ((Proofs.Concurrency.Absence.Held ctx.program moved ∧ Laws.Step.Between moved) ∧ Rests ctx moved) ∧ Beside ctx.program moved := by
  obtain ⟨based, between, beside, sole, drained, keys⟩ := handed.opened plain nested clocked
  have first := Laws.Step.reset_inputStart handed.committed handed.rested clocked
  have byBody : ∀ {pick : Laws.Step.Pick} (keep : Program → State → Prop), Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites keep →
      Laws.Step.BodyPhases keep pick → keep ctx.program { start with issuing := .ofRoot .input, issueNext := 0 } →
      ∀ next, transition { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next → keep ctx.program next :=
    fun _ keeps keepPhases kept _ transitioned => Laws.Step.transition_keeps keeps keepPhases runs kept first transitioned
  have rests := lane.input ends absent_complete absent_phases.toClosurePhases inputs runs (before := reset before) loads
    ((handed.settled running).same rfl rfl rfl rfl rfl fun _ inside => inside) (handed.sorts.same rfl rfl rfl rfl)
    (Laws.Step.advanceClock_ok clocked) based between first drained sole stepped
  exact ⟨rests, beside.opens plain between byBody stepped⟩

/-- **An input on a running instance hands on what it was handed.** -/
theorem Lane.takes (loads : Waits.loads) (ready : Waits.loads → Waits.carries) (inputs : Inputs ctx Registry.hooks) {input : Input} {transition : State → Outcome} {before after : State} (handed : Handed ctx before)
    (runs : Laws.Step.RunsTransition Registry.hooks ctx transition) (ran : Step.onRunning Registry.hooks ctx input (some before) transition = .ok after) :
    Handed ctx after := by
  obtain ⟨state, start, moved, settled, present, running, clocked, stepped, settling, made⟩ := Laws.Step.onRunning_ok ran
  cases present
  obtain ⟨based, between, beside, sole, drained, keys⟩ := handed.opened plain nested clocked
  have committed := handed.committed
  have first := Laws.Step.reset_inputStart committed handed.rested clocked
  have framing := Proofs.Step.registered_framing
  have byBody : ∀ {pick : Laws.Step.Pick} (keep : Program → State → Prop), Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites keep →
      Laws.Step.BodyPhases keep pick → keep ctx.program { start with issuing := .ofRoot .input, issueNext := 0 } →
      ∀ next, transition { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next → keep ctx.program next :=
    fun _ keeps keepPhases kept _ transitioned => Laws.Step.transition_keeps keeps keepPhases runs kept first transitioned
  have seeded := Laws.Step.rested_seeded (ctx := ctx) framing.offers rfl
    (Laws.Step.tagged_of_covers (handed.beside.once.1).parkedIndexed) committed.keyed running handed.rested clocked
  exact lane.hands idles ends plain nested context ready based between (Laws.Step.reset_unqueued committed clocked) seeded keys byBody stepped
    (lane.enters ends plain nested inputs (.inl loads) handed running runs clocked stepped) settling made

omit idles nested context in
/-- **A new instance opens its closure at rest.** -/
theorem Lane.enters_start (roots : Roots ctx Registry.hooks) {payload : StartInput} {variables : List (String × Value)} {element : ElementId}
    {trigger : StartTrigger} {start moved : State}
    (clocked : Step.advanceClock payload.atMs ((State.initial payload.instanceId variables payload.businessKey).queueBatch (.ofRoot .seed)) = .ok start)
    (stepped : Step.microStep Registry.hooks ctx (.ofRoot .input) (.input .start) (some element) State.root (Step.beginRoot Registry.hooks ctx element trigger) start = .ok moved) :
    ((Proofs.Concurrency.Absence.Held ctx.program moved ∧ Laws.Step.Between moved) ∧ Rests ctx moved) ∧ Beside ctx.program moved := by
  have beside := (Beside.fresh (program := ctx.program) payload.instanceId variables payload.businessKey).clocked clocked
  have between := Laws.Step.advanceClock_between (Proofs.State.initial_between payload.instanceId variables payload.businessKey).1 clocked
  obtain ⟨empty, bare, drained, unheld, sorts⟩ := fresh_bare (ctx := ctx) _ _ _ clocked
  exact ⟨lane.began ends absent_complete absent_phases.toClosurePhases roots beside.unframed.absence between empty bare drained sorts unheld stepped,
    beside.opens plain between (fun _ keeps keepPhases kept _ begun => Laws.Step.beginRoot_keeps keeps keepPhases Proofs.State.stateFacts kept begun) stepped⟩

/-- **A new instance hands the next input a state that has all of it.** -/
theorem Lane.starts_handed (ready : Waits.loads → Waits.carries) (roots : Roots ctx Registry.hooks) {payload : StartInput} {variables : List (String × Value)} {element : ElementId} {trigger : StartTrigger}
    {start moved after : State} {settled : State × Step.RunLog} {fuel bound : Nat}
    (clocked : Step.advanceClock payload.atMs ((State.initial payload.instanceId variables payload.businessKey).queueBatch (.ofRoot .seed)) = .ok start)
    (stepped : Step.microStep Registry.hooks ctx (.ofRoot .input) (.input .start) (some element) State.root (Step.beginRoot Registry.hooks ctx element trigger) start = .ok moved)
    (settling : Step.settleFrom Registry.hooks ctx fuel bound (.ofRoot .input) start moved = .ok settled)
    (made : Step.orderJournal ctx.program.options.branchSchedule start (.ok settled) = .ok after) : Handed ctx after := by
  have facts := Proofs.State.stateFacts
  have beside := (Beside.fresh (program := ctx.program) payload.instanceId variables payload.businessKey).clocked clocked
  have fresh := Proofs.State.initial_between payload.instanceId variables payload.businessKey
  have between := Laws.Step.advanceClock_between fresh.1 clocked
  have byBody : ∀ {pick : Laws.Step.Pick} (keep : Program → State → Prop), Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites keep →
      Laws.Step.BodyPhases keep pick → keep ctx.program { start with issuing := .ofRoot .input, issueNext := 0 } →
      ∀ next, Step.beginRoot Registry.hooks ctx element trigger { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next → keep ctx.program next :=
    fun _ keeps keepPhases kept _ begun => Laws.Step.beginRoot_keeps keeps keepPhases facts kept begun
  exact lane.hands idles ends plain nested context ready beside.unframed.absence between (Laws.Step.initial_unqueued clocked) (Laws.Step.initial_seeded clocked)
    (by rcases Laws.Step.advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> exact fresh.2) byBody stepped
    (lane.enters_start ends plain roots clocked stepped) settling made

end Input

/-! ## From admission to what the walk assumes -/

section Wiring

open Kernel.Laws.AdmissionRegistry (StageOne)
open Kernel.Laws.Admission.Subscriptions (Read)

/-- A context the interpreter builds over the registered hooks for a program of stage one: whose catches, starts and Simple Booleans it answers. -/
structure Wired (ctx : Ctx) : Prop where
  stage : StageOne ctx.program
  catches : ctx.catches = Feature.Subscriptions.catches
  eventStart : ctx.eventStart = fun payload => (Feature.Scopes.eventStart payload).map fun (start, declared) =>
    (start, Feature.Subscriptions.startInterrupts start declared)
  boolean : ∀ context body, ctx.evaluate context (.simpleBoolean body) = .value (.bool (Feature.Data.simpleBoolean context.variables body))
  literal : ∀ context value, ctx.evaluate context (.literal value) = .value value
  declared : Laws.Hooks.Declared ctx

/-- Data's evaluators with fixed answers read the names a text declares alone. -/
theorem declared_answered {answers : Answers} (evaluates : ctx.evaluate = fun reads => Feature.Data.evaluate { reads with answers })
    (constructs : ctx.construct = fun reads => Feature.Data.construct Feature.Data.evaluate { reads with answers }) : Laws.Hooks.Declared ctx :=
  ⟨fun {context _ _} same => by rw [evaluates]; exact Laws.Data.evaluate_reads (context := { context with answers }) same,
    fun {context _ _} same => by rw [constructs]; exact Laws.Data.construct_reads (context := { context with answers }) same⟩

/-- Every context an input's closure runs in is one. -/
theorem wired_input {program : Program} (stage : StageOne program) {before : Option State} {input : Input} :
    Wired (Laws.Step.inputCtx Registry.hooks program before input) where
  stage := by rw [Laws.Step.inputCtx_program]; exact stage
  catches := by rw [(Laws.Step.inputCtx_queries ..).1, Laws.Registry.hooks_catches]
  eventStart := by rw [(Laws.Step.inputCtx_queries ..).2, Laws.Registry.hooks_eventStart]
  boolean context body := by
    have kept : ∀ (ctx : Ctx) chain resumed, (Step.withTakeOrder ctx before chain resumed).evaluate = ctx.evaluate := fun ctx chain resumed => by
      obtain ⟨_, same⟩ := Laws.Step.withTakeOrder_cases ctx before chain resumed
      rw [same]
    cases input <;> simp only [Laws.Step.inputCtx, kept, Step.issuerContext, Step.context, Registry.hooks, Feature.Data.evaluate]
  literal context value := by
    have kept : ∀ (ctx : Ctx) chain resumed, (Step.withTakeOrder ctx before chain resumed).evaluate = ctx.evaluate := fun ctx chain resumed => by
      obtain ⟨_, same⟩ := Laws.Step.withTakeOrder_cases ctx before chain resumed
      rw [same]
    cases input <;> simp only [Laws.Step.inputCtx, kept, Step.issuerContext, Step.context, Registry.hooks, Feature.Data.evaluate]
  declared := by
    have evaluates : ∀ (ctx : Ctx) chain resumed, (Step.withTakeOrder ctx before chain resumed).evaluate = ctx.evaluate := fun ctx chain resumed => by
      obtain ⟨_, same⟩ := Laws.Step.withTakeOrder_cases ctx before chain resumed
      rw [same]
    have constructs : ∀ (ctx : Ctx) chain resumed, (Step.withTakeOrder ctx before chain resumed).construct = ctx.construct := fun ctx chain resumed => by
      obtain ⟨_, same⟩ := Laws.Step.withTakeOrder_cases ctx before chain resumed
      rw [same]
    refine declared_answered (answers := Step.inputAnswers input) ?_ ?_ <;> cases input <;>
      simp only [Laws.Step.inputCtx, evaluates, constructs, Step.issuerContext, Step.context, Registry.hooks]

/-- Inputs are unavailable only by a Data Association whose source fails. -/
theorem unavailable_mapping {context : EvalContext} {mappings : List Mapping} (unavailable : ctx.evaluateMappings context mappings = .ok none) :
    ∃ mapping ∈ mappings, mapping.dialect = .dataAssociation ∧ ∃ code, ctx.evaluateSource context mapping.source = .failure code := by
  unfold Ctx.evaluateMappings Ctx.evaluateMappingsWith at unavailable
  obtain ⟨⟨made, available⟩, folded, unavailable⟩ := Laws.ok_bind unavailable
  dsimp only at unavailable
  split at unavailable
  · cases unavailable
  rename_i missing
  have walk : ∀ (rest : List Mapping) (start : List (String × Value) × Bool), (∀ mapping ∈ rest, mapping ∈ mappings) → start.2 = true →
      rest.foldlM (init := start) (fun (made, available) mapping =>
        match ctx.evaluateSource context mapping.source with
        | .value value => .ok (made ++ [(mapping.target, value)], available)
        | .unsupported code => .error (.unsupported code)
        | .request request => .error (.request request)
        | .failure code =>
          match mapping.dialect with
          | .dataAssociation => .ok (made, false)
          | .ioParameter => .error (.rolledBack code)
          | .callVariable => .ok (made ++ [(mapping.target, .null .untyped)], available)) = Except.ok (ε := Failure) (made, available) →
      ∃ mapping ∈ mappings, mapping.dialect = .dataAssociation ∧ ∃ code, ctx.evaluateSource context mapping.source = .failure code := by
    intro rest
    induction rest with
    | nil => intro start _ open_ ran; cases ran; exact absurd open_ missing
    | cons mapping rest ih =>
      intro start within open_ ran
      rw [List.foldlM_cons] at ran
      obtain ⟨next, stepped, ran⟩ := Laws.ok_bind ran
      have later := fun {next : List (String × Value) × Bool} (still : next.2 = true) ran => ih next (fun other inside => within other (.tail _ inside)) still ran
      dsimp only at stepped
      split at stepped
      · cases stepped; exact later (by exact open_) ran
      · cases stepped
      · cases stepped
      · split at stepped
        · exact ⟨mapping, within _ (.head _), ‹_›, _, ‹_›⟩
        · cases stepped
        · cases stepped; exact later (by exact open_) ran
  exact walk mappings ([], true) (fun _ inside => inside) rfl folded

theorem event_of {element : Element} {header : Header} {payload : EventPayload} (typed : element.event? = some (header, payload)) :
    element = .event header payload := by
  cases element <;> simp_all [Element.event?]

theorem catch_of {payload : EventPayload} {subscription : Subscription} (caught : payload.catch? = some subscription) :
    payload.role = .catch subscription := by
  unfold EventPayload.catch? at caught
  split at caught <;> simp_all

theorem kind_of {payload : ScopePayload} {start : Subscription} {declared : Bool} (starts : Feature.Scopes.eventStart payload = some (start, declared)) :
    payload.kind.start? = some start := by
  unfold Feature.Scopes.eventStart at starts
  split at starts
  · rename_i kind
    rw [kind]; cases starts; rfl
  · cases starts
  · cases starts

variable (wired : Wired ctx)
include wired

theorem Wired.options : ctx.program.options = Laws.Admission.Profile.standards ctx.program.options :=
  Laws.AdmissionRegistry.standards_of_admit wired.stage.admitted wired.stage.invariant

theorem Wired.edge : ctx.program.options.conditionalRetrigger = .edge := by rw [wired.options]; rfl

theorem Wired.reads {element : Element} (member : element ∈ ctx.program.elements) :
    (∀ envelope, element.envelope? = some envelope → ∀ boundary ∈ envelope.boundaries, Read ctx.program.options boundary.subscription) ∧
    (∀ header payload subscription, element.event? = some (header, payload) → payload.catch? = some subscription → Read ctx.program.options subscription) ∧
    ∀ header payload start, element.scope? = some (header, payload) → payload.kind.start? = some start → Read ctx.program.options start :=
  Laws.AdmissionRegistry.read_of_admit wired.stage.admitted Laws.Step.envelope?_some event_of catch_of Laws.Step.scope?_some Laws.Step.start?_some
    Laws.Scopes.eventSubProcess_of_start? member

/-- A started scope's subscription is the one its kind carries. -/
theorem Wired.starts {payload : ScopePayload} {start : Subscription × Bool} (starts : ctx.eventStart payload = some start) :
    payload.kind.start? = some start.1 := by
  rw [wired.eventStart] at starts
  obtain ⟨⟨carried, declared⟩, scoped_, rfl⟩ := Option.map_eq_some_iff.mp starts
  exact kind_of scoped_

/-- **Every subscription the walk looks up by an element is one admission read.** -/
theorem Wired.subscribed {element : ElementId} {subscription : Subscription} (found : Kernel.subscription? ctx element = some subscription) :
    Read ctx.program.options subscription := by
  unfold Kernel.subscription? at found
  split at found
  · rename_i host boundary located
    cases found
    obtain ⟨member, envelope, has, inside, -⟩ := Laws.IL.boundary?_declared located
    exact (wired.reads member).1 envelope has boundary inside
  · dsimp only at found
    rw [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff] at found
    rcases found with caught | ⟨-, started⟩
    · obtain ⟨⟨header, payload⟩, evented, caught⟩ := Option.bind_eq_some_iff.mp caught
      obtain ⟨host, located, evented⟩ := Option.bind_eq_some_iff.mp evented
      exact (wired.reads (Laws.IL.element?_mem located)).2.1 header payload _ evented caught
    · obtain ⟨⟨header, payload⟩, scope, started⟩ := Option.bind_eq_some_iff.mp started
      obtain ⟨host, located, scope⟩ := Option.bind_eq_some_iff.mp scope
      obtain ⟨parent, -, located⟩ := Option.bind_eq_some_iff.mp located
      obtain ⟨start, starts, rfl⟩ := Option.map_eq_some_iff.mp started
      exact (wired.reads (Laws.IL.element?_mem located)).2.2 header payload _ scope (wired.starts starts)

theorem Wired.condition {element : ElementId} {trigger : ConditionTrigger} (found : conditionOf? ctx element = some trigger) :
    (trigger.variableName = none ∧ trigger.variableEvents = []) ∧ ∃ body, trigger.condition = .simpleBoolean body := by
  obtain ⟨subscription, subscribed, conditional⟩ := Option.bind_eq_some_iff.mp found
  have read := wired.subscribed subscribed
  have plain := read.unfiltered wired.edge _ conditional
  exact ⟨⟨Option.isNone_iff_eq_none.mp plain.1, List.isEmpty_iff.mp plain.2⟩, read.boolean (by rw [wired.options]; rfl) _ conditional⟩

/-- A catch admission read writes nothing: no catch variable is admitted (`event.catchVariable`). -/
theorem Wired.silent {subscription : Subscription} (read : Read ctx.program.options subscription) : Silent ctx subscription.trigger := by
  intro raised caught found
  have refused : ctx.program.options.errorCatchVariables = .refused := by rw [wired.options]; rfl
  rw [wired.catches] at found
  unfold Feature.Subscriptions.catches at found
  split at found
  · rename_i catcher kind
    obtain ⟨⟨code, message⟩, -, ranked⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rank, -, made⟩ := Option.bind_eq_some_iff.mp ranked
    cases made
    simp only [(read.uncoded refused _ kind).1, (read.uncoded refused _ kind).2, Feature.Subscriptions.caughtVariable, Option.toList_none, List.map_nil,
      List.append_nil]
  · rename_i catcher kind
    obtain ⟨code, -, ranked⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rank, -, made⟩ := Option.bind_eq_some_iff.mp ranked
    cases made
    simp only [read.unescalated refused _ kind, Feature.Subscriptions.caughtVariable, Option.toList_none, List.map_nil]
  · split at found
    · cases found; rfl
    · cases found
  all_goals cases found

omit wired in
theorem activity_member {id : ElementId} {header : Header} {payload : ActivityPayload} (found : (ctx.program.element? id).bind (·.activity?) = some (header, payload)) :
    Element.activity header payload ∈ ctx.program.elements := by
  obtain ⟨element, located, typed⟩ := Option.bind_eq_some_iff.mp found
  exact Laws.Step.activity?_some typed ▸ Laws.IL.element?_mem located

/-- **What the walk asks of admission holds of every program of stage one.** -/
theorem Wired.names : Names ctx where
  unbound id located := by
    cases found : ctx.program.boundary? id with
    | none => rfl
    | some pair =>
      obtain ⟨member, envelope, has, inside, named⟩ := Laws.IL.boundary?_declared (host := pair.1) (boundary := pair.2) found
      have absent := (Laws.Admission.Flow.ids_of_references (Laws.AdmissionRegistry.references_of_admit wired.stage.admitted)).2.2 _ member _ has _ inside
      rw [named] at absent; rw [absent] at located; cases located
  named := (Laws.AdmissionRegistry.canonical_of_admit wired.stage.admitted).element
  bounded host member envelope has boundary inside := by
    have references := Laws.AdmissionRegistry.references_of_admit wired.stage.admitted
    obtain ⟨⟨host', found⟩, located⟩ := Option.isSome_iff_exists.mp (Laws.IL.boundary?_isSome member has inside)
    obtain ⟨member', envelope', has', within', same⟩ := Laws.IL.boundary?_declared located
    obtain ⟨rfl, rfl⟩ := Laws.Admission.Flow.boundaryIds_of_references references _ member' _ member _ _ has' has _ within' _ inside same
    exact located

theorem Wired.admits : Admits ctx where
  edge := wired.edge
  plain := ⟨fun _ _ found => (wired.condition found).1, wired.declared⟩
  apart := {
    ids := (Laws.Admission.Flow.ids_of_references (Laws.AdmissionRegistry.references_of_admit wired.stage.admitted)).1
    listed := fun _ => Laws.Admission.Scopes.membership_nodup (Laws.AdmissionRegistry.membership_of_admit wired.stage.admitted)
    names := wired.names }
  unbound := wired.names.unbound
  unmapped id header payload found framed := by
    unfold Feature.Work.instanceFrames at framed
    simp only [Bool.and_eq_true] at framed
    exact Laws.AdmissionRegistry.loopInputs_of_admit wired.stage.admitted wired.stage.invariant (activity_member found) framed.1.1
  named := wired.names.named
  unpropertied id header payload found task isUser := Laws.AdmissionRegistry.unpropertied_of_admit wired.stage.admitted (activity_member found) isUser
  unmarked id stands terminates := by
    obtain ⟨header, payload, found, role⟩ := terminates
    obtain ⟨element, located, evented⟩ := Option.bind_eq_some_iff.mp found
    rw [located, Option.any_some] at stands
    exact Laws.AdmissionRegistry.unterminated_of_admit wired.stage.admitted Laws.Step.marks_of_event (Laws.IL.element?_mem located) stands evented
      (by simp only [EventPayload.throw?, role])
  ordered := wired.stage.invariant
  uncounted := by rw [wired.options]; rfl
  unstood process listed start found := by
    rw [Laws.IL.calledStart?_eq] at found
    obtain ⟨child, inside, picked⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨⟨header, payload⟩, typed, picked⟩ := Option.bind_eq_some_iff.mp picked
    dsimp only at picked
    split at picked
    · cases picked
      obtain ⟨id, lists, located⟩ := Laws.IL.mem_processChildren_found inside
      have parentless := Laws.Admission.Scopes.membership_called (Laws.AdmissionRegistry.membership_of_admit wired.stage.admitted) listed lists located
      have named := Laws.IL.element?_header located
      cases Laws.Step.start?_some typed
      have unmarked := Laws.AdmissionRegistry.calledUnstood_of_admit wired.stage.admitted listed (Laws.IL.element?_mem located) parentless
        (by rw [show start.id = id from named]; exact lists)
      unfold Program.startStands
      rw [show start.id = id from named, located, Option.any_some, typed, Option.any_some]
      exact unmarked
    · cases picked

theorem Wired.raises : Raises ctx Registry.propagationHooks where
  mapped := by simp only [Registry.propagationHooks]
  drops := by simp only [Registry.propagationHooks]
  unmapped := by rw [wired.options]; rfl
  uncalled := by rw [wired.options]; rfl
  undetoured := by rw [wired.options]; rfl
  contained := by unfold Feature.Propagation.propagatesFromHandler; rw [wired.options]; rfl
  boundaries element boundary inside := by
    unfold Feature.Propagation.boundariesOf at inside
    cases found : (ctx.program.element? element).bind (·.envelope?) with
    | none => rw [found] at inside; cases inside
    | some envelope =>
      rw [found] at inside
      obtain ⟨host, located, has⟩ := Option.bind_eq_some_iff.mp found
      have member := Laws.IL.element?_mem located
      exact ⟨Laws.AdmissionRegistry.boundaryMarks_of_admit wired.stage.admitted member has _ inside, wired.silent ((wired.reads member).1 _ has _ inside)⟩
  starts state occurrence start inside := by
    unfold Feature.Propagation.eventSubProcesses Feature.Propagation.startsOf at inside
    obtain ⟨child, among, made⟩ := List.mem_filterMap.mp inside
    obtain ⟨⟨header, payload⟩, scope, made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨began, starts, rfl⟩ := Option.map_eq_some_iff.mp made
    have member : child ∈ ctx.program.elements := by
      rcases Laws.State.childrenOf_mem among with ⟨_, _, listed⟩ | ⟨_, listed⟩
      · exact Laws.IL.mem_processChildren listed
      · exact Laws.IL.mem_children listed
    exact wired.silent ((wired.reads member).2.2 _ _ _ scope (wired.starts starts))

omit wired in
theorem signals_registered (bare : ctx.program.options.signalPayload = .none) : Signals ctx Registry.hooks Registry.subscriptionsHooks Registry.workHooks Registry.propagationHooks where
  trigger := Laws.Registry.hooks_trigger
  flow := Laws.Registry.subscriptionsHooks_standBefore
  activities := Laws.Registry.hooks_triggerActivity
  raise := by simp only [Registry.hooks]
  written := Laws.Registry.hooks_written
  remove := Laws.Registry.hooks_removeVariables
  bare := bare

theorem Wired.mute (event : ListenerEvent) (root : ScopeOccurrenceId) (s : State) : Registry.hooks.processListen ctx event root s = .ok s := by
  have unheard := Laws.AdmissionRegistry.unheard_of_admit wired.stage.admitted
  rw [Laws.Registry.hooks_processListen]
  exact Laws.Listeners.processListen_silent unheard.1 unheard.2

theorem Wired.begins : Begins ctx Registry.hooks Registry.workHooks where
  openBegun := Laws.Registry.hooks_openBegun
  evaluateRoot := Laws.Registry.hooks_evaluateRoot
  arriveStart := Laws.Registry.hooks_arriveStart
  enterActivity := Laws.Registry.hooks_enterActivity
  openTimers := Laws.Registry.hooks_openTimers
  behaveActivity := Laws.Registry.hooks_behaveActivity
  openCalled := Laws.Registry.workHooks_openCalled
  opensArms := Laws.Registry.hooks_opensArms
  arriveGateway := Laws.Registry.hooks_arriveGateway
  arriveLink := Laws.Registry.hooks_arriveLink
  enterEvent := Laws.Registry.hooks_enterEvent
  openCatch := Laws.Registry.hooks_openCatch
  behaveCatch := Laws.Registry.hooks_behaveCatch
  enterSubProcess := Laws.Registry.hooks_enterSubProcess
  behaveSubProcess := Laws.Registry.hooks_behaveSubProcess
  standBefore := Laws.Registry.hooks_standBefore
  enterBody := Laws.Registry.hooks_enterBody
  behaveBody := Laws.Registry.hooks_behaveBody
  arriveThrow := Laws.Registry.hooks_arriveThrow
  unheard := wired.mute

theorem Wired.pipeline : Pipeline Registry.hooks ctx where
  leave := Laws.Registry.hooks_leave
  begun := Laws.Registry.hooks_evaluateBegun
  taken := Laws.Registry.hooks_evaluateTaken
  write := Laws.Registry.hooks_writeOutputs
  completed := Laws.Registry.hooks_completed
  outflow := Laws.Registry.hooks_outflow
  instanceCompleted := Laws.Registry.hooks_instanceCompleted
  instanceEnded := Laws.Registry.hooks_instanceEnded
  handlerCompleted := Laws.Registry.hooks_handlerCompleted
  handlerEnded := Laws.Registry.hooks_handlerEnded
  silent _ _ _ _ := by rw [Laws.Registry.hooks_listen]; exact Laws.Listeners.listen_silent (Laws.AdmissionRegistry.silent_of_admit wired.stage.admitted)

theorem Wired.idles : Idles ctx Registry.hooks Registry.workHooks where
  scope := Laws.Registry.hooks_completeScope
  call := Laws.Registry.hooks_completeCall
  body := Laws.Registry.hooks_completeBody
  unlistened process listed event root s t ran := by
    rw [Laws.Registry.workHooks_calledListen] at ran
    unfold Feature.Listeners.calledListen Feature.Listeners.listenProcess at ran
    simp only [(Laws.AdmissionRegistry.unheard_of_admit wired.stage.admitted).2 process listed, List.filter_nil, Feature.Listeners.runAt] at ran
    exact (Except.ok.inj ran).symm
  untaken flow scope source s taken listened ran := by
    rw [Laws.Registry.hooks_take, Laws.Listeners.take_silent (Laws.AdmissionRegistry.takeSilent_of_admit wired.stage.admitted)] at ran
    cases ran; exact ⟨rfl, rfl⟩

theorem Wired.concludes : Concludes Registry.hooks Proofs.Step.registeredWrites ctx where
  uncalled _ _ _ ran := by
    rw [Laws.Registry.hooks_cancelled] at ran
    refine Laws.Listeners.cancelledEnds_silent (Laws.AdmissionRegistry.silent_of_admit wired.stage.admitted) (fun element process called => ?_) ran
    obtain ⟨_, _, resolved⟩ := Laws.Registry.listenersHooks_calledProcess called
    exact (Laws.AdmissionRegistry.unheard_of_admit wired.stage.admitted).2 _ (Laws.Work.calledProcess_mem resolved)
  unheard _ _ _ _ ran := by rw [wired.mute] at ran; exact (Except.ok.inj ran).symm
  framing := Proofs.Step.registered_framing

theorem Wired.inputs : Inputs ctx Registry.hooks where
  user := Laws.Registry.hooks_completeUserTask
  update := Laws.Registry.hooks_updateUserTask
  effect := Laws.Registry.hooks_effectResult
  retry := Laws.Registry.hooks_retryIncident
  retries := Laws.Registry.hooks_setJobRetries
  cancel := Laws.Registry.hooks_cancelIncidentProcess
  localValues := by rw [wired.options]; rfl
  submission := by rw [wired.options]; rfl
  failure := by rw [wired.options]; rfl
  unmapped := by rw [wired.options]; rfl
  unscripted id header payload found := by
    have unscripted := (Laws.AdmissionRegistry.work_of_admit wired.stage.admitted wired.stage.invariant (activity_member found)).1
    cases kind : payload.work with
    | script work => exact absurd kind (unscripted work)
    | _ => unfold Work.reader?; rfl
  undefined id header payload found declared named := by
    obtain ⟨work, service, named⟩ := Option.bind_eq_some_iff.mp named
    have kind : payload.work = .service work := by
      unfold Work.service? at service
      split at service <;> simp_all
    exact (Laws.AdmissionRegistry.work_of_admit wired.stage.admitted wired.stage.invariant (activity_member found)).2 work kind declared named
  delivered := Laws.Registry.hooks_delivered
  mapped := by rw [wired.options]; rfl
  unheld element header payload scope subscription interrupting start outputs := by
    intro header' payload' again context unavailable
    rw [scope] at again; cases again
    obtain ⟨mapping, inside, associates, code, failed⟩ := unavailable_mapping unavailable
    obtain ⟨found, located, typed⟩ := Option.bind_eq_some_iff.mp scope
    have member := Laws.IL.element?_mem located
    have shaped := Laws.Step.scope?_some typed
    obtain ⟨body, source, reads⟩ := Laws.AdmissionRegistry.scopeAssociation_of_admit wired.stage.admitted wired.stage.invariant (shaped ▸ member) inside associates
    rw [source, Laws.Hooks.evaluateSource_expression] at failed
    rcases reads with ⟨name, rfl⟩ | ⟨condition, rfl⟩ | ⟨value, rfl⟩
    · have silent := Laws.AdmissionRegistry.heldSilent_of_admit wired.stage.admitted wired.stage.invariant member
        ⟨by rw [shaped]; rfl, .inl ⟨mapping, .inl (by rw [shaped]; exact inside), associates, .inr (by rw [source, Laws.IL.variableSource_names]; nofun)⟩⟩ typed (wired.starts start)
      exact outputs (Laws.IL.outputs_of_catchWrites silent)
    · rw [wired.boolean] at failed; cases failed
    · rw [wired.literal] at failed; cases failed
  timeless element trigger found context atMs := by
    obtain ⟨body, condition⟩ := (wired.condition found).2
    rw [condition, wired.boolean, wired.boolean]

theorem Wired.roots : Roots ctx Registry.hooks where
  openRoot := Laws.Registry.hooks_openRoot
  unarmed start stands child among id starts := by
    cases conditional : conditionOf? ctx id with
    | none => rfl
    | some trigger =>
      exfalso
      obtain ⟨header, payload, triggered, scope, began, begins⟩ := starts
      have rooted := stands
      unfold Program.standingStart? at rooted
      obtain ⟨own, rootStart⟩ := Option.isSome_iff_exists.mp rooted
      obtain ⟨element, inside, picked⟩ := List.exists_of_findSome?_eq_some (Option.eq_some_of_filter_eq_some rootStart)
      obtain ⟨⟨own, carried⟩, typed, picked⟩ := Option.bind_eq_some_iff.mp picked
      dsimp only at picked
      split at picked
      case isFalse => cases picked
      rename_i named
      have shape := Laws.Step.start?_some typed
      have named : element.header.id = start := by rw [shape]; exact beq_iff_eq.mp named
      have placed := List.mem_filter.mp inside
      simp only [Option.isNone_none, Bool.true_and, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at placed
      have subscribed : Kernel.subscription? ctx id = some triggered.1 := wired.names.start (Laws.IL.mem_children among) scope began begins
      refine Laws.AdmissionRegistry.unarmed_of_admit wired.stage.admitted wired.stage.invariant placed.1 (by unfold Laws.Flow.DefersArming; rw [named]; exact stands)
        (.enters child) (.root ⟨by rw [typed]; rfl, placed.2.1, placed.2.2⟩ (subscription := triggered.1) ?_ ⟨header, payload, scope, wired.starts began⟩ ?_)
      · unfold Program.siblings
        rw [placed.2.1]
        have none_ : ctx.program.processes.find? (·.children.contains element.header.id) = none := by
          have out := placed.2.2
          unfold Program.inCalledProcess at out
          rw [List.find?_eq_none]; exact fun process listed holds => by
            rw [List.any_eq_false] at out; exact out process listed holds
        rw [none_]; exact among
      · unfold Laws.Flow.Conditional
        rw [conditionOf?, subscribed, Option.bind_some] at conditional
        rw [conditional]; rfl

omit wired in
theorem lawful : Lawful ctx Laws.State.Settled where
  work := Proofs.Step.registeredOps_wellFormed.work _
  scopes := Proofs.Step.registeredOps_wellFormed.scopes _
  flow := Proofs.Step.registeredOps_wellFormed.flow _
  join := Proofs.Step.registeredOps_wellFormed.join _
  ends formed settled := endable_of formed settled.1 settled.2.1
  starts := Proofs.Step.registeredOps_wellFormed.starts _
  propagation := Proofs.Step.registeredOps_wellFormed.propagation _
  multi := (Proofs.Step.registeredOps_wellFormed.multiInstance _).toMultiInstanceOps

theorem Wired.plain : Proofs.Concurrency.Absence.Plain ctx.program :=
  Proofs.Concurrency.Absence.plain_of wired.stage.uncompensated (by rw [wired.options]; intro same; cases same)

theorem Wired.nested : Laws.IL.ILNested ctx.program :=
  Laws.AdmissionRegistry.ilNested_of_admit wired.stage.admitted fun _ => Laws.Step.activity?_scope?

/-- **The walk's premises hold of the registered hooks and every program of stage one.** -/
theorem Wired.lane : Lane ctx Proofs.Concurrency.Absence.Held .free Registry.hooks Proofs.Step.registeredWrites Registry.workHooks Registry.subscriptionsHooks
    Registry.propagationHooks Laws.State.Settled where
  implies _ _ held := held.1
  phases := Proofs.Concurrency.Absence.absent_phases.toClosurePhases.toBodyPhases
  pipes := Proofs.Concurrency.Absence.absent_pipeline Proofs.Step.pipelinePhases
  contract := Proofs.Concurrency.Absence.absent_contract
  pipeline := wired.pipeline
  begins := wired.begins
  signals := signals_registered (by rw [wired.options]; rfl)
  admits := wired.admits
  raises := wired.raises
  laws := lawful
  unheld _ held scope := Proofs.Concurrency.Absence.no_holder held.1 (held.2 wired.plain) scope

end Wiring

/-! ## Every committed input of every program of stage one -/

end Moded

section Final

local instance : Waits := .all

open Kernel.Laws.AdmissionRegistry (StageOne)

/-- Two contexts one program's inputs run in look up the same conditions. -/
theorem Wired.sameCondition {ctx' : Ctx} (wired : Wired ctx) (wired' : Wired ctx') (same : ctx'.program = ctx.program) (id : ElementId) :
    conditionOf? ctx' id = conditionOf? ctx id := by
  unfold conditionOf? Kernel.subscription?
  rw [same, wired'.eventStart, wired.eventStart]

theorem sorts_across {ctx' : Ctx} (program : ctx'.program = ctx.program) (starts : ctx'.eventStart = ctx.eventStart)
    (quiet : allSignals s = []) (sorts : Sorts ctx s) : Sorts ctx' s where
  signals signal inside := by rw [quiet] at inside; cases inside
  stood item inside detail job reruns := by
    unfold Terminates; rw [program]; exact sorts.stood item inside detail job reruns
  undeferred := sorts.undeferred
  starts item inside site := by
    obtain ⟨child, member, header, payload, triggered, scope, began, begins⟩ := sorts.starts item inside site
    exact ⟨child, program ▸ member, header, payload, triggered, scope, by rw [starts]; exact began, by unfold startEvent? at begins ⊢; rw [program]; exact begins⟩
  single := sorts.single
  unhung := sorts.unhung
  lasting := sorts.lasting
  silent := sorts.silent
  heard item inside detail is := by
    unfold Kernel.subscription?; rw [program, starts]; exact sorts.heard item inside detail is

/-- **What one input hands on, the next one takes in its own context**: a committed state queues nothing, so its conditions are accurate, and
an admitted condition reads variables alone, whoever issues the input that reads it. -/
theorem Handed.across {ctx' : Ctx} (wired : Wired ctx) (wired' : Wired ctx') (same : ctx'.program = ctx.program) (handed : Handed ctx s) :
    Handed ctx' s := by
  have quiet : allSignals s = [] := by
    simp only [allSignals, handed.committed.unsignalled, handed.unbatched]; rfl
  refine ⟨fun running item inside trigger condition => .inl ?_, sorts_across same (by rw [wired.eventStart, wired'.eventStart]) quiet handed.sorts,
    same ▸ handed.beside, handed.committed, handed.unbatched, same ▸ handed.rested⟩
  have condition : conditionOf? ctx item.element = some trigger := by rw [← wired.sameCondition wired' same]; exact condition
  rcases (handed.settled running).quiet quiet item inside trigger condition with other | ⟨detail, value, kind, last, reads⟩
  · exact .inl other
  refine .inr ⟨detail, value, kind, last, ?_⟩
  obtain ⟨body, simple⟩ := (wired.condition condition).2
  unfold predicateHolds at reads ⊢
  rw [simple, wired.boolean] at reads
  rw [simple, wired'.boolean, same]
  exact reads

/-- **Between inputs**: what `s` holds for whichever input of `program` comes next. -/
def Rested (program : Program) (s : State) : Prop := ∀ ctx, Wired ctx → ctx.program = program → Handed ctx s

theorem Handed.rests (wired : Wired ctx) (handed : Handed ctx s) : Rested ctx.program s := fun _ wired' same => handed.across wired wired' same

/-- An input's closure runs every unit in the one context the input fixes (`Laws.Step.settleCtx_orderInvariant`). -/
theorem input_context {program : Program} (stage : StageOne program) (before : Option State) (input : Input) (log : Step.RunLog) (state : State) :
    Step.settleCtx (Laws.Step.inputCtx Registry.hooks program before input) log state = Laws.Step.inputCtx Registry.hooks program before input := by
  rw [Laws.Step.inputCtx_orderInvariant stage.invariant]
  exact Laws.Step.settleCtx_orderInvariant stage.invariant

/-- **Q3, over the interpreter**: a start of a program of stage one, and every input that commits from what the last one left, leaves every open
condition of a running instance accurate, with everything the next input reads. -/
theorem step_rests {program : Program} (stage : StageOne program) {before : Option State} {input : Input} {after : State}
    (entry : ∀ state, before = some state → Rested program state) (ran : Step.step Registry.hooks program before input = .ok after) :
    Rested program after := by
  rcases Laws.Step.step_ok ran with ⟨payload, rfl, rfl, started⟩ | ⟨running, transition, runs, ran⟩
  · obtain ⟨start, initial, moved, settled, clocked, stepped, settling, made, -⟩ := started.ran
    have wired := wired_input stage (before := none) (input := .start payload)
    have handed := wired.lane.starts_handed wired.idles wired.concludes wired.plain wired.nested (input_context stage none _) (fun _ => trivial) wired.roots clocked stepped settling made
    rw [← Laws.Step.inputCtx_program (hooks := Registry.hooks) (program := program) (before := none) (input := .start payload)]
    exact handed.rests wired
  · have wired := wired_input stage (before := before) (input := input)
    obtain ⟨state, _, _, _, present, -⟩ := Laws.Step.onRunning_ok ran
    subst present
    have handed := wired.lane.takes wired.idles wired.concludes wired.plain wired.nested (input_context stage _ _) trivial (fun _ => trivial) wired.inputs
      (entry state rfl _ wired Laws.Step.inputCtx_program) runs ran
    rw [← Laws.Step.inputCtx_program (hooks := Registry.hooks) (program := program) (before := some state) (input := input)]
    exact handed.rests wired

/-- A state some run of `program` commits. -/
inductive Commits (program : Program) : State → Prop where
  | start {input : Input} {after : State} : Step.step Registry.hooks program none input = .ok after → Commits program after
  | input {before after : State} {input : Input} : Commits program before → Step.step Registry.hooks program (some before) input = .ok after →
      Commits program after

/-- **Every state a run of a program of stage one commits hands on what the next input reads.** -/
theorem commits_rest {program : Program} (stage : StageOne program) (commits : Commits program s) : Rested program s := by
  induction commits with
  | start ran => exact step_rests stage (fun _ none_ => by cases none_) ran
  | input _ ran ih => exact step_rests stage (fun _ present => by cases present; exact ih) ran

/-- **Every condition a committed running instance leaves open is accurate**, read by any later input. -/
theorem commits_accurate {program : Program} (stage : StageOne program) (commits : Commits program s) (running : s.status = .running)
    {ctx : Ctx} (wired : Wired ctx) (same : ctx.program = program) :
    ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger → Accurate ctx s item trigger := by
  have handed := commits_rest stage commits ctx wired same
  exact (handed.settled running).quiet (by simp only [allSignals, handed.committed.unsignalled, handed.unbatched]; rfl)

open Kernel.Proofs.Concurrency (Metered.MReaches Metered.Metered Metered.Action Schedules.general) in
/-- **Q3, along every schedule**: from the micro-step that takes an input on a committed instance, whatever unit runs next and in whatever order,
every open condition is accurate or excused at every point. -/
theorem input_schedules {program : Program} (stage : StageOne program) {before start moved : State} {input : Input} {transition : State → Outcome}
    {at? : Option Nat} {cause : Cause} (commits : Commits program before) (running : before.status = .running)
    (runs : Laws.Step.RunsTransition Registry.hooks (Laws.Step.inputCtx Registry.hooks program (some before) input) transition)
    (clocked : Step.advanceClock at? (reset before) = .ok start)
    (stepped : Step.microStep Registry.hooks (Laws.Step.inputCtx Registry.hooks program (some before) input) (.ofRoot .input) cause none State.root
      transition start = .ok moved)
    {m m' : Metered.Metered} {trace : List Metered.Action} (first : m.state = moved)
    (reach : Metered.MReaches Registry.hooks (Schedules.general (Laws.Step.inputCtx Registry.hooks program (some before) input)) m trace m') :
    Settled (Laws.Step.inputCtx Registry.hooks program (some before) input) m'.state := by
  have wired := wired_input stage (before := some before) (input := input)
  have opened := wired.lane.enters wired.concludes wired.plain wired.nested wired.inputs (.inl trivial)
    (commits_rest stage commits _ wired Laws.Step.inputCtx_program) running runs clocked stepped
  exact (wired.lane.schedules wired.idles wired.concludes Proofs.Concurrency.Absence.absent_complete
    Proofs.Concurrency.Absence.absent_phases.toClosurePhases (beside_extras wired.plain wired.nested) (fun _ => trivial) reach (first ▸ opened)).1.2.settled

open Kernel.Proofs.Concurrency (Metered.MReaches Metered.Metered Metered.Action Schedules.general) in
/-- The same from the micro-step that begins an instance. -/
theorem start_schedules {program : Program} (stage : StageOne program) {payload : StartInput} {variables : List (String × Value)} {element : ElementId}
    {start moved : State}
    (clocked : Step.advanceClock payload.atMs ((State.initial payload.instanceId variables payload.businessKey).queueBatch (.ofRoot .seed)) = .ok start)
    (stepped : Step.microStep Registry.hooks (Laws.Step.inputCtx Registry.hooks program none (.start payload)) (.ofRoot .input) (.input .start) (some element)
      State.root (Step.beginRoot Registry.hooks (Laws.Step.inputCtx Registry.hooks program none (.start payload)) element payload.trigger) start = .ok moved)
    {m m' : Metered.Metered} {trace : List Metered.Action} (first : m.state = moved)
    (reach : Metered.MReaches Registry.hooks (Schedules.general (Laws.Step.inputCtx Registry.hooks program none (.start payload))) m trace m') :
    Settled (Laws.Step.inputCtx Registry.hooks program none (.start payload)) m'.state := by
  have wired := wired_input stage (before := none) (input := .start payload)
  have opened := wired.lane.enters_start wired.concludes wired.plain wired.roots clocked stepped
  exact (wired.lane.schedules wired.idles wired.concludes Proofs.Concurrency.Absence.absent_complete
    Proofs.Concurrency.Absence.absent_phases.toClosurePhases (beside_extras wired.plain wired.nested) (fun _ => trivial) reach (first ▸ opened)).1.2.settled

end Final

end K5bAccuracy

#print axioms K5bAccuracy.offer_accurate
#print axioms K5bAccuracy.co_offer
#print axioms K5bAccuracy.stale_fires
#print axioms K5bAccuracy.chosen_unsignalled
#print axioms K5bAccuracy.picked_unsignalled
#print axioms K5bAccuracy.accurate_unsignalled
#print axioms K5bAccuracy.accurate_beside
#print axioms K5bAccuracy.evaluate_records
#print axioms K5bAccuracy.offer_mixed
#print axioms K5bAccuracy.reach_same
#print axioms K5bAccuracy.offer_mixed_error
#print axioms K5bAccuracy.read_or_offered
#print axioms K5bAccuracy.Upkept.wrote
#print axioms K5bAccuracy.evaluations_record
#print axioms K5bAccuracy.offerBeside_ones
#print axioms K5bAccuracy.Requeues.offers
#print axioms K5bAccuracy.offerBeside_settles
#print axioms K5bAccuracy.Upkept.offers
#print axioms K5bAccuracy.Upkept.moved
#print axioms K5bAccuracy.Upkept.entered
#print axioms K5bAccuracy.Upkept.leaves
#print axioms K5bAccuracy.evaluateItems_settle
#print axioms K5bAccuracy.begun_settles
#print axioms K5bAccuracy.Upkept.offersAny
#print axioms K5bAccuracy.Findable.found
#print axioms K5bAccuracy.Sorts.findable
#print axioms K5bAccuracy.unhung_condition
#print axioms K5bAccuracy.commit_sorts
#print axioms K5bAccuracy.standing_of
#print axioms K5bAccuracy.beside_extras
#print axioms K5bAccuracy.root_settles
#print axioms K5bAccuracy.catch_settles
#print axioms K5bAccuracy.interrupted_struck
#print axioms K5bAccuracy.written_settles
#print axioms K5bAccuracy.journalled_reads
#print axioms K5bAccuracy.openStarts_listed
#print axioms K5bAccuracy.OnStarts.listed
#print axioms K5bAccuracy.starts_apart
#print axioms K5bAccuracy.EnteredFor.of_entered
#print axioms K5bAccuracy.taken_iff
#print axioms K5bAccuracy.DoomedHere.between
#print axioms K5bAccuracy.DoomedHere.moved
#print axioms K5bAccuracy.DoomedHere.of_interrupted
#print axioms K5bAccuracy.offerBeside_launched
#print axioms K5bAccuracy.begun_upkept
#print axioms K5bAccuracy.Taken.covers
#print axioms K5bAccuracy.fired_leaves
#print axioms K5bAccuracy.taken_upkept
#print axioms K5bAccuracy.openRoot_listed
#print axioms K5bAccuracy.initial_empty
#print axioms K5bAccuracy.hungOn
#print axioms K5bAccuracy.HungOn.bare
#print axioms K5bAccuracy.hosts_of
#print axioms K5bAccuracy.HungOn.unmixed
#print axioms K5bAccuracy.unbegun_owns_nothing
#print axioms K5bAccuracy.Cut.refl
#print axioms K5bAccuracy.Cut.trans
#print axioms K5bAccuracy.filter_cut
#print axioms K5bAccuracy.Cut.close
#print axioms K5bAccuracy.Cut.disarm
#print axioms K5bAccuracy.Cut.inside
#print axioms K5bAccuracy.Cut.all
#print axioms K5bAccuracy.Cut.withdraw
#print axioms K5bAccuracy.Inert.of_same
#print axioms K5bAccuracy.Inert.refl
#print axioms K5bAccuracy.Inert.trans
#print axioms K5bAccuracy.Inert.signal
#print axioms K5bAccuracy.Inert.held
#print axioms K5bAccuracy.Inert.heldOf
#print axioms K5bAccuracy.Inert.close
#print axioms K5bAccuracy.Ready.same
#print axioms K5bAccuracy.Ready.of_formed
#print axioms K5bAccuracy.Ready.signal
#print axioms K5bAccuracy.Ready.heldOf
#print axioms K5bAccuracy.Ready.opens
#print axioms K5bAccuracy.Inert.opens
#print axioms K5bAccuracy.fired_settles
#print axioms K5bAccuracy.withdrawInside_wellFormed
#print axioms K5bAccuracy.withdraw_wellFormed
#print axioms K5bAccuracy.Behind.next
#print axioms K5bAccuracy.Fires.signal
#print axioms K5bAccuracy.Fires.heldOf
#print axioms K5bAccuracy.Fires.opens
#print axioms K5bAccuracy.cut_scopes
#print axioms K5bAccuracy.Fires.idle
#print axioms K5bAccuracy.Fires.withdraws
#print axioms K5bAccuracy.after_fires
#print axioms K5bAccuracy.sublist_whole
#print axioms K5bAccuracy.owned_outside
#print axioms K5bAccuracy.Inert.clears
#print axioms K5bAccuracy.Fires.held
#print axioms K5bAccuracy.job_plain
#print axioms K5bAccuracy.Fires.stood
#print axioms K5bAccuracy.withdrawal_boundary
#print axioms K5bAccuracy.standBoundary_fires
#print axioms K5bAccuracy.targets_queue
#print axioms K5bAccuracy.fireBoundary_fires
#print axioms K5bAccuracy.fireCatch_fires
#print axioms K5bAccuracy.withdrawal_start
#print axioms K5bAccuracy.interruptInside_fires
#print axioms K5bAccuracy.fireEventStart_fires
#print axioms K5bAccuracy.Fires.whole
#print axioms K5bAccuracy.withdrawal_calm
#print axioms K5bAccuracy.fireJob_fires
#print axioms K5bAccuracy.fireInstance_fires
#print axioms K5bAccuracy.fireDelivery_fires
#print axioms K5bAccuracy.scheduleDelivery_inert
#print axioms K5bAccuracy.trigger_left
#print axioms K5bAccuracy.trigger_settles
#print axioms K5bAccuracy.stands_flow
#print axioms K5bAccuracy.writeOutputs_upkept
#print axioms K5bAccuracy.withdrawal_activity
#print axioms K5bAccuracy.triggerActivity_upkept
#print axioms K5bAccuracy.fireItem_upkept
#print axioms K5bAccuracy.Moves.visible
#print axioms K5bAccuracy.Moves.home
#print axioms K5bAccuracy.compact_moves
#print axioms K5bAccuracy.commit_accurate
#print axioms K5bAccuracy.Settled.quiet
#print axioms K5bAccuracy.Excused.moved
#print axioms K5bAccuracy.openStarts_added
#print axioms K5bAccuracy.Upkept.added
#print axioms K5bAccuracy.Upkept.called
#print axioms K5bAccuracy.Settled.begins
#print axioms K5bAccuracy.Upkept.bindsNothing
#print axioms K5bAccuracy.flow_carried
#print axioms K5bAccuracy.starts_carried
#print axioms K5bAccuracy.join_carried
#print axioms K5bAccuracy.behaveSubProcess_carried
#print axioms K5bAccuracy.completeScope_carried
#print axioms K5bAccuracy.Upkept.interrupts
#print axioms K5bAccuracy.enterSubProcess_carried
#print axioms K5bAccuracy.Carried.leaves
#print axioms K5bAccuracy.Carried.clearsQuiet
#print axioms K5bAccuracy.Upkept.disarms
#print axioms K5bAccuracy.Upkept.removes
#print axioms K5bAccuracy.Upkept.fixes
#print axioms K5bAccuracy.Upkept.unfixes
#print axioms K5bAccuracy.Upkept.cut
#print axioms K5bAccuracy.Upkept.starts
#print axioms K5bAccuracy.writeOutputs_still
#print axioms K5bAccuracy.completed_rekinds
#print axioms K5bAccuracy.starts_cut
#print axioms K5bAccuracy.complete_upkept
#print axioms K5bAccuracy.marked_upkept
#print axioms K5bAccuracy.continueAfter_upkept
#print axioms K5bAccuracy.openBegun_opening
#print axioms K5bAccuracy.afterEntry_upkept
#print axioms K5bAccuracy.enterActivity_upkept
#print axioms K5bAccuracy.openTimers_quiet
#print axioms K5bAccuracy.behaveActivity_upkept
#print axioms K5bAccuracy.evaluated_free
#print axioms K5bAccuracy.root_free
#print axioms K5bAccuracy.beginActivity_upkept
#print axioms K5bAccuracy.beginPlain_upkept
#print axioms K5bAccuracy.beginGateway_upkept
#print axioms K5bAccuracy.beginLink_upkept
#print axioms K5bAccuracy.offerEntry_upkept
#print axioms K5bAccuracy.openInstance_settles
#print axioms K5bAccuracy.beginStart_upkept
#print axioms K5bAccuracy.beginCatch_upkept
#print axioms K5bAccuracy.beginScope_upkept
#print axioms K5bAccuracy.beginBody_upkept
#print axioms K5bAccuracy.arriveThrow_upkept
#print axioms K5bAccuracy.beginThrow_upkept
#print axioms K5bAccuracy.scope_itemless
#print axioms K5bAccuracy.dispatch_ran
#print axioms K5bAccuracy.dispatch_upkept
#print axioms K5bAccuracy.begin_upkept
#print axioms K5bAccuracy.releaseHeld_upkept
#print axioms K5bAccuracy.raise_untouched
#print axioms K5bAccuracy.offerWrites_upkept
#print axioms K5bAccuracy.removeVariables_upkept
#print axioms K5bAccuracy.Upkept.cutBy
#print axioms K5bAccuracy.cancel_upkept
#print axioms K5bAccuracy.endInstance_upkept
#print axioms K5bAccuracy.Settled.pops
#print axioms K5bAccuracy.Lane.completes
#print axioms K5bAccuracy.Lane.occurs
#print axioms K5bAccuracy.Lane.signal
#print axioms K5bAccuracy.fewer_all
#print axioms K5bAccuracy.Concludes.settles
#print axioms K5bAccuracy.Lane.absorbs
#print axioms K5bAccuracy.Lane.unit
#print axioms K5bAccuracy.completionLocals_upkept
#print axioms K5bAccuracy.Lane.idle
#print axioms K5bAccuracy.Lane.offers
#print axioms K5bAccuracy.Lane.arrives
#print axioms K5bAccuracy.Lane.step
#print axioms K5bAccuracy.Inputs.clocked
#print axioms K5bAccuracy.definedError_none
#print axioms K5bAccuracy.raiseFrom_upkept
#print axioms K5bAccuracy.installResult_upkept
#print axioms K5bAccuracy.effectResult_upkept
#print axioms K5bAccuracy.offerBegun_upkept
#print axioms K5bAccuracy.setJobRetries_upkept
#print axioms K5bAccuracy.Lane.transitions
#print axioms K5bAccuracy.fresh_sole
#print axioms K5bAccuracy.Lane.rootOpens
#print axioms K5bAccuracy.Lane.starts
#print axioms K5bAccuracy.Lane.moves
#print axioms K5bAccuracy.Lane.cleared
#print axioms K5bAccuracy.Lane.schedules
#print axioms K5bAccuracy.Lane.settle
#print axioms K5bAccuracy.Lane.input
#print axioms K5bAccuracy.Lane.began
#print axioms K5bAccuracy.Lane.commits
#print axioms K5bAccuracy.Concludes.empties
#print axioms K5bAccuracy.settle_last
#print axioms K5bAccuracy.Beside.opens
#print axioms K5bAccuracy.Beside.clocked
#print axioms K5bAccuracy.Beside.reset
#print axioms K5bAccuracy.Beside.fresh
#print axioms K5bAccuracy.fresh_bare
#print axioms K5bAccuracy.Lane.hands
#print axioms K5bAccuracy.Handed.opened
#print axioms K5bAccuracy.Lane.takes
#print axioms K5bAccuracy.Lane.starts_handed
#print axioms K5bAccuracy.step_rests
#print axioms K5bAccuracy.commits_accurate
#print axioms K5bAccuracy.input_schedules
#print axioms K5bAccuracy.start_schedules
#print axioms K5bAccuracy.Wired.lane
