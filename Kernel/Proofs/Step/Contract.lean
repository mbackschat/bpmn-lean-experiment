module

public import Kernel.Laws.Step.Keeps
public import Kernel.Laws.Registry
public import Kernel.Laws.Flow
public import Kernel.Proofs.Step.Scopes
public import Kernel.Laws.Starts
public import Kernel.Laws.Subscriptions
public import Kernel.Laws.Data
public import Kernel.Laws.Work
public import Kernel.Laws.Compensation
public import Kernel.Proofs.Compensation.Readiness
public import Kernel.Laws.Propagation
public import Kernel.Laws.Listeners
public import Kernel.Proofs.MultiInstance.Hooks
import Kernel.Laws.State.Nested
import Kernel.Proofs.State

/-! # Proofs: the registered hooks' contract

The registered hooks keep any invariant every feature's operations record is filled for (`RegisteredOps`), one field
per hook from its feature's lemma, which is generic in the invariant (`registered_contract`), or every record but
Multi-Instance's and Compensation's (`FeatureOps`) when the Multi-Instance and compensation hooks keep it by its own
proof (`MultiInstanceKeeps`, `CompensationKeeps`, `registered_contract_of`). `Kernel.Proofs.Step` fills
the records of `Laws.State.WellFormed`, and the cancellation lane those of properties carried beside it
(`Kernel.Proofs.Cancellation.Registered`), which `Kernel.Proofs.Step` then instantiates; the contract sits in a module
of its own so that both can import it. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Step

open Kernel

section Contract

open Kernel.Laws.Step (Operations StateFacts ScopeStands PipelineFrame)

variable {inv : Program → State → Prop}

/-- Data's operations record (`Laws.Data.StateOps`), from the root's. -/
theorem dataOps (ops : Operations inv) (facts : StateFacts) (program : Program) : Laws.Data.StateOps (inv program) where
  housed := ops.variablesHoused program
  rooted := ops.rootStands program
  set := ops.setVariable program
  unoffered := ops.setUnoffered program
  remove := ops.removeVariable program
  record := ops.recordWrites program
  hold := ops.holdTransient program
  setFrame := facts.setVariable
  removeFrame := facts.removeVariable
  recordFrame := facts.recordWrites
  holdFrame := facts.holdTransient
  declaring := facts.declaring
  owner := facts.owner
  instanceRoot := facts.instanceRoot

/-- What the registered completion pipeline's hooks write: the union of the write sets Subscriptions' `leave`, Data's
`writeOutputs` and Compensation's `completed` declare. -/
def registeredWrites : Laws.Step.PipelineWrites where
  parts := Laws.Subscriptions.leaveWrites ++ Laws.Data.writeOutputsWrites ++ Laws.Compensation.completedWrites
  scopes := by decide +kernel
  instances := by decide +kernel

theorem registeredWrites_leave : ∀ p ∈ Laws.Subscriptions.leaveWrites, p ∈ registeredWrites.parts :=
  fun _ inside => List.mem_append_left _ (List.mem_append_left _ inside)

theorem registeredWrites_writeOutputs : ∀ p ∈ Laws.Data.writeOutputsWrites, p ∈ registeredWrites.parts :=
  fun _ inside => List.mem_append_left _ (List.mem_append_right _ inside)

theorem registeredWrites_completed : ∀ p ∈ Laws.Compensation.completedWrites, p ∈ registeredWrites.parts :=
  fun _ inside => List.mem_append_right _ inside

/-- `HookContract.writeOutputs` of the registered hooks. -/
theorem registered_writeOutputs (ops : Operations inv) (facts : StateFacts) :
    ∀ ctx scope writes writer state after, inv ctx.program state → ScopeStands state scope →
      Registry.hooks.writeOutputs ctx scope writes writer state = .ok after → inv ctx.program after ∧
        PipelineFrame registeredWrites state after := by
  intro ctx scope writes writer state after holds stands ran
  rw [Laws.Registry.hooks_writeOutputs] at ran
  obtain ⟨kept, scopes, occurrences, items⟩ := Laws.Data.writeOutputs_keeps (dataOps ops facts ctx.program) holds (fun _ => stands) ran
  exact ⟨kept, fun occurrence member _ => occurrences ▸ member, fun item member => Laws.State.items_same member items,
    (Laws.Data.writeOutputs_keptOutside ran).mono registeredWrites_writeOutputs⟩

/-- `HookContract.removeVariables` of the registered hooks. -/
theorem registered_removeVariables (ops : Operations inv) (facts : StateFacts) :
    ∀ ctx scope names source state after, inv ctx.program state → ScopeStands state scope →
      Registry.hooks.removeVariables ctx scope names source state = .ok after → inv ctx.program after := by
  intro ctx scope names source state after holds _ ran
  rw [Laws.Registry.hooks_removeVariables] at ran
  exact Laws.Data.removeVariables_keeps (dataOps ops facts ctx.program) holds ran

/-- Disarming a host keeps the completion pipeline's frame and leaves nothing attached to the host. -/
theorem disarm_frame {state : State} (ready : Laws.State.RangeKeyed state) (indexed : Laws.State.AttachedIndexed state)
    (host : OccurrenceId) (within : Laws.State.KeptOutside registeredWrites.parts state (state.disarm host)) :
    Laws.Step.PipelineFrame registeredWrites state (state.disarm host) ∧
      ∀ item ∈ itemList (state.disarm host).openItems, item.attachedTo ≠ some host := by
  rw [Laws.State.disarm_eq ready indexed] at within ⊢
  refine ⟨⟨fun found member begun => ?_,
      fun item member => (Laws.State.mem_itemList_filter_val.mp (member)).1, within⟩,
    fun item member => by simpa using (Laws.State.mem_itemList_filter_val.mp (member)).2⟩
  exact Laws.State.mem_occurrenceList_filter_val.mpr ⟨member, by simp [begun]⟩

/-- A completion's retained record keeps the completion pipeline's frame. -/
theorem retained_frame {state after : State} (occurrences : after.occurrences = state.occurrences)
    (items : after.openItems = state.openItems)
    (within : Laws.State.KeptOutside registeredWrites.parts state after) : Laws.Step.PipelineFrame registeredWrites state after :=
  ⟨fun _ member _ => occurrences ▸ member, fun _ member => Laws.State.items_same member items, within⟩

/-- `HookContract.delivered` of the registered hooks: the item a delivery fires is open. -/
theorem registered_delivered : ∀ ctx data state item fired,
    Registry.hooks.delivered ctx data state = .ok (item, fired) → item ∈ itemList state.openItems := by
  intro _ _ _ _ _ ran
  rw [Laws.Registry.hooks_delivered] at ran
  rcases Laws.Subscriptions.delivered_found ran with found | found
  · exact Laws.Hooks.item?_mem found
  · exact Laws.Hooks.item?_mem found

/-- The operations records of every feature the registered hooks run but Multi-Instance's and Compensation's, of one
invariant. -/
structure FeatureOps (inv : Program → State → Prop) : Prop where
  operations : Laws.Step.Operations inv
  /-- The issuer is fresh (DC12): a subscription's reservation takes the next issue, which the table does not hold. -/
  issuer : ∀ program s, inv program s → Laws.State.IssuerFresh s
  /-- The open items are range-keyed and indexed by the occurrence they are attached to (`State.disarm`). -/
  indexed : ∀ program s, inv program s → Laws.State.RangeKeyed s ∧ Laws.State.AttachedIndexed s
  work : ∀ program, Laws.Work.WorkOps program (inv program)
  flow : ∀ program, Laws.Flow.FlowOps program (inv program)
  join : ∀ program, Laws.Flow.JoinOps program (inv program) Laws.State.Settled
  starts : ∀ program, Laws.Starts.StartsOps (inv program)
  scopes : ∀ program, Laws.Scopes.ScopesOps program (inv program)
  subscriptions : ∀ program, Laws.Subscriptions.SubscriptionsOps program (inv program)
  propagation : ∀ program, Laws.Propagation.PropagationOps program (inv program)
  listeners : ∀ program, Laws.Listeners.ListenersOps program (inv program)
    fun flow scope source s => Laws.Step.ScopeStands s scope ∧ Laws.Step.TakenFlow (inv program) program flow scope source s

/-- The operations records of every feature the registered hooks run, of one invariant. -/
structure RegisteredOps (inv : Program → State → Prop) : Prop extends FeatureOps inv where
  multiInstance : ∀ program, Laws.MultiInstance.BodyOps program (inv program) Laws.State.Settled
  compensation : ∀ program, Laws.Compensation.CompensationOps program (inv program)
  runs : ∀ program, Laws.Compensation.RunsOps program (inv program) Laws.State.Settled

/-- What the registered Multi-Instance hooks keep of `inv`, under what `Laws.Step.HookContract` gives each: an invariant
whose feature record is not filled, since it reads what a body's slot record is set to, proves them of the hooks
directly. -/
structure MultiInstanceKeeps (inv : Program → State → Prop) : Prop where
  enter : ∀ ctx header envelope loop occurrence state after result, inv ctx.program state →
    occurrence ∈ state.occurrences → occurrence.begun = true → occurrence.role = .multiInstanceBody →
    header.id = occurrence.element →
    ((ctx.program.element? header.id).bind (·.envelope?)).bind (·.multiInstance) = some loop →
    state.draft.started.getLast?.map (·.occurrence) = some (Laws.State.key state occurrence) →
    Laws.Flow.Unentered state occurrence.id →
    Feature.MultiInstance.enterBody ctx header envelope loop occurrence state = .ok (after, result) →
    inv ctx.program after
  behave : ∀ ctx header envelope loop occurrence scope begun entered state after, inv ctx.program state →
    occurrence ∈ state.occurrences → occurrence.begun = true → occurrence.role = .multiInstanceBody →
    header.id = occurrence.element →
    ((ctx.program.element? header.id).bind (·.envelope?)).bind (·.multiInstance) = some loop →
    inv ctx.program begun → occurrence ∈ begun.occurrences →
    begun.draft.started.getLast?.map (·.occurrence) = some (Laws.State.key begun occurrence) →
    Laws.Flow.Unentered begun occurrence.id →
    Feature.MultiInstance.enterBody ctx header envelope loop occurrence begun = .ok (entered, some scope) →
    Laws.Step.BeginFrame entered state →
    Feature.MultiInstance.behaveBody ctx header envelope loop occurrence scope state = .ok after → inv ctx.program after
  completeBody : ∀ ctx header envelope loop occurrence state after, inv ctx.program state →
    occurrence ∈ state.occurrences →
    Feature.MultiInstance.completeBody ctx header envelope loop occurrence state = .ok after → inv ctx.program after
  /-- An instance completed, stood its `asyncAfter` job or was raised away: both hooks did one of these. -/
  instanceLeft : ∀ ctx body scope state after, inv ctx.program state → scope ∈ Laws.State.scopeIds state →
    Laws.MultiInstance.InstanceLeft ctx body scope state after → inv ctx.program after

/-- The registered Multi-Instance hooks keep an invariant their feature record is filled for. -/
theorem multiInstanceKeeps_of
    (ops : ∀ program, Laws.MultiInstance.BodyOps program (inv program) Laws.State.Settled) :
    MultiInstanceKeeps inv where
  enter _ _ _ _ _ _ _ _ holds member begun _ named _ _ unentered ran :=
    Proofs.MultiInstance.enterBody_keeps (ops _) holds member begun named unentered.1 ran
  behave _ _ _ _ _ _ _ _ _ _ holds member begun _ _ looping _ _ _ unentered entry frame ran :=
    Proofs.MultiInstance.behaveBody_keeps (ops _).toMultiInstanceOps looping entry holds member begun frame.scopes
      (congrArg (·.multiInstances) frame.slots) unentered.2 ran
  completeBody _ _ _ _ _ _ _ holds _ ran := MultiInstance.completeBody_keeps (ops _).toMultiInstanceOps holds ran
  instanceLeft _ _ _ _ _ holds stands left := Proofs.MultiInstance.instanceLeft_keeps (ops _).toMultiInstanceOps holds stands left

/-- What the registered compensation hooks keep of `inv`, under what `Laws.Step.HookContract` gives each, and what the
drop a raise's search takes keeps (`Laws.Propagation.SearchHooks.dropRuns`): an invariant that reads the compensation
runs proves them of the hooks directly, since storing arbitrary runs need not keep it (`Proofs.Frame.StoresAlongside`).
A compensation or readiness work is taken off a queue that kept `inv` (`Laws.State.Popped`). -/
structure CompensationKeeps (inv : Program → State → Prop) : Prop where
  completed : ∀ ctx occurrence state after, inv ctx.program state → occurrence ∈ state.occurrences →
    Feature.Compensation.completed ctx occurrence state = .ok after → inv ctx.program after ∧
      PipelineFrame registeredWrites state after
  dropWithin : ∀ ctx scope state, inv ctx.program state →
    inv ctx.program (Feature.Compensation.dropWithin ctx scope state) ∧
      Laws.State.Steady state (Feature.Compensation.dropWithin ctx scope state)
  compensate : ∀ ctx scope activity trigger leave resume state after, inv ctx.program state → ScopeStands state scope →
    (∀ next, resume = some next → Laws.State.Resumable state next) →
    (∀ element at_ resumed, resume = some (.occur element at_ resumed) → Laws.Step.PendingIn (inv ctx.program) element) → Laws.State.ExitsFrom state scope resume →
    Laws.State.Popped (inv ctx.program) (.compensate scope activity trigger leave resume) state →
    Feature.Compensation.compensate ctx scope activity trigger leave resume state = .ok after → inv ctx.program after
  handlerCompleted : ∀ ctx occurrence state after, inv ctx.program state → ScopeStands state occurrence.scope →
    Feature.Compensation.handlerCompleted ctx occurrence state = .ok after → inv ctx.program after
  ready : ∀ ctx scope trigger ordinal state after, inv ctx.program state → ScopeStands state scope →
    Laws.State.Popped (inv ctx.program) (.compensationReady scope trigger ordinal) state →
    Feature.Compensation.ready ctx scope trigger ordinal state = .ok after → inv ctx.program after
  handlerEnded : ∀ ctx occurrence state after, inv ctx.program state → ScopeStands state occurrence.scope →
    Feature.Compensation.handlerEnded ctx occurrence state = .ok after → inv ctx.program after

/-- A record a completed occurrence's record keeps (`Feature.Compensation.keptRecords`) is tabled where the record is. -/
theorem keptRecords_tabled {s : State} {source : Compensable} (was : Laws.State.RecordTabled s source) :
    ∀ child ∈ Feature.Compensation.keptRecords source, Laws.State.ChildTabled s child := fun child member =>
  have positions := Laws.Compensation.keptRecords_positions (Laws.State.PositionTabled s) source was.2.2.1
    (fun k child found => ((was.2.2.2 k child found).2).2) child member
  ⟨Laws.Compensation.keptRecords_keys (Laws.State.KeyTabled s) source was.2.1 (fun child inside => by
    obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp inside
    exact (was.2.2.2 k child found).2.1) child member, positions.1, positions.2⟩

/-- `Hooks.completed` keeps `inv`, the occurrences and the open items: what it retains comes
from the occurrence's owned scope occurrence and from its own record, linked to the target `placement` gives. -/
theorem completed_keeps {inv : State → Prop} {ctx : Ctx} (ops : Laws.Compensation.CompensationOps ctx.program inv)
    {occurrence : Occurrence} {state after : State} (holds : inv state) (member : occurrence ∈ state.occurrences)
    (ran : Feature.Compensation.completed ctx occurrence state = .ok after) :
    inv after ∧ after.occurrences = state.occurrences ∧ after.openItems = state.openItems := by
  rcases Laws.Compensation.completed_spec (ops.retainedIndexed state holds) ran with ⟨-, rfl⟩ | ⟨handler, target, inner, rest⟩
  · exact ⟨holds, rfl, rfl⟩
  obtain ⟨placed, -, chosen, retained⟩ := rest
  have linked : Laws.Compensation.InstanceLinked ctx.program state occurrence.scope target := by
    rcases (Laws.Compensation.placement_from placed).1 with same | ⟨entry, found, link, rest⟩
    · exact same ▸ .refl _
    have named : entry.id = occurrence.scope := (Laws.State.scopeOf?_some found).2
    exact named ▸ .parent entry target (Laws.State.scopeOf?_some found).1 link (.inr (.inl ⟨_, rest.1, rest.2⟩))
  have moved : ∀ record ∈ inner, Laws.Compensation.RecordHeld ctx.program state
      (Laws.Compensation.recordElements record) target := fun record held => by
    obtain ⟨present, owned, found, named⟩ := (chosen record).mp held
    obtain ⟨standing, owns, scope⟩ := Laws.Compensation.ownedScope_spec owned found
    exact ⟨record, record.scope, .inl ⟨present, rfl⟩, named ▸
      (Laws.Compensation.InstanceLinked.owner owned occurrence standing member owns (.inr (.inr ⟨occurrence, member, owns,
        scope⟩))).trans linked, fun _ => id⟩
  have kept : ∀ {taken : List Issue} {record : Compensable},
      record ∈ (state.slots.compensation.retained.without taken).values → record ∈ state.slots.compensation.retained.values :=
    fun held => by
      obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp held
      rw [Laws.State.without_getElem?] at found
      split at found
      · cases found
      · exact Laws.State.Keyed.mem_values_iff.mpr ⟨k, found⟩
  have keptAt : ∀ {taken : List Issue} {k : Issue} {record : Compensable},
      (state.slots.compensation.retained.without taken)[k]? = some record → state.slots.compensation.retained[k]? = some record :=
    fun found => by
      rw [Laws.State.without_getElem?] at found; split at found
      · cases found
      · exact found
  have runs : ∀ run ∈ state.slots.compensation.runs, (∀ record ∈ run.pending.values,
      Laws.Compensation.RecordFrom ctx.program state record run.scope) ∧ ∀ resume, run.resume = some resume →
        (∃ held ∈ state.slots.compensation.runs, held.resume = some resume) ∨ False := fun run held =>
    ⟨fun _ pending => .inl (.pending held pending), fun _ same => .inl ⟨run, held, same⟩⟩
  have tabled := ops.tabled state holds
  have issuedTarget := ops.linkedIssued state holds occurrence member target linked
  rcases retained with ⟨-, rfl⟩ | ⟨record, retains, subject, rest⟩
  · rw [Laws.State.retain_eq]
    refine ⟨ops.store _ _ _ holds (fun _ member => member) ⟨fun record held => ?_, runs⟩ id
      (fun formed => Laws.State.retain_retainedIn formed _ _) id id (tabled.retain (fun k record found => ?_) _) (·.retain _ _) (.same _ rfl), rfl, rfl⟩
    · rcases Laws.Compensation.mem_adding held with old | new
      · exact .inl (.retained (kept old))
      obtain ⟨original, inner', rfl⟩ := List.mem_map.mp new
      exact .inl (.narrow (moved original inner') (fun _ listed => by
        rw [Laws.Compensation.recordElements_scope] at listed; exact listed) (.refl _))
    · rcases Laws.State.adding_getElem?_cases found with old | ⟨entry, inside, named, rfl⟩
      · exact tabled.retained k record (keptAt old)
      obtain ⟨original, inner', rfl⟩ := List.mem_map.mp inside
      obtain ⟨j, was⟩ := Laws.State.Keyed.mem_values_iff.mp ((chosen original).mp inner').1
      have tab := (tabled.retained j original was).2
      subst named
      exact ⟨tab.2.2.1, issuedTarget, tab.2.1, tab.2.2.1, tab.2.2.2⟩
  obtain ⟨placedAt, numbered, rest⟩ := rest
  obtain ⟨keyed, children, rfl⟩ := rest
  obtain ⟨scopes, occurrences, items, slots⟩ := ops.issued state
  have fresh := ops.issuePosition state holds
  have tabledAfter := ops.tabled _ fresh
  have retainedAfter : ∀ r ∈ state.slots.compensation.retained.values, Laws.State.RecordTabled state.issuePosition.1 r :=
    fun r inside => by
      obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp inside
      exact (tabledAfter.retained k r (by rw [slots]; exact found)).2
  have position : Laws.State.PositionTabled state.issuePosition.1 record.completion := by
    rw [numbered, Laws.State.issuePosition_eq]
    simp [Laws.State.PositionTabled]
  have recordTabled : Laws.State.RecordTabled state.issuePosition.1 record := by
    refine ⟨placedAt ▸ ops.linkedIssued _ fresh occurrence (occurrences ▸ member) target (linked.congr scopes occurrences),
      keyed ▸ ops.keyTabled _ fresh occurrence (occurrences ▸ member), position, fun k child found => ?_⟩
    have inside := Laws.Compensation.mem_childRecords (children ▸ Laws.State.Keyed.mem_values_iff.mpr ⟨k, found⟩)
    rw [children, Laws.Compensation.childRecords_eq] at found
    have named := Laws.State.Keyed.keyedOn_ofList _ k child found
    obtain ⟨source, held, kept⟩ := List.mem_flatMap.mp inside
    have tab := keptRecords_tabled (retainedAfter source ((chosen source).mp held).1) child kept
    subst named
    exact ⟨tab.2.1, tab⟩
  have stored : Laws.Compensation.StoredFrom ctx.program state.issuePosition.1 (fun _ => False)
      { state.slots.compensation with
        retained := (state.slots.compensation.retained.without (inner.map (·.completion))).adding (·.completion) id [record]
        touchedRetained := (state.slots.compensation.touchedRetained.without (inner.map (·.completion))).adding
          (·.completion) (fun _ => ()) [record] } := by
    refine Laws.Compensation.StoredFrom.congr scopes occurrences (congrArg (·.compensation) slots)
      ⟨fun other held => ?_, runs⟩
    rcases Laws.Compensation.mem_adding held with old | new
    · exact .inl (.retained (kept old))
    rw [List.mem_singleton.mp new, placedAt]
    refine .inr ⟨occurrence, member, subject, linked, fun chosen named => ?_, fun child inside => ?_⟩
    · obtain ⟨element, envelope, found, rest⟩ := (Laws.Compensation.placement_from placed).2 chosen (retains.2.2 ▸ named)
      exact ⟨element, Laws.IL.element?_mem found, subject ▸ Laws.IL.element?_header found, envelope, rest⟩
    · obtain ⟨source, held, kept⟩ := List.mem_flatMap.mp (Laws.Compensation.mem_childRecords (children ▸ inside))
      exact .narrow (moved source held) (fun _ named => by
        rw [← Laws.Compensation.keptRecords_elements]; exact List.mem_flatMap.mpr ⟨child, kept, named⟩) (.refl _)
  rw [Laws.State.retain_eq]
  refine ⟨ops.store _ _ _ fresh (fun _ member => slots ▸ member) (by rw [congrArg (·.compensation) slots]; exact stored)
      id (fun formed => Laws.State.retain_retainedIn formed _ _) id id (tabledAfter.retain (fun k r found => ?_) _) (·.retain _ _) (.same _ rfl), occurrences, items⟩
  rcases Laws.State.adding_getElem?_cases found with old | ⟨entry, inside, named, rfl⟩
  · rw [slots] at old
    exact (tabledAfter.retained k r (by rw [slots]; exact keptAt old))
  rw [List.mem_singleton.mp inside] at named ⊢
  subst named
  exact ⟨position, recordTabled⟩

/-- Dropping the runs inside a scope occurrence an interrupting catcher decided on (`Feature.Compensation.dropWithin`)
keeps `inv` and changes only the compensation slot. -/
theorem dropWithin_keeps {inv : State → Prop} {program : Program} (ops : Laws.Compensation.CompensationOps program inv)
    (ctx : Ctx) (scope : ScopeOccurrenceId)
    {state : State} (holds : inv state) : inv (Feature.Compensation.dropWithin ctx scope state) ∧
      ∃ compensation reporting, Feature.Compensation.dropWithin ctx scope state =
        { state with slots := { state.slots with compensation }, reporting } :=
  by rw [Laws.Compensation.dropWithin_spec, Laws.State.dropRuns_eq]
     have runs : ∀ run ∈ (state.slots.compensation.dropScopes (state.inside scope)).runs,
         run ∈ state.slots.compensation.runs := fun _ member =>
       ((Laws.State.mem_filter_scope (p := fun x => !(state.inside scope).contains x)).mp
         (Laws.State.dropScopes_runMap _ _ ▸ member)).1
     have retained : ∀ (k : Issue) (record : Compensable), (state.slots.compensation.dropScopes (state.inside scope)).retained[k]? = some record →
         state.slots.compensation.retained[k]? = some record := fun _ _ found => by
       rw [Laws.State.dropScopes_retained] at found; exact found
     exact ⟨ops.store _ _ _ holds runs
       (.held (fun _ member => by rw [Laws.State.dropScopes_retained] at member; exact member)
         fun run member => ⟨run, runs run member, rfl, rfl, fun _ => id⟩)
       (fun indexed => Laws.State.dropScopes_indexed indexed _) (fun formed => Laws.State.dropScopes_retainedIndexed formed _) (fun counted => Laws.State.dropScopes_resumes counted _)
       (fun counted => Laws.State.dropScopes_triggers counted _) ((ops.tabled state holds).sub runs retained)
       (fun committed => committed.keep runs ⟨retained, fun _ mark _ => by
         rw [Laws.State.dropScopes_touchedRetained]; exact mark, fun _ mark => by
         rw [Laws.State.dropScopes_touchedRuns]; exact mark⟩)
       (.reached fun x out => Laws.State.dropScopes_resumes_off _ _ x out), _, _, rfl⟩

/-- `Hooks.handlerCompleted` keeps `inv` for a handler whose context stands. -/
theorem handlerCompleted_keeps {inv : State → Prop} {settled : State → OccurrenceId → Prop} {ctx : Ctx}
    (ops : Laws.Compensation.RunsOps ctx.program inv settled) {occurrence : Occurrence} {state after : State} (holds : inv state)
    (stands : occurrence.scope ∈ state.scopes.map (·.id))
    (ran : Feature.Compensation.handlerCompleted ctx occurrence state = .ok after) : inv after :=
  (Proofs.Compensation.handlerCompleted_keep ops holds stands ran).1

/-- `Hooks.compensationReady` keeps `inv` for a run whose scope occurrence stands: it begins a join or ends the run. -/
theorem ready_keeps {inv : State → Prop} {settled : State → OccurrenceId → Prop} {ctx : Ctx}
    (ops : Laws.Compensation.RunsOps ctx.program inv settled) {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat} {state after : State}
    (holds : inv state) (stands : scope ∈ state.scopes.map (·.id))
    (ran : Feature.Compensation.ready ctx scope trigger ordinal state = .ok after) : inv after :=
  (Proofs.Compensation.ready_keep ops holds stands ran).1

/-- Dropping the runs inside a scope occurrence changes only the compensation slot, keeping only runs it had: the
membership `Laws.Compensation.CompensationOps.store` is handed, read as an invariant of its own. -/
theorem dropWithin_steady (ctx : Ctx) (scope : ScopeOccurrenceId) (state : State) :
    Laws.State.Steady state (Feature.Compensation.dropWithin ctx scope state) := by
  rw [Laws.Compensation.dropWithin_spec, Laws.State.dropRuns_eq]
  exact ⟨rfl, rfl, .refl _, rfl, fun _ queued => queued, Laws.State.instanceOf_congr rfl rfl, rfl, fun _ member =>
    ((Laws.State.mem_filter_scope (p := fun x => !(state.inside scope).contains x)).mp
      (Laws.State.dropScopes_runMap _ _ ▸ member)).1,
    ⟨[], by simp [Laws.State.allSignals], by simp⟩, .of_eq rfl⟩

/-- `Hooks.handlerEnded` keeps `inv` for a handler whose context stands. -/
theorem handlerEnded_keeps {inv : State → Prop} {settled : State → OccurrenceId → Prop} {ctx : Ctx}
    (ops : Laws.Compensation.RunsOps ctx.program inv settled) {occurrence : Occurrence} {state after : State} (holds : inv state)
    (stands : occurrence.scope ∈ state.scopes.map (·.id))
    (ran : Feature.Compensation.handlerEnded ctx occurrence state = .ok after) : inv after := by
  rcases Laws.Compensation.handlerEnded_spec ran with ⟨-, released⟩ | ⟨-, rfl⟩
  · exact handlerCompleted_keeps ops holds stands released
  · exact holds

/-- `Hooks.compensate` keeps `inv` in a scope occurrence that stands, for a run that may end as it asks: the records it
takes lie in scope occurrences the throw sees, all of its process instance (`Laws.Compensation.visibleScopes_linked`). -/
theorem compensate_keeps {inv : State → Prop} {settled : State → OccurrenceId → Prop} {ctx : Ctx}
    (ops : Laws.Compensation.RunsOps ctx.program inv settled) {scope : ScopeOccurrenceId} {activity : Option ElementId}
    {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume} {state after : State} (holds : inv state)
    (stands : scope ∈ state.scopes.map (·.id))
    (resumable : ∀ next, resume = some next → ∀ occurrence leave, next = .complete occurrence leave →
      settled state occurrence)
    (issued : Laws.State.ResumeIssued state resume) (counted : Laws.State.Counted state (Laws.State.triggerKey trigger))
    (left : Laws.State.LeaveIssued state leave)
    (pending : ∀ element at_ resumed, resume = some (.occur element at_ resumed) → Laws.Step.PendingIn inv element)
    (queued : ∀ next, resume = some next → Laws.Compensation.ResumeQueued inv state next) (exits : Laws.State.ExitsFrom state scope resume)
    (ran : Feature.Compensation.compensate ctx scope activity trigger leave resume state = .ok after) : inv after := by
  obtain ⟨taken, perm, advanced⟩ := Laws.Compensation.compensate_spec (ops.retainedIndexed state holds) ran
  have chosen : ∀ record ∈ taken, record ∈ state.slots.compensation.retained.values ∧
      record.scope ∈ Feature.Compensation.visibleScopes ctx.program state scope := fun record member => by
    obtain ⟨present, test⟩ := List.mem_filter.mp (perm.subset member)
    exact ⟨present, Laws.Compensation.coveredScopes_visible
      ((Laws.Compensation.compensate_selects ctx state scope trigger activity record).mp test).1⟩
  have listed : ∀ (k : Issue) (held : Compensable), (Feature.Compensation.recordsOf taken)[k]? = some held →
      held ∈ taken ∧ held.completion = k := fun k held found => by
    rw [Laws.Compensation.recordsOf_eq] at found
    exact ⟨Laws.State.Keyed.mem_ofList_sub (Laws.State.Keyed.mem_values.mpr ⟨k, found⟩),
      Laws.State.Keyed.keyedOn_ofList _ k held found⟩
  have tabled := ops.tabled state holds
  have tab : ∀ record ∈ taken, Laws.State.RecordTabled state record := fun record member => by
    obtain ⟨j, was⟩ := Laws.State.Keyed.mem_values_iff.mp (chosen record member).1
    exact (tabled.retained j record was).2
  refine ((Laws.Compensation.runs_keep ops _).1 _ _ _ _ ?_ ?_ advanced).1 <;> rw [Laws.State.startRun_eq]
  rotate_left
  · exact stands
  apply And.left
  refine ops.store state _ _ holds (fun run member => ?_) (fun run member context running => ?_)
    (Laws.Compensation.putRun_pending holds (fun _ old => old) pending)
    (.startRun (c := state.slots.compensation) (.held
      (fun record kept => ?_) fun run member => ⟨run, member, rfl, rfl, fun _ => id⟩)
      (fun record selected => ?_) fun next same => queued next same)
    (fun indexed => Laws.State.startRun_indexed indexed _ _) (fun formed => Laws.State.startRun_retainedIn formed _) (fun counted => Laws.State.startRun_resumes counted _ _)
    (fun counted => Laws.State.startRun_triggers counted _ _)
    ((tabled.put (fun k held found => by
        obtain ⟨member, rfl⟩ := listed k held found
        exact ⟨(tab held member).2.2.1, tab held member⟩)
      (fun _ _ none => by simp at none)
      (fun k joined => by
        obtain ⟨held, member, -, rfl⟩ := Laws.Compensation.contains_joinsOf (Std.ExtTreeMap.mem_iff_contains.mp joined)
        exact (tab held member).2.2.1)
      (fun _ none => by simp at none) left).retain
      (fun k record found => tabled.retained k record (by
        rw [Laws.State.without_getElem?] at found
        split at found
        · cases found
        · exact found)) _)
    (fun committed => committed.startRun _)
    (.reached fun x out => Laws.State.putRun_resumes_off _ _ x out)
  · rcases Laws.State.mem_putRun_or member with old | new
    · exact .inl old
    · rw [new]
      refine .inr ⟨⟨fun occurrence leave same => resumable _ same occurrence leave rfl, fun _ running => ?_⟩,
        stands, issued, counted, exits⟩
      simp at running
  · rcases Laws.State.mem_putRun_or member with old | new
    · exact .inl ⟨run, old, running⟩
    · rw [new] at running
      simp at running
  · obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp kept
    rw [Laws.State.without_getElem?] at found
    split at found
    · cases found
    · exact Laws.State.Keyed.mem_values_iff.mpr ⟨k, found⟩
  · obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp selected
    obtain ⟨member, -⟩ := listed k record found
    obtain ⟨retained, covered⟩ := chosen record member
    exact .inl ⟨record, record.scope, .inl ⟨retained, rfl⟩, Laws.Compensation.visibleScopes_linked covered,
      fun _ => id⟩

/-- The registered compensation hooks keep an invariant their feature records are filled for. -/
theorem compensationKeeps_of (compensation : ∀ program, Laws.Compensation.CompensationOps program (inv program))
    (runs : ∀ program, Laws.Compensation.RunsOps program (inv program) Laws.State.Settled) : CompensationKeeps inv where
  completed _ _ _ _ holds member ran := by
    obtain ⟨kept, occurrences, items⟩ := completed_keeps (compensation _) holds member ran
    exact ⟨kept, retained_frame occurrences items
      ((Laws.Compensation.completed_keptOutside ((compensation _).retainedIndexed _ holds) ran).mono
        registeredWrites_completed)⟩
  dropWithin ctx scope _ holds :=
    ⟨(dropWithin_keeps (compensation _) ctx scope holds).1, dropWithin_steady ctx scope _⟩
  compensate _ _ _ trigger _ resume _ _ holds stands resumable pending exits popped ran := by
    obtain ⟨entry, inside, named⟩ := stands
    refine compensate_keeps (runs _) holds (List.mem_map.mpr ⟨entry, inside, named⟩)
      (fun next same => (resumable next same).1) ⟨fun waiting held => ?_,
      fun code message decided raised => (resumable _ raised).2.2 code message decided rfl⟩ ?_ ?_ pending
      (fun next same => ?_) exits ran
    · cases resumed : resume with
      | none => simp [resumed] at held
      | some next => rw [resumed] at held; exact (resumable next resumed).2.1 waiting held
    · obtain ⟨queue, _, kept, rest⟩ := popped
      obtain ⟨found, rfl⟩ := rest
      exact Laws.State.Counted.congr (before := queue) rfl (.refl _)
        ((runs _).triggered queue _ _ trigger _ _ kept (Laws.State.mem_allSignals_of found)).1
    · obtain ⟨queue, _, kept, rest⟩ := popped
      obtain ⟨found, rfl⟩ := rest
      exact fun id left => Laws.State.OccurrenceGrows.of_same rfl rfl rfl (.of_eq rfl) id
        (((runs _).triggered queue _ _ trigger _ _ kept (Laws.State.mem_allSignals_of found)).2 id left)
    obtain ⟨queue, _, kept, rest₁⟩ := popped
    obtain ⟨found, same'⟩ := rest₁
    refine ⟨queue, kept, by rw [same']; exact .of_same rfl rfl (.of_eq rfl), ?_, by rw [same'], by rw [same']⟩
    exact Laws.Step.mem_resumesOf.mpr ⟨_, _, _, _, same ▸ Laws.State.mem_allSignals_of found⟩
  handlerCompleted _ _ _ _ holds stands ran := by
    obtain ⟨entry, inside, named⟩ := stands
    exact handlerCompleted_keeps (runs _) holds (List.mem_map.mpr ⟨entry, inside, named⟩) ran
  ready _ _ _ _ _ _ holds stands _ ran := by
    obtain ⟨entry, inside, named⟩ := stands
    exact ready_keeps (runs _) holds (List.mem_map.mpr ⟨entry, inside, named⟩) ran
  handlerEnded _ _ _ _ holds stands ran := by
    obtain ⟨entry, inside, named⟩ := stands
    exact handlerEnded_keeps (runs _) holds (List.mem_map.mpr ⟨entry, inside, named⟩) ran

/-- Recording the journal facts of writes is steady. -/
theorem recordWrites_steady (s : State) (facts : List WriteFact) : Laws.State.Steady s (s.recordWrites facts) := by
  rw [Laws.State.recordWrites_eq]
  exact ⟨rfl, rfl, .refl _, rfl, fun _ => id, Laws.State.instanceOf_congr rfl rfl, rfl, fun _ => id,
    ⟨[], (List.append_nil _).symm, fun _ none => by cases none⟩, .refl _⟩

/-- Holding a variable for the transaction alone is steady. -/
theorem holdTransient_steady (s : State) (target : ScopeOccurrenceId) (name : String) :
    Laws.State.Steady s (s.holdTransient target name) := by
  rw [Laws.State.holdTransient_eq]
  exact ⟨rfl, rfl, .refl _, rfl, fun _ => id, Laws.State.instanceOf_congr rfl rfl, rfl, fun _ => id,
    ⟨[], (List.append_nil _).symm, fun _ none => by cases none⟩, .refl _⟩

/-- What a variable write changes, it changes alone, so a raise's search reads the same. -/
theorem steady_of_same {before after : State} (same : Laws.State.SameButVariables before after) :
    Laws.State.Steady before after :=
  ⟨same.occurrences, same.scopes,
    .of_same (congrArg (List.map ScopeOccurrence.id) same.scopes) same.scopeOrdinals same.occurrenceOrdinals
      (.of_eq same.issued),
    same.scopeOrdinals, fun _ named => by
    unfold Laws.State.Queued at named ⊢
    rwa [same.signals, same.tokens] at named, same.instances, same.activations, fun _ inside => same.slots ▸ inside,
    ⟨[], by simp [same.signals], by simp⟩, .of_eq same.issued⟩

/-- The hooks the registered raise's search takes keep `inv` and what the search reads
(`Laws.Propagation.SearchHooks`): Data's writes, Work's Error-path ones among them, change only variables, and
Compensation's drop keeps what `CompensationKeeps.dropWithin` says. -/
theorem registeredSearch (ops : FeatureOps inv) (compensation : CompensationKeeps inv) (facts : Laws.Step.StateFacts)
    (ctx : Ctx)
    {propagation : Feature.Propagation.PropagationHooks}
    (mapped : propagation.mappedErrorOutputs = Feature.Work.mappedErrorOutputs Feature.Data.writeOutputs)
    (caught : ∀ ctx scope writes state, propagation.writeCaught ctx scope writes state =
      Feature.Data.writeOutputs ctx scope writes { rule := .outward, source := state.scopeSource scope } state)
    (call : propagation.callOutputs = Feature.Work.raisedCallOutputs Feature.Data.writeOutputs)
    (drop : propagation.dropRuns = Feature.Compensation.dropWithin)
    (stand : propagation.standBefore = Feature.Flow.standBefore) :
    Laws.Propagation.SearchHooks ctx (inv ctx.program) propagation :=
  have written : ∀ scope writes writer state after, inv ctx.program state →
      (writer.rule = .own → ∃ entry ∈ state.scopes, entry.id = scope) →
      Feature.Data.writeOutputs ctx scope writes writer state = .ok after →
      inv ctx.program after ∧ Laws.State.Steady state after ∧ after.slots.instances = state.slots.instances :=
    fun _ _ _ state _ holds stands ran =>
    ⟨(Laws.Data.writeOutputs_keeps (dataOps ops.operations facts ctx.program) holds stands ran).1,
      Laws.Data.writeOutputs_induction (Laws.State.Steady state)
        (fun _ _ _ _ _ steady => steady.trans (steady_of_same (Laws.State.setVariableAs_same _ _ _ _ _)))
        (fun s facts steady => steady.trans (recordWrites_steady s facts))
        (fun s target name steady => steady.trans (holdTransient_steady s target name)) (.refl _) ran,
      Laws.Data.writeOutputs_induction (fun t => t.slots.instances = state.slots.instances)
        (fun s offered target name value same =>
          (congrArg (·.instances) (Laws.State.setVariableAs_same s offered target name value).slots).trans same)
        (fun s facts same => by rw [Laws.State.recordWrites_eq]; exact same)
        (fun s target name same => by rw [Laws.State.holdTransient_eq]; exact same) rfl ran⟩
  { mappedErrorOutputs := fun origin _ state _ holds ran => by
      rw [mapped] at ran
      refine Laws.Work.mappedErrorOutputs_keeps (motive := fun s => inv ctx.program s ∧ Laws.State.Steady state s ∧
          s.slots.instances = state.slots.instances)
        (fun _ _ _ _ _ ⟨kept, steady, instances⟩ wrote => ?_) ⟨holds, .refl _, rfl⟩ ran
      obtain ⟨kept, more, moreInstances⟩ := written _ _ _ _ _ kept (fun same => by cases same) wrote
      exact ⟨kept, steady.trans more, moreInstances.trans instances⟩
    writeCaught := fun _ _ _ _ holds ran => written _ _ _ _ _ holds (fun same => by cases same) (caught _ _ _ _ ▸ ran)
    callOutputs := fun _ state _ holds _ ran => by
      rw [call] at ran
      refine Laws.Work.raisedCallOutputs_keeps (motive := fun s => inv ctx.program s ∧ Laws.State.Steady state s ∧
          s.slots.instances = state.slots.instances)
        (fun _ _ _ _ _ ⟨kept, steady, instances⟩ stands wrote => ?_) ⟨holds, .refl _, rfl⟩ ran
      obtain ⟨kept, more, moreInstances⟩ := written _ _ _ _ _ kept (steady.scopes ▸ stands) wrote
      exact ⟨kept, steady.trans more, moreInstances.trans instances⟩
    dropRuns := fun scope _ holds => by
      rw [drop]
      exact ⟨(compensation.dropWithin ctx scope _ holds).1, (compensation.dropWithin ctx scope _ holds).2,
        by rw [Laws.Compensation.dropWithin_spec, Laws.State.dropRuns_eq]⟩
    standBefore := fun _ _ _ _ holds stands ran =>
      Laws.Flow.standBefore_keeps (ops.flow _) holds stands (fun _ same => by cases same) (stand ▸ ran) }

/-- `Hooks.raise` keeps `inv` for a raise whose host is settled and whose origin, an Event's, names begun occurrences,
taken off a queue that kept `inv`. -/
theorem raise_keeps {inv : State → Prop} {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks}
    (ops : Laws.Propagation.PropagationOps ctx.program inv) (search : Laws.Propagation.SearchHooks ctx inv hooks)
    {raised : Raised} {origin : Origin} {state after : State} {carried : Bool} (holds : inv state)
    (settled : Laws.Propagation.HostSettled origin state) (thrown : Laws.Propagation.Thrown ctx.program origin state)
    (popped : Laws.State.Popped inv (.raise raised origin) state)
    (ran : Feature.Propagation.raise hooks ctx raised origin state = .ok (after, carried)) : inv after := by
  rcases Laws.Propagation.raise_spec ran with ⟨boundary, writes, host, rest⟩ | searched
  · obtain ⟨written, ⟨hosted, inside, -⟩, wrote, made⟩ := rest
    obtain ⟨kept, steady, instances⟩ := search.mappedErrorOutputs _ _ _ _ holds wrote
    rcases made with rfl | stood
    case inr => exact Laws.Propagation.standCaught_keeps search
                  (Laws.Propagation.raisedLeave_keeps ops kept ((settled.steady steady) host hosted)).1 stood
    obtain ⟨kept, carrying, carryingInstances⟩ := Laws.Propagation.carryUnoffered_keeps ops _ kept
    obtain ⟨kept, leaving, leavingInstances⟩ := Laws.Propagation.raisedLeave_keeps ops kept ((settled.steady (steady.trans carrying)) host hosted)
    have steady := (steady.trans carrying).trans leaving
    have instances := (leavingInstances.trans carryingInstances).trans instances
    obtain ⟨queue, _, queued, rest₁⟩ := popped
    obtain ⟨heads, shape⟩ := rest₁
    have scopes : state.scopes = queue.scopes := by rw [shape]
    have entries : state.slots.instances = queue.slots.instances := by rw [shape]
    obtain ⟨linked, listed⟩ := Laws.Propagation.boundariesOf_sourced inside
    exact (Laws.Propagation.boundaryFire_keeps ops _ _ _ _ _ kept (Laws.Propagation.boundariesOf_boundaryOf inside)
      (Laws.Flow.Anchored.held queued
        ((show Laws.State.ScopeGrows queue state by rw [shape]; exact .of_same rfl rfl (.of_eq rfl)).trans steady.grows)
        (fun _ member => by rw [steady.scopes, scopes] at member; exact member)
        (fun _ _ found => by rw [instances, entries] at found; exact found) linked
        (.inr ⟨raised, origin, Laws.State.mem_allSignals_of heads, rfl, rfl⟩)) listed).1
  · exact Laws.Propagation.searchScopes_keeps ops search popped _ _ _ _ _ holds settled thrown (.refl _)
      (Laws.Propagation.ownStart_reached ctx origin state) searched

/-- Writing a Scope's start values changes the variable sets alone, so it keeps the begin's frame. -/
theorem writeOutputs_frame {ctx : Ctx} {scope : ScopeOccurrenceId} {writes : List (String × Value)} {writer : Writer}
    {state after : State} (ran : Feature.Data.writeOutputs ctx scope writes writer state = .ok after) :
    Laws.Step.BeginFrame state after := by
  obtain ⟨scopeMap, scopeOrdinals, occurrenceMap, ⟨items, tokens, counters, ⟨signals, instances, slots, issued⟩⟩⟩ :=
    Laws.Data.writeOutputs_induction (fun s => s.scopeMap = state.scopeMap ∧ s.scopeOrdinals = state.scopeOrdinals ∧
      s.occurrenceMap = state.occurrenceMap ∧ s.openItems = state.openItems ∧
      Laws.State.allQueuedTokens s = Laws.State.allQueuedTokens state ∧
      s.occurrenceOrdinals = state.occurrenceOrdinals ∧ Laws.State.allSignals s = Laws.State.allSignals state ∧
      (∀ x, s.instanceOf x = state.instanceOf x) ∧ s.slots = state.slots ∧ s.issued = state.issued)
      (fun s offered target name value kept => by
        have same := Laws.State.setVariableAs_same s offered target name value
        exact ⟨same.scopeMap.trans kept.1, same.scopeOrdinals.trans kept.2.1, same.occurrenceMap.trans kept.2.2.1,
          same.items.trans kept.2.2.2.1, same.tokens.trans kept.2.2.2.2.1, same.occurrenceOrdinals.trans kept.2.2.2.2.2.1,
          same.signals.trans kept.2.2.2.2.2.2.1, fun x => (same.instances x).trans (kept.2.2.2.2.2.2.2.1 x),
          same.slots.trans kept.2.2.2.2.2.2.2.2.1, same.issued.trans kept.2.2.2.2.2.2.2.2.2⟩)
      (fun s facts kept => by
        have steady := (recordWrites_steady s facts).instances
        rw [Laws.State.recordWrites_eq] at steady ⊢
        exact ⟨kept.1, kept.2.1, kept.2.2.1, kept.2.2.2.1, kept.2.2.2.2.1, kept.2.2.2.2.2.1, kept.2.2.2.2.2.2.1,
          fun x => (steady x).trans (kept.2.2.2.2.2.2.2.1 x), kept.2.2.2.2.2.2.2.2⟩)
      (fun s target name kept => by
        have steady := (holdTransient_steady s target name).instances
        rw [Laws.State.holdTransient_eq] at steady ⊢
        exact ⟨kept.1, kept.2.1, kept.2.2.1, kept.2.2.2.1, kept.2.2.2.2.1, kept.2.2.2.2.2.1, kept.2.2.2.2.2.2.1,
          fun x => (steady x).trans (kept.2.2.2.2.2.2.2.1 x), kept.2.2.2.2.2.2.2.2⟩)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩ ran
  exact Laws.Step.BeginFrame.of_eqs scopeMap scopeOrdinals occurrenceMap items tokens counters signals instances slots
    issued

/-- Deleting one name changes the variable sets and the write log alone, so it keeps the begin's frame. -/
theorem removeAt_frame {source : WriteSource} {state : State} {name : String} {owner : Option ScopeOccurrenceId} :
    Laws.Step.BeginFrame state (Feature.Data.removeAt source state name owner) := by
  obtain ⟨scopeMap, scopeOrdinals, occurrenceMap, ⟨items, tokens, counters, ⟨signals, instances, slots, issued⟩⟩⟩ :=
    Laws.Data.removeAt_induction (source := source) (name := name) (owner := owner)
      (fun s => s.scopeMap = state.scopeMap ∧ s.scopeOrdinals = state.scopeOrdinals ∧
      s.occurrenceMap = state.occurrenceMap ∧ s.openItems = state.openItems ∧
      Laws.State.allQueuedTokens s = Laws.State.allQueuedTokens state ∧
      s.occurrenceOrdinals = state.occurrenceOrdinals ∧ Laws.State.allSignals s = Laws.State.allSignals state ∧
      (∀ x, s.instanceOf x = state.instanceOf x) ∧ s.slots = state.slots ∧ s.issued = state.issued)
      (fun s target name kept => by
        have same := Laws.State.removeVariable_same s target name
        exact ⟨same.scopeMap.trans kept.1, same.scopeOrdinals.trans kept.2.1, same.occurrenceMap.trans kept.2.2.1,
          same.items.trans kept.2.2.2.1, same.tokens.trans kept.2.2.2.2.1, same.occurrenceOrdinals.trans kept.2.2.2.2.2.1,
          same.signals.trans kept.2.2.2.2.2.2.1, fun x => (same.instances x).trans (kept.2.2.2.2.2.2.2.1 x),
          same.slots.trans kept.2.2.2.2.2.2.2.2.1, same.issued.trans kept.2.2.2.2.2.2.2.2.2⟩)
      (fun s facts kept => by
        have steady := (recordWrites_steady s facts).instances
        rw [Laws.State.recordWrites_eq] at steady ⊢
        exact ⟨kept.1, kept.2.1, kept.2.2.1, kept.2.2.2.1, kept.2.2.2.2.1, kept.2.2.2.2.2.1, kept.2.2.2.2.2.2.1,
          fun x => (steady x).trans (kept.2.2.2.2.2.2.2.1 x), kept.2.2.2.2.2.2.2.2⟩)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
  exact Laws.Step.BeginFrame.of_eqs scopeMap scopeOrdinals occurrenceMap items tokens counters signals instances slots
    issued

/-- Applying a listener's or a script's variable operations changes the variable sets and the write log alone, so it
keeps the begin's frame. -/
theorem applyOps_frame {α : Type} {held : α → String → Option Value → Option α} {ctx : Ctx} {start : ScopeOccurrenceId}
    {own : Unit → Except Failure (Option ScopeOccurrenceId)} {source : WriteSource} {operations : List VariableOp}
    {carried : α} {state : State} {result : α × State}
    (ran : Feature.Data.applyOps held ctx start own source operations carried state = .ok result) :
    Laws.Step.BeginFrame state result.2 :=
  Laws.Data.applyOps_induction (Laws.Step.BeginFrame state) (fun _ _ _ _ _ kept _ wrote => kept.trans (writeOutputs_frame wrote))
    (fun _ _ _ kept => kept.trans removeAt_frame) (.refl _) ran

/-- `HookContract.writeFrame` of the registered hooks: writing a Scope's start values keeps the begin's frame. -/
theorem registered_writeFrame :
    ∀ ctx scope writes rule state after,
      Registry.hooks.writeOutputs ctx scope writes rule state = .ok after → Laws.Step.BeginFrame state after := by
  intro ctx scope writes rule state after ran
  rw [Laws.Registry.hooks_writeOutputs] at ran
  exact writeOutputs_frame ran

/-- The begin's frame with every item kept hung, which a site's listeners keep where none raised. -/
theorem listenerFrames : Laws.Listeners.Frames fun before after => Laws.Step.BeginFrame before after ∧ Laws.Step.Hung before after :=
  ⟨fun _ => ⟨.refl _, fun item inside => ⟨item, inside, rfl, rfl⟩⟩, fun first second =>
    ⟨first.1.trans second.1, first.2.trans second.2⟩, fun moved _ member => moved.1.occurrences _ member⟩

/-- The begin's frame, which a flow's take listeners keep where none raised. -/
theorem takeFrames : Laws.Listeners.Frames Laws.Step.BeginFrame :=
  ⟨Laws.Step.BeginFrame.refl, fun first second => first.trans second, fun moved _ member => moved.occurrences _ member⟩

/-- A listener answer's variable operations, which Data applies: they keep `inv`, the begin's frame and every item. -/
theorem listenerWrites {inv : Program → State → Prop} (ops : FeatureOps inv) (facts : Laws.Step.StateFacts) {ctx : Ctx}
    {α : Type} {held : α → String → Option Value → Option α} {start : ScopeOccurrenceId}
    {own : Unit → Except Failure (Option ScopeOccurrenceId)} {source : WriteSource} {operations : List VariableOp}
    {carried : α} {state : State} {after : α × State} (kept : inv ctx.program state)
    (wrote : Feature.Data.applyOps held ctx start own source operations carried state = .ok after) :
    inv ctx.program after.2 ∧ Laws.Step.BeginFrame state after.2 ∧ Laws.Step.Hung state after.2 := by
  obtain ⟨more, _, _, items⟩ := Laws.Data.applyOps_keeps (dataOps ops.operations facts ctx.program) kept wrote
  exact ⟨more, applyOps_frame wrote, fun item inside => ⟨item, Laws.State.items_same inside items, rfl, rfl⟩⟩

/-- What a called process's listeners keep where none raised: `Laws.Work.CalledFrame`. -/
theorem calledFrames : Laws.Listeners.Frames Laws.Work.CalledFrame :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun first second => ⟨second.1.trans first.1, second.2.1.trans first.2.1, second.2.2.trans first.2.2⟩,
    fun moved _ member => by rw [moved.2.1]; exact member⟩

/-- A called process's listeners under the registered hooks keep `inv` and `Laws.Work.CalledFrame`: their writes are
Data's, outward from the called root, which change no scope occurrence, occurrence or slot. -/
theorem registered_calledListened {inv : Program → State → Prop} (ops : FeatureOps inv) (facts : Laws.Step.StateFacts)
    (ctx : Ctx) : Laws.Work.CalledListened (inv ctx.program) (Registry.workHooks.calledListen ctx) := by
  intro _ _ _ _ _ holds ran
  rw [Laws.Registry.workHooks_calledListen] at ran
  exact Laws.Listeners.calledListen_keeps calledFrames
    (fun _ _ _ _ _ _ _ kept wrote => by
      rw [Laws.Registry.listenersHooks_apply] at wrote
      obtain ⟨more, scopes, occurrences, _⟩ := Laws.Data.applyOps_keeps (dataOps ops.operations facts ctx.program) kept wrote
      exact ⟨more, scopes, occurrences, Laws.Data.applyOps_slots wrote⟩) holds ran

/-- A Call's stand of its called process's marked start under the registered hooks keeps `inv` (R-37): Flow opens the
job in the called root, which stands. -/
theorem registered_calledStood {inv : Program → State → Prop} (ops : FeatureOps inv) (ctx : Ctx) :
    Laws.Work.CalledStood (inv ctx.program) (Registry.workHooks.standCalled ctx) := by
  intro _ _ _ _ holds stands ran
  rw [Laws.Registry.workHooks_standCalled] at ran
  exact Laws.Flow.standBefore_keeps (ops.flow _) holds stands (fun _ same => by cases same) ran

/-- A Call's opening of its called root's Event Sub-Process starts under the registered hooks keeps `inv`, the scope
occurrences and the slots: Subscriptions arms them in place. -/
theorem registered_calledOpened {inv : Program → State → Prop} (ops : FeatureOps inv) (ctx : Ctx) :
    Laws.Work.CalledOpened (inv ctx.program) (Registry.workHooks.openCalled ctx) := by
  intro _ _ _ holds stands ran
  rw [Laws.Registry.workHooks_openCalled] at ran
  have kept := Laws.Subscriptions.openStarts_frame (ops.subscriptions _) (ops.issuer _) holds stands ran
  exact ⟨kept.1, Laws.State.scopes_congr kept.2.scopeMap, kept.2.slots⟩

/-- The registered hooks keep any invariant every feature's record but Multi-Instance's and Compensation's is filled
for and the Multi-Instance and compensation hooks keep. -/
theorem registered_contract_of {inv : Program → State → Prop} (ops : FeatureOps inv)
    (multiInstance : MultiInstanceKeeps inv) (compensation : CompensationKeeps inv) (facts : Laws.Step.StateFacts) :
    Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites inv where
  arriveStart _ _ _ _ _ _ holds member begun ran := by
    rw [Laws.Registry.hooks_arriveStart] at ran
    exact Laws.Starts.arriveStart_keeps (ops.starts _) holds member begun ran
  enterActivity ctx _ _ _ _ _ _ holds member begun named unscoped unowned ran := by
    rw [Laws.Registry.hooks_enterActivity] at ran
    obtain ⟨kept, proceeds⟩ := Laws.Work.enterActivity_keeps (ops.work _)
      (fun _ _ _ _ _ held wrote =>
        have made := Laws.Data.writeOutputs_keeps (dataOps ops.operations facts ctx.program) held (fun same => by cases same) wrote
        ⟨made.1, made.2.2.1, made.2.1⟩) holds member begun named unscoped unowned ran
    exact ⟨kept, fun some_ => ⟨(proceeds some_).1, (ops.work _).housed _ _ kept (proceeds some_).1, (proceeds some_).2⟩⟩
  behaveActivity _ _ _ _ _ _ _ _ holds member begun unstarted role unowned _ activity ran := by
    rw [Laws.Registry.hooks_behaveActivity] at ran
    exact Laws.Work.behaveActivity_keeps (ops.work _) (Laws.Data.writeOutputs_keeps (dataOps ops.operations facts _)) holds
      member begun unstarted role unowned activity (registered_calledOpened ops _) (registered_calledStood ops _) ran
  enterBody _ _ _ _ occurrence _ _ _ holds member begun body named looped newest unentered ran := by
    rw [Laws.Registry.hooks_enterBody] at ran
    have kept := multiInstance.enter _ _ _ _ _ _ _ _ holds member begun body named looped newest unentered ran
    refine ⟨kept, fun _ some_ => ?_⟩
    rcases Laws.MultiInstance.enterBody_spec ran with ⟨_, none_⟩ | ⟨entered, _⟩
    · rw [some_] at none_; cases none_
    refine ⟨?_, (ops.work _).housed _ _ kept ?_⟩ <;> rw [entered, Laws.State.enterScope_eq] <;> exact member
  behaveBody _ _ _ _ _ _ _ _ _ _ holds member begun body named looped begunHolds begunMember newest unentered entry frame
      ran := by
    rw [Laws.Registry.hooks_behaveBody] at ran
    rw [Laws.Registry.hooks_enterBody] at entry
    exact multiInstance.behave _ _ _ _ _ _ _ _ _ _ holds member begun body named looped begunHolds begunMember newest
      unentered entry frame ran
  enterSubProcess _ _ _ _ _ _ _ _ holds member begun named unowned ready ran := by
    rw [Laws.Registry.hooks_enterSubProcess] at ran
    obtain ⟨kept, proceeds⟩ := Laws.Scopes.enterSubProcess_keeps (ops.scopes _) holds member begun named unowned ready ran
    exact ⟨kept, fun scope some_ => have ⟨present, entered, ready⟩ := proceeds scope some_
      ⟨present, (ops.work _).housed _ _ kept present, entered, ready⟩⟩
  behaveSubProcess _ _ _ _ _ _ _ _ holds named _ _ entered ready ran := by
    rw [Laws.Registry.hooks_behaveSubProcess] at ran
    exact Laws.Scopes.behaveSubProcess_keeps (ops.scopes _) holds named entered ready ran
  startValues _ _ _ _ _ _ ran := by
    rw [Laws.Registry.hooks_startValues] at ran
    exact Laws.Starts.startValues_clock ran
  openRoot _ _ _ holds stands ran := by
    rw [Laws.Registry.hooks_openRoot] at ran
    have opened := Laws.Subscriptions.openRoot_frame (ops.subscriptions _) (ops.issuer _) holds stands ran
    exact ⟨opened.1, opened.2.begin⟩
  openBegun _ _ _ _ _ _ holds member begun stands opens ran := by
    rw [Laws.Registry.hooks_openBegun] at ran
    have opened := Laws.Subscriptions.openBegun_frame (ops.subscriptions _) (ops.issuer _) holds member begun stands
      (fun scope same => (opens.entered scope same).2.stands) ran
    exact ⟨opened.1, opened.2.begin, opened.2.reads⟩
  openTimers _ _ _ _ _ _ holds member begun stands activity ran := by
    rw [Laws.Registry.hooks_openTimers] at ran
    have opened := Laws.Work.openTimers_frame (ops.work _) (ops.issuer _) holds member begun
      (have ⟨entry, inside, named⟩ := stands; List.mem_map.mpr ⟨entry, inside, named⟩) activity ran
    exact ⟨opened.1, opened.2.begin, opened.2.reads⟩
  evaluateTaken _ _ _ _ _ _ holds ran := by
    rw [Laws.Registry.hooks_evaluateTaken] at ran
    have evaluated := Laws.Subscriptions.evaluateTaken_frame (ops.subscriptions _) holds ran
    exact ⟨evaluated.1, evaluated.2.begin⟩
  evaluateRoot _ _ _ _ _ holds ran := by
    rw [Laws.Registry.hooks_evaluateRoot] at ran
    have evaluated := Laws.Subscriptions.evaluateRoot_frame (ops.subscriptions _) holds ran
    exact ⟨evaluated.1, evaluated.2.begin⟩
  evaluateBegun _ _ _ _ _ _ _ _ holds ran := by
    rw [Laws.Registry.hooks_evaluateBegun] at ran
    have evaluated := Laws.Subscriptions.evaluateBegun_frame (ops.subscriptions _) holds ran
    exact ⟨evaluated.1, evaluated.2.begin, Laws.Subscriptions.evaluateBegun_hung ran, evaluated.2.reads⟩
  arriveGateway _ _ _ _ _ _ holds member begun named ran := by
    rw [Laws.Registry.hooks_arriveGateway] at ran
    exact Laws.Flow.arriveGateway_keeps (ops.join _) holds member begun named ran
  enterEvent _ _ _ _ _ _ holds member begun named unscoped unowned ran := by
    rw [Laws.Registry.hooks_enterEvent] at ran
    exact Laws.Work.enterEvent_keeps (ops.work _) holds member begun named unscoped unowned ran
  openCatch _ _ _ _ _ holds member begun unstarted role reservable caught ran := by
    rw [Laws.Registry.hooks_openCatch] at ran
    exact Laws.Subscriptions.openCatch_keeps (ops.subscriptions _) holds member begun unstarted role reservable caught ran
  behaveCatch _ _ _ _ holds ran := by
    rw [Laws.Registry.hooks_behaveCatch] at ran
    exact Laws.Subscriptions.behaveCatch_keeps (ops.subscriptions _) holds ran
  arriveThrow _ _ _ _ _ _ _ holds member begun unstarted role named event throws begunFrom ran := by
    rw [Laws.Registry.hooks_arriveThrow] at ran
    exact Laws.Propagation.arriveThrow_keeps (ops.propagation _) holds member begun unstarted role named
      (by rw [event]; rfl) (.of_event event throws) begunFrom ran
  arriveLink _ _ _ _ _ _ holds member begun named ran := by
    rw [Laws.Registry.hooks_arriveLink] at ran
    exact Laws.Flow.arriveLink_keeps (ops.flow _) holds member begun named ran
  completeScope _ _ _ _ _ _ _ holds member owned link ran := by
    rw [Laws.Registry.hooks_completeScope] at ran
    exact Laws.Scopes.completeScope_keeps (ops.scopes _) holds member owned link ran
  completeCall _ _ _ _ _ _ _ holds member owned link ran := by
    rw [Laws.Registry.hooks_completeCall] at ran
    exact Laws.Work.completeCall_keeps (ops.work _) (Laws.Data.writeOutputs_keeps (dataOps ops.operations facts _)) holds
      member owned link (registered_calledListened ops facts _) ran
  completeBody _ _ _ _ _ _ _ holds member ran := by
    rw [Laws.Registry.hooks_completeBody] at ran
    exact multiInstance.completeBody _ _ _ _ _ _ _ holds member ran
  completeUserTask _ _ _ _ _ _ _ holds member task activity ran := by
    rw [Laws.Registry.hooks_completeUserTask] at ran
    exact Laws.Work.completeUserTask_keeps (ops.work _) (Laws.Data.writeOutputs_keeps (dataOps ops.operations facts _))
      holds member task activity ran
  updateUserTask _ _ _ _ _ _ holds member task ran := by
    rw [Laws.Registry.hooks_updateUserTask] at ran
    exact Laws.Work.updateUserTask_keeps (ops.work _) holds member task ran
  effectResult _ _ _ _ _ holds member effect ran := by
    rw [Laws.Registry.hooks_effectResult] at ran
    exact Laws.Work.effectResult_keeps (ops.work _) (fun _ _ _ _ _ _ _ kept wrote =>
      have applied := Laws.Data.applyOpsAt_keeps (dataOps ops.operations facts _) kept wrote
      ⟨applied.1, fun _ inside => Laws.State.items_same inside applied.2.2.2.symm⟩)
      (Laws.Data.writeOutputs_keeps (dataOps ops.operations facts _)) holds member effect ran
  retryIncident _ _ _ _ _ holds member incident ran := by
    rw [Laws.Registry.hooks_retryIncident] at ran
    exact Laws.Work.retryIncident_keeps (ops.work _) holds member incident ran
  cancelIncidentProcess _ _ _ holds ran := by
    rw [Laws.Registry.hooks_cancelIncidentProcess] at ran
    exact Laws.Work.cancelIncidentProcess_keeps (ops.work _) holds ran
  setJobRetries _ _ _ _ _ _ holds member ran := by
    rw [Laws.Registry.hooks_setJobRetries] at ran
    exact Laws.Subscriptions.setJobRetries_keeps (ops.subscriptions _) holds member ran
  triggerActivity _ _ _ _ _ _ _ holds member activity ran := by
    rw [Laws.Registry.hooks_triggerActivity] at ran
    exact Laws.Work.triggerActivity_keeps (ops.work _) (Laws.Data.writeOutputs_keeps (dataOps ops.operations facts _)) holds member activity ran
  trigger _ _ _ _ _ holds member first ran := by
    rw [Laws.Registry.hooks_trigger] at ran
    exact Laws.Subscriptions.trigger_keeps (ops.subscriptions _) holds member first (fun _ _ _ _ held stands stood => by
      rw [Laws.Registry.subscriptionsHooks_standBefore] at stood
      exact Laws.Flow.standBefore_keeps (ops.flow _) held stands (fun _ same => by cases same) stood)
      (fun _ _ held present => Laws.Scopes.interruptInside_keeps (ops.scopes _) held present) ran
  raise ctx _ _ _ _ _ holds raisable settled popped ran := by
    rw [Laws.Registry.hooks_raise] at ran
    exact raise_keeps (ops.propagation _) (registeredSearch ops compensation facts ctx (by simp only)
      (fun _ _ _ _ => by simp only) (by simp only) (by simp only) (by simp only)) holds settled
      (fun event => (raisable event).2.2)
      popped ran
  compensate _ _ _ _ _ _ _ _ holds stands resumable pending exits popped ran := by
    rw [Laws.Registry.hooks_compensate] at ran
    exact compensation.compensate _ _ _ _ _ _ _ _ holds stands resumable pending exits popped ran
  compensationReady _ _ _ _ _ _ holds stands popped ran := by
    rw [Laws.Registry.hooks_compensationReady] at ran
    exact compensation.ready _ _ _ _ _ _ holds stands popped ran
  leave _ occurrence state _ holds _ ran := by
    rw [Laws.Registry.hooks_leave] at ran
    obtain ⟨kept, disarmed⟩ := Laws.Subscriptions.leave_keeps (ops.subscriptions _) holds ran
    subst disarmed
    exact ⟨kept, disarm_frame (ops.indexed _ _ holds).1 (ops.indexed _ _ holds).2 occurrence.id
      ((Laws.Subscriptions.leave_keptOutside ran).mono registeredWrites_leave)⟩
  listen ctx occurrence _ _ _ _ _ holds member begun ran := by
    rw [Laws.Registry.hooks_listen] at ran
    exact Laws.Listeners.listen_keeps (ops.listeners _) listenerFrames (fun _ _ _ _ _ _ _ kept _ wrote =>
      listenerWrites ops facts kept (Laws.Registry.listenersHooks_apply ▸ wrote)) holds member begun ran
  take ctx _ _ _ _ _ _ _ holds stands _ present ran := by
    rw [Laws.Registry.hooks_take] at ran
    exact Laws.Listeners.take_keeps (ops.listeners _) takeFrames
      (fun _ _ _ _ _ _ _ kept _ wrote => by
        rw [Laws.Registry.listenersHooks_apply] at wrote
        exact ⟨(Laws.Data.applyOps_keeps (dataOps ops.operations facts ctx.program) kept wrote).1, applyOps_frame wrote⟩)
      (fun moved ⟨stands, taken⟩ => ⟨moved.scopeStands stands, taken.step moved.scopes moved.slots⟩) holds
      ⟨stands, present⟩ ran
  writeOutputs := registered_writeOutputs ops.operations facts
  writeFrame := registered_writeFrame
  removeVariables := registered_removeVariables ops.operations facts
  completed _ _ _ _ holds member ran := by
    rw [Laws.Registry.hooks_completed] at ran
    exact compensation.completed _ _ _ _ holds member ran
  outflow _ _ _ _ _ holds stands _ flowing continues ran := by
    rw [Laws.Registry.hooks_outflow] at ran
    exact Laws.Flow.outflow_keeps (ops.flow _).toOutflowOps holds stands flowing continues ran
  standBefore _ _ _ _ _ _ holds stands ends ran := by
    rw [Laws.Registry.hooks_standBefore] at ran
    exact Laws.Flow.standBefore_keeps (ops.flow _) holds stands ends ran
  instanceCompleted _ _ _ _ _ _ holds stands ran := by
    rw [Laws.Registry.hooks_instanceCompleted] at ran
    obtain ⟨entry, inside, named⟩ := stands
    exact multiInstance.instanceLeft _ _ _ _ _ holds (List.mem_map.mpr ⟨entry, inside, named⟩)
      (Laws.MultiInstance.instanceCompleted_left ran)
  instanceEnded _ _ _ _ _ holds stands ran := by
    rw [Laws.Registry.hooks_instanceEnded] at ran
    obtain ⟨entry, inside, named⟩ := stands
    exact multiInstance.instanceLeft _ _ _ _ _ holds (List.mem_map.mpr ⟨entry, inside, named⟩)
      (Laws.MultiInstance.instanceEnded_left ran)
  handlerCompleted _ _ _ _ holds stands ran := by
    rw [Laws.Registry.hooks_handlerCompleted] at ran
    exact compensation.handlerCompleted _ _ _ _ holds stands ran
  handlerEnded _ _ _ _ holds stands ran := by
    rw [Laws.Registry.hooks_handlerEnded] at ran
    exact compensation.handlerEnded _ _ _ _ holds stands ran
  cancelled ctx _ _ _ holds ran := by
    rw [Laws.Registry.hooks_cancelled] at ran
    exact (Laws.Listeners.cancelledEnds_keeps Laws.Listeners.occurrencesFrames
      (fun _ _ _ _ _ _ _ _ kept wrote => by
        rw [Laws.Registry.listenersHooks_apply] at wrote
        obtain ⟨more, _, occurrences, _⟩ := Laws.Data.applyOps_keeps (dataOps ops.operations facts ctx.program) kept wrote
        exact ⟨more, occurrences⟩)
      (fun _ chain kept => ⟨ops.operations.rewriteFrames _ _ chain kept, by rw [Laws.State.rewriteFrames_eq]⟩) holds ran).1
  processListen ctx _ _ _ _ holds ran := by
    rw [Laws.Registry.hooks_processListen] at ran
    have kept := Laws.Listeners.processListen_keeps listenerFrames
      (fun _ _ _ _ _ _ _ kept wrote => listenerWrites ops facts kept (Laws.Registry.listenersHooks_apply ▸ wrote)) holds ran
    exact ⟨kept.1, kept.2.1⟩
  written _ _ _ _ holds ran := by
    rw [Laws.Registry.hooks_written] at ran
    exact Laws.Subscriptions.offerWrites_keeps (ops.subscriptions _) holds ran
  writtenFrame _ _ _ _ ran := by
    rw [Laws.Registry.hooks_written] at ran
    exact (Laws.Subscriptions.offerWrites_armFrame ran).begin
  delivered := registered_delivered
  select _ _ _ _ _ picked := by
    rw [Laws.Registry.hooks_select] at picked
    exact Laws.Flow.select_lists picked

/-- The registered hooks keep any invariant every feature's record is filled for. -/
theorem registered_contract {inv : Program → State → Prop} (ops : RegisteredOps inv) (facts : Laws.Step.StateFacts) :
    Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites inv :=
  registered_contract_of ops.toFeatureOps (multiInstanceKeeps_of ops.multiInstance)
    (compensationKeeps_of ops.compensation ops.runs) facts

/-- The registered hooks' contract with an outflow's flows read off states that kept `src`, given Flow's record for it:
only the outflow reads them. -/
theorem registered_sourced {inv src : Program → State → Prop} (contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites inv)
    (flow : ∀ program, Laws.Flow.FlowOps program (inv program) (src program)) :
    Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites inv src :=
  { contract with
    outflow := fun _ _ _ _ _ holds stands _ flowing continues ran => by
      rw [Laws.Registry.hooks_outflow] at ran
      exact Laws.Flow.outflow_keeps (flow _).toOutflowOps holds stands flowing continues ran }

/-- Flow's job never fails as `boundary-scope-gone`: its one semantic failure is `job-unplaced`. -/
theorem standBefore_scopeKept {ctx : Ctx} {element : ElementId} {scope : ScopeOccurrenceId} {state : State} :
    Feature.Flow.standBefore ctx element none scope state ≠ .error (.semanticFailure .invariant "boundary-scope-gone") :=
  fun gone => absurd (Laws.Flow.standBefore_unplaced gone).1 (by decide +kernel)

/-- **A caught boundary's job never fails as `boundary-scope-gone`** (R-37, H8) under the registered hooks, at both
catches of a search: a boundary's (`Feature.Propagation.leaveOccurrence`), whose host's parent stands as the host's
scope occurrence does (`Laws.State.parent_mem`), and a compensated subject's at its handler's context (`contextFires`),
whose record's scope occurrence stands (`Laws.Propagation.contextCatcher_some`); the failure is an earlier stage's, as
the job's is `job-unplaced` (`Laws.Flow.standBefore_unplaced`). A raising host's own boundary
(`Feature.Propagation.raise`) is not covered: no state fact places the raise's scope occurrence. -/
theorem registered_caughtStands (ops : FeatureOps inv) (compensation : CompensationKeeps inv) (facts : StateFacts)
    (ctx : Ctx) (formed : ∀ s, inv ctx.program s → Laws.State.WellFormed ctx.program s)
    {propagation : Feature.Propagation.PropagationHooks}
    (mapped : propagation.mappedErrorOutputs = Feature.Work.mappedErrorOutputs Feature.Data.writeOutputs)
    (caught : ∀ ctx scope writes state, propagation.writeCaught ctx scope writes state =
      Feature.Data.writeOutputs ctx scope writes { rule := .outward, source := state.scopeSource scope } state)
    (call : propagation.callOutputs = Feature.Work.raisedCallOutputs Feature.Data.writeOutputs)
    (drop : propagation.dropRuns = Feature.Compensation.dropWithin)
    (stand : propagation.standBefore = Feature.Flow.standBefore) {origin : Origin}
    {boundary : Boundary} {writes : List (String × Value)} {state : State} (holds : inv ctx.program state)
    (settled : Laws.Propagation.HostSettled origin state) :
    (∀ raised (occurrence : ScopeOccurrence) parent, occurrence ∈ state.scopes → occurrence.parent = some parent →
      Feature.Propagation.leaveOccurrence propagation ctx raised origin occurrence parent boundary writes
        state = .error (.semanticFailure .invariant "boundary-scope-gone") →
      (∃ host removed s, Feature.Propagation.catchDecided propagation ctx origin host writes removed s =
        .error (.semanticFailure .invariant "boundary-scope-gone")) ∨
      ∃ s, Feature.Propagation.interruptedOutputs ctx occurrence parent s =
        .error (.semanticFailure .invariant "boundary-scope-gone")) ∧
    ∀ scope, (∃ entry ∈ state.scopes, entry.id = scope) →
      Feature.Propagation.contextFires propagation ctx origin scope boundary writes state =
        .error (.semanticFailure .invariant "boundary-scope-gone") →
      ∃ s, Feature.Propagation.catchDecided propagation ctx origin scope writes none s =
        .error (.semanticFailure .invariant "boundary-scope-gone") := by
  have search := registeredSearch ops compensation facts ctx mapped caught call drop stand
  have keyed := fun s held => (formed s held).distinct.scopesKeyed
  have unplaced : ∀ scope s, propagation.standBefore ctx boundary.id none scope s ≠
      .error (.semanticFailure .invariant "boundary-scope-gone") := fun _ _ job => by
    rw [stand] at job
    exact standBefore_scopeKept job
  refine ⟨fun raised occurrence parent present parented gone => ?_, fun scope stands gone => ?_⟩
  · rcases Laws.Propagation.leaveOccurrence_stands (ops.propagation _) search keyed holds settled
      (Laws.State.parent_mem (formed _ holds).rooted present parented) gone with decided | outputs | ⟨_, job⟩
    · exact .inl decided
    · exact .inr outputs
    · exact (unplaced _ _ job).elim
  · rcases Laws.Propagation.contextFires_stands (ops.propagation _) search keyed holds settled stands gone with
      decided | ⟨_, job⟩
    · exact decided
    · exact (unplaced _ _ job).elim

end Contract

/-- **The registered hooks are offer-stable** (`Laws.Step.OfferStable`): the Gateway hook refuses an offer only by what
`Laws.Flow.arriveGateway_refused_congr` reads. -/
theorem registered_offerStable : Laws.Step.OfferStable Registry.hooks :=
  fun _ _ _ _ _ _ _ _ _ program incoming' agree parkedS parkedT ran same => by
    rw [Laws.Registry.hooks_arriveGateway] at ran ⊢
    exact Laws.Flow.arriveGateway_refused_congr program incoming' agree parkedS parkedT ran same

/-- A queued firing the closure takes off a well-formed queue (`Laws.State.Popped`, as `Laws.Step.signal_keeps` does) that
finds its item at a wait off no Activity runs Subscriptions' `trigger`, which finds the item's catch Event: the `.wait`
arm's `trigger-without-subscription` is unreachable on the `Signal.fire` path. -/
theorem dispatchFire_wait {ctx : Ctx} {key : ItemKey} {fired : Fired} {state : State} {item : OpenItem}
    (popped : Laws.State.Popped (Laws.State.WellFormed ctx.program) (.fire key fired) state)
    (found : state.openItems[key]? = some item) (site : item.site = .wait)
    (unactive : (ctx.program.element? item.element).bind (·.activity?) = none) :
    ∃ subscription, ((ctx.program.element? item.element).bind (·.event?)).bind (·.2.catch?) = some subscription ∧
      Step.dispatchSignal Registry.hooks ctx (.fire key fired) state =
        (if Feature.Subscriptions.retriesExhausted item.kind.view then .error (.rejected "job-retries-exhausted")
          else if Feature.Subscriptions.scheduledSignal fired then
            Feature.Subscriptions.scheduleDelivery item item.id.occurrence state
          else Feature.Subscriptions.fireCatch Registry.subscriptionsHooks ctx subscription none item fired state).mapError
            (Step.locate (some item.element)) := by
  have ⟨fits, subscribed⟩ := Laws.Subscriptions.popped_fire_subscribed popped found site
  have unjobbed := fits
  rw [site] at unjobbed
  obtain ⟨subscription, caught, ran⟩ := Laws.Subscriptions.trigger_waitFits (hooks := Registry.subscriptionsHooks)
    (state := state) (fired := fired) fits site subscribed unactive
  exact ⟨subscription, caught, by
    rw [Laws.Step.dispatchSignal_fire found, Laws.Step.fireItem_trigger unjobbed.1 unactive, Laws.Registry.hooks_trigger, ran]⟩

/-! ## A marked Event Sub-Process's firing under the registered hooks

An Event Sub-Process that stands its `asyncBefore` as a job (R-06, `Program.standsParent`) fires through
`Feature.Subscriptions.standFired`. Its two runtime checks never fail from a well-formed state
(`registered_firingPlaced`, H8), and an interrupting one's clear is the interruption §13.5.4 asks
(`registered_firingInterrupts`), the companion of `Proofs.Cancellation.registered_interruptingStart`. -/

/-- What a standing scope occurrence of a well-formed state declares, an interrupting Event Sub-Process's clear of it
(`Ctx.interruptInside`, nothing kept) keeps: the withdrawal touches neither its entry nor its instance slot, the clear
keeps both for what stands, and the clear's marks write neither. -/
theorem declaredAt_interruptInside {ctx : Ctx} {s : State} {scope : ScopeOccurrenceId} {handled : Option InstanceFailure}
    (formed : Laws.State.WellFormed ctx.program s) (present : scope ∈ Laws.State.scopeIds s) :
    Laws.State.declaredAt ctx.program (ctx.interruptInside scope [] handled s) scope =
      Laws.State.declaredAt ctx.program s scope := by
  have hosted : Laws.State.WellFormed ctx.program (s.withdrawHost scope) ∧
      Laws.State.declaredAt ctx.program (s.withdrawHost scope) scope = Laws.State.declaredAt ctx.program s scope ∧
      scope ∈ Laws.State.scopeIds (s.withdrawHost scope) := by
    rcases Laws.State.withdrawHost_cases s scope with same | ⟨host, same⟩ <;> rw [same]
    · exact ⟨formed, rfl, present⟩
    · have kept : (s.disarm host).scopeMap = s.scopeMap := by rw [Laws.State.disarm_def]
      exact ⟨Laws.State.disarm_wellFormed formed host,
        Laws.State.declaredAt_congr kept (by rw [Laws.State.disarm_def]) scope,
        by simpa only [Laws.State.scopeIds, Laws.State.scopes_congr kept] using present⟩
  have cleared := Laws.State.clearInside_cleared (le := ctx.positionLe) hosted.1 hosted.2.2 []
  obtain ⟨entry, inside, named⟩ := List.mem_map.mp hosted.2.2
  have standing : scope ∈ Laws.State.scopeIds ((s.withdrawHost scope).clearInside ctx.positionLe scope []) :=
    List.mem_map.mpr ⟨entry, (cleared.scopes entry).mpr ⟨inside, fun strict => strict.2 named⟩, named⟩
  have kept := (Laws.State.declaredAt_at (program := ctx.program)
    (Laws.State.scopeEntry_sub cleared.scopesSub (cleared.scopesSub.keyed hosted.1.distinct.scopesKeyed) standing)
    (cleared.instanceSlots _ standing)).trans hosted.2.1
  rw [Laws.Hooks.interruptInside_eq]
  dsimp only
  split <;> split <;> (try rw [Laws.State.handling_eq]) <;> (try rw [Laws.State.interrupt_eq]) <;> exact kept

/-- **A marked Event Sub-Process's firing never fails semantically** (R-06, H8): from a well-formed state of a program
whose element identifiers are distinct, an open start item fires its Event Sub-Process's job in a scope occurrence that
stands (`event-subprocess-scope-gone` unreachable) and declares it (`job-unplaced` unreachable,
`Laws.Flow.standBefore_placed`), since the item stands where `Feature.Subscriptions.openStarts` opened it
(`Laws.State.StartsPlaced`, read through `Laws.State.childrenOf_declaredAt`) and the clear keeps that declaration
(`declaredAt_interruptInside`), as does a closing Timer's cancelled reservation. It fails only as the job's priority
evaluation does (R-43). -/
theorem registered_firingPlaced {ctx : Ctx} {eventSubProcess : ElementId} {interrupting : Bool} {item : OpenItem}
    {values : List (String × Value)} {state : State} {cause : SemanticCause} {code : String}
    (formed : Laws.State.WellFormed ctx.program state) (headers : (ctx.program.elements.map (·.header.id)).Nodup)
    (member : item ∈ itemList state.openItems) (site : item.site = .start)
    (parent : ((ctx.program.element? item.element).bind (·.start?)).bind (·.1.parent) = some eventSubProcess) :
    Feature.Subscriptions.standFired Registry.subscriptionsHooks ctx eventSubProcess interrupting item values state ≠
      .error (.semanticFailure cause code) := by
  have present := formed.owned.itemScopes item member
  obtain ⟨entry, inside, named⟩ := List.mem_map.mp present
  have stands : state.stands item.scope = true := by
    rw [Laws.State.stands_eq, ← named, Laws.State.scopeOf?_of_mem formed.distinct.scopesKeyed inside]; exact Option.isSome_some
  obtain ⟨child, declared, placed⟩ := formed.startsPlaced item member site
  obtain ⟨start, startIn, startNamed, startParent⟩ := placed
  have located : ctx.program.element? item.element = some start :=
    Laws.IL.element?_unique startIn startNamed fun other otherIn same =>
      Laws.State.nodup_map_eq headers otherIn startIn (same.trans startNamed.symm)
  have same : child.header.id = eventSubProcess := by
    rw [located] at parent
    exact Option.some.inj (startParent.symm.trans parent)
  have childIn : child ∈ ctx.program.elements := by
    rw [← Laws.State.childrenOf_declaredAt] at declared
    rcases Laws.State.childrenOf_mem declared with ⟨_, _, listed⟩ | ⟨_, listed⟩
    · exact Laws.IL.mem_processChildren listed
    · exact Laws.IL.mem_children listed
  refine Laws.Subscriptions.standFired_placed stands (declaredAt_interruptInside formed present) fun s kept => ?_
  rw [Laws.Registry.subscriptionsHooks_standBefore]
  refine Laws.Flow.standBefore_placed (List.any_eq_true.mpr ⟨child, ?_, same ▸ Laws.IL.element?_declares childIn⟩)
  rw [Laws.State.childrenOf_declaredAt, kept]
  exact declared

/-- **A marked boundary's firing never fails as `boundary-scope-gone`** (R-37, H8): from a well-formed state, the item's
scope occurrence stands (`Owned.itemScopes`), the delivery values its firing writes first
(`Feature.Subscriptions.boundaryTargets`) keep it, and `Laws.Subscriptions.standBoundary_stands` leaves only the job's
own failure, which is `job-unplaced` (`standBefore_scopeKept`). -/
theorem registered_boundaryStands {ctx : Ctx} {boundary : Boundary} {host : OccurrenceId} {item : OpenItem}
    {fired : Fired} {values : List (String × Value)} {state targeted : State}
    (formed : Laws.State.WellFormed ctx.program state) (member : item ∈ itemList state.openItems)
    (targets : Feature.Subscriptions.boundaryTargets ctx boundary host item fired state = .ok targeted) :
    Feature.Subscriptions.standBoundary Registry.subscriptionsHooks ctx boundary host item values targeted ≠
      .error (.semanticFailure .invariant "boundary-scope-gone") := by
  intro gone
  obtain ⟨entry, inside, named⟩ := List.mem_map.mp (formed.owned.itemScopes item member)
  have stands : targeted.stands item.scope = true := by
    rw [Laws.State.stands_eq, Laws.State.scopeOf?_congr (Laws.Subscriptions.boundaryTargets_scopeMap targets), ← named,
      Laws.State.scopeOf?_of_mem formed.distinct.scopesKeyed inside, Option.isSome_some]
  obtain ⟨_, -, job⟩ := Laws.Subscriptions.standBoundary_stands stands gone
  rw [Laws.Registry.subscriptionsHooks_standBefore] at job
  exact standBefore_scopeKept job

/-- **An interrupting marked Event Sub-Process interrupts at its firing** (R-06, §13.5.4, IMESP): from a well-formed
state, a committed firing through the registered hooks stands its job after the clear of the scope occurrence it fires
in, which withdraws the boundaries of the Sub-Process it interrupts and clears it, keeping nothing
(`Laws.Scopes.InterruptingStart`), and after the values' write there. The begin the job's run makes clears nothing
(`Proofs.Cancellation.registered_interruptingStart` takes `standsParent = false`), so this is where the interruption is
stated for such an Event Sub-Process. -/
theorem registered_firingInterrupts {ctx : Ctx} {eventSubProcess : ElementId} {item : OpenItem}
    {values : List (String × Value)} {state after : State} (formed : Laws.State.WellFormed ctx.program state)
    (member : item ∈ itemList state.openItems)
    (ran : Feature.Subscriptions.standFired Registry.subscriptionsHooks ctx eventSubProcess true item values state =
      .ok after) :
    ∃ cleared, Laws.Scopes.InterruptingStart true item.scope [] state cleared ∧
      Feature.Flow.standBefore ctx eventSubProcess none item.scope (cleared.signal (.write item.scope values
        { rule := .outward, source := cleared.scopeSource item.scope })) = .ok after := by
  obtain ⟨-, stood⟩ := Laws.Subscriptions.standFired_interrupts ran
  rw [Laws.Registry.subscriptionsHooks_standBefore] at stood
  exact ⟨_, Laws.Scopes.interruptInside_interrupts formed (Laws.State.disarm_wellFormed formed)
    (formed.owned.itemScopes item member), stood⟩

/-! ## What a begin's behaviour reads of its entry

A behaviour that re-reads what its entry decided an availability on finds it available: the stages between the entry and
the behaviour keep what an evaluation reads (`Laws.State.ReadsKept`, `Laws.Step.BehavesAt.reads`) where no start
listener runs, so a Call's invocation finds the InputSet its entry found (`call-inputs-unavailable`) and a
Multi-Instance body's behaviour the count or collection its entry read (`multiInstance-read-unavailable`). Each theorem
is stated for every state `afterEntry` hands the behaviour (`Laws.Step.BehavesAt`), which `Laws.Step.afterEntry_behaves`
shows are the only ones it runs on, under any contract of the registered hooks (`registered_contract` gives one). -/

section Reads

open Kernel.Step Kernel.Laws.Step

/-- States that keep what an evaluation reads give every scope occurrence the same context. -/
theorem readsKept_evalContext {before after : State} (reads : Laws.State.ReadsKept before after) (program : Program)
    (scope : ScopeOccurrenceId) : after.evalContext program scope = before.evalContext program scope := by
  rw [Laws.Hooks.evalContext_eq, Laws.Hooks.evalContext_eq, Laws.State.visible_congr reads.scopeMap reads.variables,
    reads.logicalTimeMs]

/-- States that keep what an evaluation reads give every occurrence the same own frame. -/
theorem readsKept_ownScope {before after : State} (reads : Laws.State.ReadsKept before after) (host : OccurrenceId)
    (scope : ScopeOccurrenceId) : after.ownScope host scope = before.ownScope host scope := by
  rw [Laws.State.ownScope_eq, Laws.State.ownScope_eq, Laws.State.ownedBy_def, Laws.State.ownedBy_def, reads.owners,
    reads.scopeMap]

/-- **A Call's invocation finds its InputSet available** (`call-inputs-unavailable`) under hooks that enter an Activity
as Work does and run no start listener at it (`silent`): its entry held it otherwise
(`Laws.Work.enterActivity_callAvailable`), the stages since keep what the copies read, and copies are unavailable only
where their mappings are (`Laws.Work.inputCopies_available`). -/
theorem callInputsAvailable {hooks : Hooks} {hookWrites : PipelineWrites} {inv src : Program → State → Prop}
    (contract : HookContract hooks hookWrites inv src)
    {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome}
    (enters : hooks.enterActivity = Feature.Work.enterActivity write) {ctx : Ctx} {header : Header}
    {payload : ActivityPayload} {work : CallWork} {occurrence : Occurrence} {state entered armed : State} {next : Proceeds}
    (holds : inv ctx.program state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (named : header.id = occurrence.element)
    (unowned : Laws.Flow.OwnsNone state occurrence.id)
    (activity : (ctx.program.element? occurrence.element).bind (·.activity?) = some (header, payload))
    (called : payload.work.call? = some work)
    (silent : ∀ s, hooks.listen ctx occurrence none next.carried s = .ok (s, .silent))
    (entry : activityEntry hooks ctx header payload occurrence state = .ok (entered, some next))
    (handed : BehavesAt hooks ctx occurrence next entered armed) :
    Feature.Work.Call.inputCopies ctx armed occurrence work ≠ .ok none := by
  obtain ⟨result, entering, proceeding⟩ := activityEntry_ok entry
  obtain ⟨inputs, rfl, rfl⟩ := Option.map_eq_some_iff.mp proceeding.symm
  obtain ⟨enteredHolds, proceeds⟩ := contract.enterActivity _ _ _ _ _ _ _ holds member begun named
    (unscoped_of activity?_scope? (by rw [activity]; rfl)) unowned entering
  obtain ⟨stands, standing, -⟩ := proceeds rfl
  rw [enters] at entering
  have reads := handed.reads contract enteredHolds stands begun standing
    ⟨fun opens => .inr (by rw [Laws.IL.activity_envelope activity]; exact opensBoundaries_single opens), fun _ none_ => by cases none_⟩
    (fun _ _ openedHolds frame timing =>
      have timed := contract.openTimers _ _ _ _ _ _ openedHolds (frame.occurrences _ stands) begun
        (frame.scopeStands standing) activity timing
      ⟨timed.1, timed.2.2⟩)
    silent
  refine Laws.Work.inputCopies_available ?_
  rw [Laws.Work.inputsUnavailable_congr (readsKept_ownScope reads _ _) (readsKept_evalContext reads ctx.program _)]
  exact Laws.Work.enterActivity_callAvailable called entering

/-- `callInputsAvailable` for the registered hooks, in a program that declares no execution listener, which admission
establishes for every admitted program (`Laws.AdmissionRegistry.silent_of_admit`). -/
theorem registered_callInputsAvailable {hookWrites : PipelineWrites} {inv src : Program → State → Prop}
    (contract : HookContract Registry.hooks hookWrites inv src) {ctx : Ctx} {header : Header} {payload : ActivityPayload}
    {work : CallWork} {occurrence : Occurrence} {state entered armed : State} {next : Proceeds}
    (unheard : ∀ id, ctx.program.executionListeners id = []) (holds : inv ctx.program state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true) (named : header.id = occurrence.element)
    (unowned : Laws.Flow.OwnsNone state occurrence.id)
    (activity : (ctx.program.element? occurrence.element).bind (·.activity?) = some (header, payload))
    (called : payload.work.call? = some work)
    (entry : activityEntry Registry.hooks ctx header payload occurrence state = .ok (entered, some next))
    (handed : BehavesAt Registry.hooks ctx occurrence next entered armed) :
    Feature.Work.Call.inputCopies ctx armed occurrence work ≠ .ok none :=
  callInputsAvailable contract Laws.Registry.hooks_enterActivity holds member begun named unowned activity called
    (fun _ => by rw [Laws.Registry.hooks_listen]; exact Laws.Listeners.listen_silent unheard) entry handed

/-- **A Multi-Instance body's behaviour finds the count or collection its entry read** (`multiInstance-read-unavailable`)
under hooks that enter a body as Multi-Instance does and run no listener at it (`silent`): the entry decided availability
on the begun state, entering the body's scope occurrence below the body's, which changes nothing the body's scope
occurrence sees (`Laws.State.visible_enterScope`), and the stages since keep what the read reads. -/
theorem bodyReadAvailable {hooks : Hooks} {hookWrites : PipelineWrites} {inv src : Program → State → Prop}
    (contract : HookContract hooks hookWrites inv src) (enters : hooks.enterBody = Feature.MultiInstance.enterBody)
    {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance} {occurrence : Occurrence}
    {state entered armed : State} {next : Proceeds}
    (formed : Laws.State.WellFormed ctx.program state) (holds : inv ctx.program state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (body : occurrence.role = .multiInstanceBody) (named : header.id = occurrence.element)
    (looped : ((ctx.program.element? header.id).bind (·.envelope?)).bind (·.multiInstance) = some loop)
    (newest : state.draft.started.getLast?.map (·.occurrence) = some (Laws.State.key state occurrence))
    (unentered : Laws.Flow.Unentered state occurrence.id)
    (silent : ∀ s, hooks.listen ctx occurrence none next.carried s = .ok (s, .silent))
    (entry : bodyEntry hooks ctx header envelope loop occurrence state = .ok (entered, some next))
    (handed : BehavesAt hooks ctx occurrence next entered armed) :
    Feature.MultiInstance.entryRead ctx loop armed occurrence.scope ≠ .ok none := by
  obtain ⟨scope?, entering, proceeding⟩ := bodyEntry_ok entry
  obtain ⟨scope, rfl, rfl⟩ := Option.map_eq_some_iff.mp proceeding.symm
  obtain ⟨enteredHolds, proceeds⟩ :=
    contract.enterBody _ _ _ _ _ _ _ _ holds member begun body named looped newest unentered entering
  obtain ⟨stands, standing⟩ := proceeds scope rfl
  rw [enters] at entering
  obtain ⟨available, rfl⟩ := Laws.MultiInstance.enterBody_available entering
  have reads := handed.reads contract enteredHolds stands begun standing ⟨fun _ => .inl body, fun _ none_ => by cases none_⟩
    (untimed_reads _) silent
  have present := formed.owned.occurrenceScopes occurrence member
  rw [Laws.MultiInstance.entryRead_congr (readsKept_evalContext reads ctx.program _),
    Laws.MultiInstance.entryRead_congr (before := state) ?_]
  · exact available
  have clock : (state.enterScope header.id occurrence.scope [] (some occurrence.id)).1.logicalTimeMs = state.logicalTimeMs := by
    rw [Laws.State.enterScope_eq]
  rw [Laws.Hooks.evalContext_eq, Laws.Hooks.evalContext_eq, Laws.State.visible_enterScope formed present, clock]

/-- `bodyReadAvailable` for the registered hooks, under every profile and every program: a body runs no listener
(`Laws.Listeners.listen_silent_body`). -/
theorem registered_bodyReadAvailable {hookWrites : PipelineWrites} {inv src : Program → State → Prop}
    (contract : HookContract Registry.hooks hookWrites inv src) {ctx : Ctx} {header : Header} {envelope : Envelope}
    {loop : MultiInstance} {occurrence : Occurrence} {state entered armed : State} {next : Proceeds}
    (formed : Laws.State.WellFormed ctx.program state) (holds : inv ctx.program state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (body : occurrence.role = .multiInstanceBody) (named : header.id = occurrence.element)
    (looped : ((ctx.program.element? header.id).bind (·.envelope?)).bind (·.multiInstance) = some loop)
    (newest : state.draft.started.getLast?.map (·.occurrence) = some (Laws.State.key state occurrence))
    (unentered : Laws.Flow.Unentered state occurrence.id)
    (entry : bodyEntry Registry.hooks ctx header envelope loop occurrence state = .ok (entered, some next))
    (handed : BehavesAt Registry.hooks ctx occurrence next entered armed) :
    Feature.MultiInstance.entryRead ctx loop armed occurrence.scope ≠ .ok none :=
  bodyReadAvailable contract Laws.Registry.hooks_enterBody formed holds member begun body named looped newest unentered
    (fun _ => by
      rw [Laws.Registry.hooks_listen]
      exact Laws.Listeners.listen_silent_body (by rw [body]; exact Laws.State.ActivationRole.isElement_body))
    entry handed

end Reads

end Kernel.Proofs.Step
