module

public import Kernel.Laws.Step
public import Kernel.Laws.Step.OfferKeyed
public import Kernel.Laws.Registry
public import Kernel.Laws.Flow
public import Kernel.Laws.Starts
public import Kernel.Laws.Subscriptions
public import Kernel.Laws.Data
public import Kernel.Laws.Work
public import Kernel.Laws.Propagation
public import Kernel.Proofs.State
public import Kernel.Proofs.Step.Queue
public import Kernel.Proofs.Step.Contract
public import Kernel.Proofs.Cancellation.Registered
public import Kernel.Proofs.MultiInstance
public import Kernel.Proofs.Former
public import Kernel.Proofs.Former.Values
public import Kernel.Proofs.Former.Calls
public import Kernel.Proofs.Former.PlacedFrame
public import Kernel.Proofs.Concurrency
public import Kernel.Laws.Step.Bodied
public import Kernel.Laws.Step.Held
public import Kernel.Laws.Step.Nested

/-! # Proofs: composition over the registered hooks

The proof wave's composition module ([PLAN, proof wave](../../docs/PLAN.md#proof-wave)): it instantiates the
`Step`-generic facts of `Kernel.Laws.Step` with the registered hooks of `Kernel.Laws.Registry` and the feature lemmas
of each `Kernel.Laws.<F>`, and opens no body. Each lane's statement is stated over a hooks parameter at the head of its
own `Kernel.Proofs.<Lane>` module and proved there from hook contracts; a lane closes when this module proves its
statement of `Registry.hooks`. The registered hooks' contract (`Laws.Step.HookContract`) is assembled for any invariant
whose feature records are filled (`Kernel.Proofs.Step.Contract`); this module fills them for `Laws.State.WellFormed`
from `Laws.Step.Operations` and `Laws.Step.StateFacts`. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Step

variable {le : Issue → Issue → Bool}

variable {program : Program}

open Kernel

/-- A flow token moved into an Exclusive Gateway leaves exactly the flows `Laws.Flow.ExclusiveTakes` allows (BPMN 2.0.2
§13.4.2, Table 13.2): the micro-step's body begins a fresh occurrence of the Gateway on that flow in the token's scope
occurrence and enqueues its completion, and nothing else, on the first candidate whose condition holds, else the default.
Each condition reads the variables visible from the token's scope occurrence and the logical time of the state the token
arrived in, so beginning the occurrence changes nothing a condition reads. The body runs under the micro-step's unit as
the issuer (DC12), which no condition reads. -/
def ExclusiveArrival : Prop :=
  ∀ (ctx : Ctx) (unit : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (gateway : ElementId) (header : Header)
    (payload : GatewayPayload) (candidates : List FlowId) (default : Option FlowId) (state after : State),
    ctx.program.target? flow = some gateway →
    ctx.program.element? gateway = some (.gateway header payload) →
    payload.kind = .exclusive candidates default →
    Step.moveToken Registry.hooks ctx unit (.flow flow scope) state = .ok after →
    ∃ next sourceType begun occurrence taken evaluated,
      Step.arrive Registry.hooks ctx flow scope { state with issuing := unit, issueNext := 0 } = .ok next ∧
      { state with issuing := unit, issueNext := 0 }.beginOccurrence { element := gateway, scope, incoming := some flow }
        (Step.roleOf ctx.program { element := gateway, scope, incoming := some flow }) sourceType = (begun, occurrence) ∧
      occurrence.element = gateway ∧ occurrence.scope = scope ∧ occurrence.incoming = some flow ∧
      next = begun.signal (.complete occurrence.id (.flows taken) [] .outward) ∧
      Laws.Flow.ExclusiveTakes candidates default
        (Laws.Flow.candidateHolds ctx
          { variables := state.visible ctx.program scope, nowMs := state.logicalTimeMs, bounds := ctx.program.options.bounds })
        evaluated (some taken)

/-- The representative theorem of P0: `Step`'s token routing and dispatch (`Laws.Step`), the registered Gateway hook
(`Laws.Registry`), Flow's Exclusive Gateway lemma (`Laws.Flow`) and what a condition reads (`Laws.Hooks`,
`Laws.State`), composed without opening a body. -/
theorem exclusiveArrival : ExclusiveArrival := by
  intro ctx unit flow scope gateway header payload candidates default state after target element kind ran
  obtain ⟨_, _, next, ⟨_, arrived, _⟩⟩ := Laws.Step.microStep_ok (Laws.Step.moveToken_flow ran)
  obtain ⟨reached, reachedTarget, begun_⟩ := Laws.Step.arrive_ok arrived
  have same : reached = gateway := Option.some.inj (reachedTarget.symm.trans target)
  subst same
  obtain ⟨sourceType, begun, occurrence, ⟨entered, ⟨_, made, ⟨dispatched, written⟩⟩⟩⟩ := Laws.Step.begin_ok begun_
  obtain ⟨_, unwritten⟩ := (Laws.Step.writeStart_ok written).resolve_right fun ⟨nonempty, _⟩ => nonempty (by simp)
  subst unwritten
  have fresh := Laws.State.beginOccurrence_fresh (state := { state with issuing := unit, issueNext := 0 })
    (sourceType := sourceType)
    (role := Step.roleOf ctx.program { element := reached, scope, incoming := some flow })
    (request := { element := reached, scope, incoming := some flow }) (by simp)
  have keeps := Laws.State.beginOccurrence_keeps { state with issuing := unit, issueNext := 0 }
    { element := reached, scope, incoming := some flow }
    (Step.roleOf ctx.program { element := reached, scope, incoming := some flow }) sourceType
  simp only [made] at fresh keeps
  obtain ⟨isGateway, inScope, onFlow, _⟩ := fresh
  obtain ⟨scopes, variables, time⟩ := keeps
  rw [Laws.Step.dispatch_gateway (isGateway ▸ element), Laws.Registry.hooks_arriveGateway] at dispatched
  obtain ⟨taken, evaluated, signalled, takes⟩ := Laws.Flow.arriveGateway_exclusive kind dispatched
  rw [inScope, Laws.Hooks.evalContext_eq, Laws.State.visible_congr (s := state) scopes variables,
    time] at takes
  exact ⟨next, sourceType, begun, occurrence, taken, evaluated, arrived, made, isGateway, inScope, onFlow, signalled,
    takes⟩

/-! ## The phases `Step` runs itself -/

/-- A start's fresh instance, with its root's Event Sub-Process starts queued for arming (`Laws.Step.step_keeps`'s
`initial`). -/
theorem initial_wellFormed (program : Program) (instanceId : String) (variables : List (String × Value))
    (businessKey : Option String) :
    Laws.State.WellFormed program ((State.initial instanceId variables businessKey).signal (.armScope State.root)) :=
  queue_wellFormed (Laws.State.initial_wellFormed instanceId variables businessKey)
    (Laws.State.initial_rootIssued instanceId variables businessKey)

/-- A draft's activations are read by no clause. -/
theorem draftActivated_wellFormed {state : State} (formed : Laws.State.WellFormed program state)
    (activated : List OccurrenceKey) :
    Laws.State.WellFormed program { state with draft := { state.draft with activated } } :=
  formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply Laws.State.instanceOf_congr <;> rfl, recorded := id, items := .refl _,
      tokens := .refl _, signals := .refl _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl,
      issueNext := rfl } rfl formed.startedOnce
    (formed.busy.frame rfl (Laws.State.busyScopes_congr rfl rfl rfl rfl rfl)) (formed.reach.kept rfl rfl rfl rfl rfl rfl)

/-- Recording an activation (`Step.recordActivation`) changes only the draft's activations. -/
theorem recordActivation_wellFormed {state : State} (formed : Laws.State.WellFormed program state) (occurrence : Occurrence) :
    Laws.State.WellFormed program (Step.recordActivation state occurrence) := by
  rw [Laws.Step.recordActivation_eq]
  exact draftActivated_wellFormed formed _

/-- The phases a micro-step's body runs keep `Laws.State.WellFormed` (`Laws.Step.BodyPhases`), from what `Laws.State`
shows each state operation keeps. -/
theorem bodyPhases : Laws.Step.BodyPhases Laws.State.WellFormed :=
  have mem : ∀ {state : State} {scope : ScopeOccurrenceId}, Laws.Step.ScopeStands state scope →
      scope ∈ Laws.State.scopeIds state := fun ⟨entry, inside, named⟩ => List.mem_map.mpr ⟨entry, inside, named⟩
  { clock := fun _ _ atMs formed => Laws.State.clock_wellFormed formed atMs
    dequeue := fun _ _ _ formed fewer => Laws.State.dequeue_wellFormed formed fewer.sublist
    unqueue := fun _ _ unit _ formed => Laws.State.unqueue_wellFormed formed unit
    untoken := fun _ _ unit _ formed => Laws.State.untoken_wellFormed formed unit
    queueWrite := fun _ _ scope writes rule formed => queueWrite_wellFormed formed scope writes rule
    queueRemove := fun _ _ scope names formed => queueRemove_wellFormed formed scope names
    queueRelease := fun _ _ occurrence formed => queueRelease_wellFormed formed occurrence
    takeHeld := fun _ _ id formed => Laws.State.takeHeld_wellFormed formed id
    recordActivation := fun _ _ occurrence formed => recordActivation_wellFormed formed occurrence
    ownsListed := fun _ _ _ formed listed => Laws.State.ownedBy_nil formed.owners listed
    armIssued := fun _ _ host element scope formed queued => formed.queue.arm host element scope queued
    armScopeIssued := fun _ _ scope formed queued => formed.queue.armScope scope queued
    armGatewayIssued := fun _ _ occurrence gateway scope formed => formed.queue.armGateway occurrence gateway scope
    endRecorded := fun _ _ status failure formed queued => formed.queue.ends status failure queued
    admittedSignal := fun _ _ _ _ formed found => Laws.State.admitted_signal formed found
    admittedToken := fun _ _ _ _ formed taken => by
      obtain ⟨_, found, rfl⟩ := taken.found
      exact Laws.State.admitted_token formed found
    completeQueued := fun _ _ _ _ _ _ formed completed => Laws.State.complete_unnamed formed completed
    resumable := fun _ _ _ _ _ _ _ _ formed found => Laws.State.resumable_signal formed found
    raisable := fun _ _ _ _ _ formed found => Laws.State.raisable_signal formed found
    housed := fun _ _ _ formed member => Laws.State.housed_wellFormed formed member
    issued := fun _ _ _ formed member => formed.issued.occurrences _ member
    keyed := fun _ _ formed => formed.distinct.items
    bodied := fun _ _ occurrence formed member => (formed.bodyRoles occurrence member).1
    newest := fun _ s request role sourceType formed => by
      rw [(Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType).started]; simp
    unrun := fun _ s request role sourceType formed stands admitted run member same => by
      have begins := Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
      rw [begins.slots] at member
      have below := (formed.settled.bodies run member).1
      rw [same] at below
      rcases begins.source with ⟨reserved, facts⟩ | ⟨_, rekeyed⟩ | fresh
      · exact (admitted.2.1 reserved.id (by simp [Laws.State.names, facts.named])).2.2.2
          (.inr (.inl ⟨run, member, same.trans facts.id⟩))
      · exact rekeyed.fresh formed.issuer (mem stands) below
      · exact fresh.fresh formed.issuer (mem stands) below
    unowned := fun _ _ request role sourceType formed stands admitted =>
      Laws.State.begin_unowned formed request role sourceType (mem stands) admitted.2.1
    parkedBegun := fun _ _ waiting _ formed parked => (formed.settled.parked waiting parked).2.1 _
    endInstance := fun _ le _ _ _ formed recorded => by
      rw [Laws.Step.endInstance_eq]
      exact Laws.State.endInstance_wellFormed formed recorded
    begin := fun _ _ request role sourceType formed stands admitted roled bodied assigned _ =>
      ⟨Laws.State.begin_wellFormed formed request role sourceType (mem stands) admitted.2.1 (fun e => .inl (roled e)) bodied (assigned ▸ Laws.Step.roleOf_notJob) admitted.2.2.2,
        Laws.State.begin_entry formed request role sourceType (mem stands) admitted.1 admitted.2.1
          admitted.2.2.1⟩
    reserve := fun _ _ element scope formed stands _ _ => Laws.State.reserve_wellFormed formed element scope (mem stands)
    cancel := fun _ le _ id formed _ => Laws.State.cancel_wellFormed formed id
    issuer := fun _ _ formed => formed.issuer }

/-- The phases `Step` runs itself keep `Laws.State.WellFormed` (`Laws.Step.Phases`): the body's (`bodyPhases`),
journalling the draft, moving the batches under the unit key, emptying the reach reports, then ordering the journal. -/
theorem phases : Laws.Step.Phases Laws.State.WellFormed :=
  { bodyPhases with
    journal := fun _ _ _ _ formed fresh started _ => Laws.State.journal_wellFormed formed fresh started
    queueBatch := fun _ _ unit grouped _ apart journalled formed =>
      Laws.State.queueBatch_wellFormed formed unit grouped journalled apart.apart
    enterUnit := fun _ _ _ formed unrun _ between => Laws.State.enterUnit_wellFormed formed unrun between.untabled
    leaveUnit := fun _ _ formed ran seed => Laws.State.leaveUnit_wellFormed formed ran seed
    unreport := fun _ _ formed => Laws.State.reports_wellFormed formed []
    runOrder := fun _ _ _ _ formed counted batches keys _ made => Laws.Step.orderJournal_wellFormed formed counted batches keys made }

/-- The completion pipeline's own phases keep `Laws.State.WellFormed` (`Laws.Step.PipelinePhases`). -/
theorem pipelinePhases : Laws.Step.PipelinePhases Laws.State.WellFormed where
  startReserved _ _ _ sourceType formed member unnamed :=
    Laws.State.startReserved_closeOwnItems_wellFormed formed sourceType member unnamed
  removeOccurrence _ _ _ _ formed member free :=
    ⟨(Laws.State.removeOccurrence_wellFormed formed member free).1,
      List.mem_map.mp (Laws.State.removeOccurrence_wellFormed formed member free).2⟩
  recordEnd _ _ key terminal formed := Laws.State.recordEnd_wellFormed formed key terminal

/-! ## The feature records of `WellFormed`

The operations record each feature states for its lemmas, filled here from `Laws.State`, and the frame facts the
registered hooks' contract reads beside them. -/

/-- Work's operations record (`Laws.Work.WorkOps`) of `WellFormed`. -/
theorem workOps : Laws.Work.WorkOps program (Laws.State.WellFormed program) where
  write _ scope writes rule formed := queueWrite_wellFormed formed scope writes rule
  complete _ _ leave writes rule formed member unstarted _ := waited_wellFormed formed member unstarted leave writes rule
  completeOwner _ _ _ leave writes rule formed member owned link _ :=
    complete_wellFormed formed owned (owner_begun formed member owned link) leave writes rule
  raise _ _ _ code message patch formed member effect found :=
    effectRaise_wellFormed formed member effect (.error code message) (Laws.State.isCancel_error _ _) patch found
  cancel _ formed := queue_wellFormed formed (by simp [Queueable])
  rekindEffect _ id detail formed only := Laws.State.rekindItem_wellFormed formed id (.effect detail)
    (fun item member same waits => by rcases only item member same with work | work <;> simp [waits.1, waits.2] at work)
    fun item member same =>
      have sited := Laws.State.effect_sited detail ((formed.sited item member).1.work (only item member same))
      ⟨sited.1, fun _ found => by rw [sited.2] at found; cases found⟩
  rekindIncident _ id detail formed only := Laws.State.rekindItem_wellFormed formed id (.incident detail)
    (fun item member same waits => by rcases only item member same with work | work <;> simp [waits.1, waits.2] at work)
    fun item member same =>
      have sited := Laws.State.incident_sited detail ((formed.sited item member).1.work (only item member same))
      ⟨sited.1, fun _ found => by rw [sited.2] at found; cases found⟩
  workKind _ item formed member waits := by
    cases start : (program.element? item.element).bind (·.start?) with
    | none => rfl
    | some _ =>
      obtain ⟨_, _, _, ⟨effect, incident⟩⟩ := formed.typed item member (by rw [start]; rfl)
      rw [effect, incident] at waits
      simp at waits
  activity element _ _ typed := by
    cases known : program.element? element with
    | none => rfl
    | some found =>
      rw [known] at typed
      cases found with
      | activity header payload => exact Laws.IL.start?_activity header payload
      | scope header payload => exact Laws.IL.start?_scope header payload
      | event header payload => exact Laws.IL.start?_event header payload
      | gateway header payload => exact Laws.IL.start?_gateway header payload
      | start header payload => simp [Laws.IL.activity?_start] at typed
  distinct _ formed item member other inside same :=
    formed.distinct.items.eq_of_id (member) (inside) same
  queued state signal := by rw [Laws.State.signal_eq]
  kept _ _ := ⟨by rw [Laws.State.signal_eq], by rw [Laws.State.signal_eq]⟩
  completeBegun _ _ leave writes rule formed member begun _ := complete_wellFormed formed member begun leave writes rule
  housed _ _ formed member := housed_of formed member
  hold _ _ formed member := hold_wellFormed formed member
  enter _ element locals occurrence formed member begun _ :=
    ⟨Laws.State.enterScope_wellFormed formed element (formed.owned.occurrenceScopes occurrence member) locals
      fun _ named => ⟨occurrence, member, Option.some.inj named, begun, rfl⟩, by rw [Laws.State.enterScope_eq],
      fun root inside called => by
        rw [Laws.State.enterScope_eq] at inside
        rcases Laws.State.mem_scopeList_insert_cases inside with old | rfl
        · exact old
        · cases called⟩
  openUserTask _ detail _ formed member begun unstarted role activity :=
    have sited := Laws.State.userTask_sited detail activity
    ⟨Laws.State.openItem_wellFormed formed _ member begun unstarted role sited.1 sited.2,
      by rw [Laws.State.openItem_eq, Laws.State.putItem_eq]⟩
  openMessage _ detail _ formed member begun unstarted role activity :=
    have sited := Laws.State.message_sited detail (.inl activity)
    ⟨Laws.State.openItem_wellFormed formed _ member begun unstarted role sited.1 sited.2,
      by rw [Laws.State.openItem_eq, Laws.State.putItem_eq]⟩
  openEffect _ detail _ formed member begun unstarted role activity :=
    have sited := Laws.State.effect_sited detail (.inl activity)
    ⟨Laws.State.openItem_wellFormed formed _ member begun unstarted role sited.1 sited.2,
      by rw [Laws.State.openItem_eq, Laws.State.putItem_eq]⟩
  arm _ _ element formed member begun _ := queueArm_wellFormed formed member begun element
  enterCalled _ _ variables definition businessKey formed member begun _ _ _ := by
    refine ⟨Laws.State.enterCalled_wellFormed formed program member begun variables definition businessKey, ?_, ?_⟩ <;>
      rw [Laws.State.enterCalled_eq _ _ _ _ _]
    exact ⟨_, Laws.State.mem_scopeList_insert_self, rfl⟩
  armScope _ _ formed stands := armScope_wellFormed formed stands
  begin _ _ _ formed stands _ := by
    obtain ⟨entry, inside, named⟩ := stands
    exact bareBegin_wellFormed formed (by simp [Laws.State.names]) (List.mem_map.mpr ⟨entry, inside, named⟩) .flow

/-- Flow's operations record (`Laws.Flow.FlowOps`) of `WellFormed`. -/
theorem flowOps : Laws.Flow.FlowOps program (Laws.State.WellFormed program) where
  emit _ _ flows formed stands _ := by
    obtain ⟨entry, inside, named⟩ := stands
    exact Laws.State.emit_wellFormed formed flows (List.mem_map.mpr ⟨entry, inside, named⟩)
  complete _ _ leave writes rule formed member begun _ := complete_wellFormed formed member begun leave writes rule
  openBefore _ element _ incoming dueMs formed stands _ anchorable ends := by
    obtain ⟨entry, inside, named⟩ := stands
    exact Laws.State.openSubscription_wellFormed formed _ element (List.mem_map.mpr ⟨entry, inside, named⟩)
      (site := .job) (fun _ none => by simp at none) (Laws.State.job_awaits _)
      (Laws.State.job_sited _ anchorable (fun _ same => by cases same; exact ends) fun same => by cases same)
      (fun _ _ => Laws.State.role_job) fun _ => anchorable.unstarted
  openAfter _ element _ _ dueMs formed stands _ anchorable := by
    obtain ⟨entry, inside, named⟩ := stands
    exact Laws.State.openSubscription_wellFormed formed _ element (List.mem_map.mpr ⟨entry, inside, named⟩)
      (site := .job) (fun _ none => by simp at none) (Laws.State.job_awaits _)
      (Laws.State.job_sited _ anchorable (fun _ same => by cases same) fun same => by cases same)
      (fun _ _ => Laws.State.role_job) fun _ => anchorable.unstarted
  openFinish _ element _ dueMs formed stands _ anchorable outflowless := by
    obtain ⟨entry, inside, named⟩ := stands
    exact Laws.State.openSubscription_wellFormed formed _ element (List.mem_map.mpr ⟨entry, inside, named⟩)
      (site := .job) (fun _ none => by simp at none) (Laws.State.job_awaits _)
      (Laws.State.job_sited _ anchorable (fun _ same => by cases same) fun _ => outflowless)
      (fun _ _ => Laws.State.role_job) fun _ => anchorable.unstarted

/-- Flow's join operations record (`Laws.Flow.JoinOps`) of `WellFormed`, what a join completes having settled. -/
theorem joinOps : Laws.Flow.JoinOps program (Laws.State.WellFormed program) Laws.State.Settled where
  park state waiting formed waits target := by
    obtain ⟨occurrence, member, named, begun⟩ := waits
    rw [Laws.State.park_eq]
    refine Laws.State.slots_wellFormed formed ⟨fun found inside => ?_, formed.settled.bodies, formed.settled.resumed,
      formed.settled.queued, formed.settled.placed, formed.settled.coherent, formed.settled.runsPlaced,
      formed.settled.grouped, formed.settled.raised⟩ (by have b := Laws.State.park_busy formed.busy waiting; rw [Laws.State.park_eq] at b; exact b)
      (by have r := Laws.State.park_reach formed.reach waiting; rw [Laws.State.park_eq] at r; exact r)
      formed.holders formed.retainedIn formed.resumes formed.triggers (fun found inside => ?_) (formed.parkedTargets.insert target) ?_ (by have i := Laws.State.park_indexed formed.parkedIndexed waiting; rw [Laws.State.park_eq] at i; exact i)
      (by exact formed.covered.slots.same rfl rfl rfl)
    · rcases Laws.State.mem_parkedList_insert.mp inside with rfl | ⟨old, _⟩
      · rw [← named]
        exact Laws.State.begun_settled formed member begun.1
      · exact formed.settled.parked found old
    · rcases Laws.State.mem_parkedList_insert.mp inside with rfl | ⟨old, _⟩
      · show waiting.occurrence.scope ∈ _
        rw [← begun.2.1]
        exact formed.owned.occurrenceScopes occurrence member
      · exact formed.owned.parkedScopes found old
    · -- the arrival parked is the arriving occurrence's own, on the flow it arrived by
      intro found inside record present same
      rcases Laws.State.mem_parkedList_insert.mp inside with rfl | ⟨old, _⟩
      · rw [Laws.State.nodup_map_eq formed.distinct.occurrences present member (same.trans named.symm)]
        exact begun.2.2
      · exact formed.parkedArrived found old record present same
  unpark state consumed formed := by
    have b := Laws.State.unpark_busy formed.busy consumed
    have r := Laws.State.unpark_reach formed.reach consumed
    rw [Laws.State.unpark_eq] at b r ⊢
    have sub := @Laws.State.mem_parkedList_unconsumed state.slots.parkedMap consumed
    exact Laws.State.slots_wellFormed formed ⟨fun found inside => formed.settled.parked found (sub inside),
      formed.settled.bodies, formed.settled.resumed, formed.settled.queued, formed.settled.placed, formed.settled.coherent,
      formed.settled.runsPlaced, formed.settled.grouped, formed.settled.raised⟩ b r formed.holders formed.retainedIn formed.resumes formed.triggers
      (fun found inside => formed.owned.parkedScopes found (sub inside)) (formed.parkedTargets.sub fun _ inside => sub inside)
      (formed.parkedArrived.sub (fun _ inside => sub inside) fun _ member => member)
      (by have i := Laws.State.unpark_indexed formed.parkedIndexed consumed; rw [Laws.State.unpark_eq] at i; exact i)
      (by exact formed.covered.slots.same rfl rfl rfl)
  parked _ waiting formed member := formed.settled.parked waiting member
  begun _ _ formed member begun := Laws.State.begun_settled formed member begun
  reparked _ _ _ settled := by rw [Laws.State.park_eq]; exact settled
  unparked _ _ _ settled := by rw [Laws.State.unpark_eq]; exact settled
  keyed _ occurrence formed member := formed.owned.occurrenceKeys occurrence member
  elementKeyed _ occurrence formed member := formed.owned.occurrenceElements occurrence member
  complete _ _ leave writes rule formed settled _ := settled_wellFormed formed settled leave writes rule
  completed _ _ _ _ _ _ settled := settled.signal fun _ same => by simp at same
  armGateway state occurrence _ _ formed member begun _ :=
    have ⟨entry, inside, named⟩ := List.mem_map.mp (formed.owned.occurrenceScopes occurrence member)
    queue_wellFormed formed ⟨formed.issued.occurrences occurrence member, named ▸ formed.issued.scopes entry inside,
      fun found present same => by
        rw [Laws.State.nodup_map_eq formed.distinct.occurrences present member same]
        exact ⟨begun, rfl⟩⟩

/-- Entering a scope occurrence below a begun occurrence of a well-formed state, which owns it, keeps `WellFormed` and
what is settled, whatever element it enters. -/
theorem enterBody_wellFormed {state : State} {occurrence : Occurrence} (formed : Laws.State.WellFormed program state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true) (element : ElementId)
    (locals : List (String × Value)) :
    Laws.State.WellFormed program (state.enterScope element occurrence.scope locals (some occurrence.id)).1 ∧
      ∀ id, Laws.State.Settled state id →
        Laws.State.Settled (state.enterScope element occurrence.scope locals (some occurrence.id)).1 id :=
  ⟨Laws.State.enterScope_wellFormed formed element (formed.owned.occurrenceScopes occurrence member) locals
    fun _ same => ⟨occurrence, member, Option.some.inj same, begun, rfl⟩, fun _ settled => settled.enter formed.historic formed.issuer _ (formed.owned.occurrenceScopes occurrence member) _ _⟩

/-- A held body's scope occurrence stands below its occurrence's, which owns it, in a well-formed state. -/
private theorem bodyLinked {state : State} (formed : Laws.State.WellFormed program state) {run : MultiInstanceRun}
    (member : run ∈ state.slots.multiInstances) :
    ∃ entry ∈ state.scopes, entry.id = run.scope ∧ entry.parent = some run.occurrence.scope ∧
      entry.occurrence = some run.occurrence := by
  rw [Laws.State.multiInstances_eq, Laws.State.mem_multiInstanceList] at member
  obtain ⟨standing, parent⟩ := formed.covered.bodies run.occurrence run.toRecord member
  rw [Laws.State.record_scope] at standing parent
  obtain ⟨entry, inside, named⟩ := List.mem_map.mp standing
  exact ⟨entry, inside, named, parent entry inside named⟩

/-- Setting the slot record of a body whose scope occurrence stands below its occurrence's, which owns it, keeps what
`RenameCovered` asks of the slots. -/
private theorem setRun_slots {state : State} (formed : Laws.State.WellFormed program state) {next : MultiInstanceRun}
    (parented : ∃ entry ∈ state.scopes, entry.id = next.scope ∧ entry.parent = some next.occurrence.scope ∧
      entry.occurrence = some next.occurrence) :
    Laws.State.SlotsCovered state { state.slots with
      multiInstanceMap := (Feature.MultiInstance.setRun state next).slots.multiInstanceMap
      touchedBodies := (Feature.MultiInstance.setRun state next).slots.touchedBodies } := by
  obtain ⟨entry, inside, named, parent⟩ := parented
  rw [Laws.MultiInstance.setRun_runs, Laws.MultiInstance.setRun_marks]
  exact formed.covered.slots.record (by rw [Laws.State.record_scope]; exact List.mem_map.mpr ⟨entry, inside, named⟩)
    fun other member same => by
      rw [Laws.State.record_scope] at same
      rw [Laws.State.scope_unique formed.distinct member inside (same.trans named.symm)]
      exact parent

/-- The Multi-Instance operations record (`Laws.MultiInstance.MultiInstanceOps`) of `WellFormed`. -/
theorem multiInstanceOps : Laws.MultiInstance.MultiInstanceOps program (Laws.State.WellFormed program)
    Laws.State.Settled where
  bodies _ run formed member := formed.settled.bodies run member
  placed _ run formed member := formed.settled.placed run member
  coherent _ run formed member := formed.settled.coherent run member
  complete _ _ leave writes rule formed settled _ := settled_wellFormed formed settled leave writes rule
  begun _ _ formed member begun := Laws.State.begun_settled formed member begun
  housed _ occurrence formed member := formed.owned.occurrenceScopes occurrence member
  keys _ occurrence formed member := formed.owned.occurrenceKeys occurrence member
  linked _ _ formed member := bodyLinked formed member
  issued _ formed := formed.issued.scopes
  keyed _ formed := formed.distinct.scopesKeyed
  contexts _ formed run member context inside := ((formed.settled.runsPlaced run member).2 context inside).1
  hold _ _ formed member := hold_wellFormed formed member
  enter _ element parent locals owner formed stands owned _ :=
    ⟨Laws.State.enterScope_wellFormed formed element stands locals owned,
      fun _ settled => settled.enter formed.historic formed.issuer element stands locals owner, Laws.State.enterScope_fresh formed.historic formed.issuer element stands
        locals owner⟩
  arm _ _ element formed member begun _ :=
    ⟨queueArm_wellFormed formed member begun element, fun _ settled => settled.signal fun _ same => by simp at same⟩
  begin _ _ formed bare stands continued _ := ⟨bareBegin_wellFormed formed bare stands (by
      obtain ⟨_, same, body⟩ := continued
      rw [same]; exact .multiInstance body.1), fun _ settled => settled.begin bare⟩
  defer _ _ formed bare _ := ⟨Laws.State.deferBegins_wellFormed formed
      (fun request member => ⟨(bare request member).1, (bare request member).2.1⟩) fun request member => by
        obtain ⟨_, same, body⟩ := (bare request member).2.2
        rw [same]; exact .multiInstance body.1,
    fun _ settled => settled.defer fun request member => (bare request member).1⟩
  record le state run index scope output results formed member slot stands _ := by
    obtain ⟨below, parentOf⟩ := formed.settled.placed run member _ (List.mem_of_getElem? slot)
    obtain ⟨entry, inside, named⟩ := List.mem_map.mp stands
    subst named
    obtain ⟨left, standing, frame⟩ := Laws.State.leaveChild_wellFormed formed inside (parentOf entry inside rfl)
    have body : Laws.State.Settled (state.leaveScope le entry.id) run.occurrence :=
      (formed.settled.bodies run member).transport frame.occurrenceGrows
        (fun _ present _ => .inl (frame.occurrencesSublist.subset present))
        (fun _ queued => queued.shrink (fun _ member => frame.signals ▸ member) (fun _ member => frame.tokensSublist.subset member))
    have view : (Laws.MultiInstance.recorded run index output results).instances =
        run.instances.set index (.completed output) :=
      (Laws.MultiInstance.recorded_instances run index output results).trans (Laws.State.fill_instances_of slot output)
    have placed : Laws.State.Placed (state.leaveScope le entry.id) (Laws.MultiInstance.recorded run index output results) :=
      fun inner active => (formed.settled.placed run member).transport (Laws.State.leaveScope_grows formed.distinct.scopesKeyed entry.id)
        (fun _ present => .inl (frame.scopesSubset present)) inner
        ((List.mem_or_eq_of_mem_set (view ▸ active)).resolve_right (by simp))
    have coherent := formed.settled.coherent run member
    have filled := Laws.State.fill_coherent coherent (by rw [← coherent.getElem?]; exact slot) output
    have kept := Proofs.MultiInstance.settled_setRun (next := Laws.MultiInstance.recorded run index output results)
      left.settled body placed (Laws.MultiInstance.coherent_recorded filled results)
    have parented : ∃ body ∈ (state.leaveScope le entry.id).scopes,
        body.id = (Laws.MultiInstance.recorded run index output results).scope ∧
        body.parent = some (Laws.MultiInstance.recorded run index output results).occurrence.scope ∧
          body.occurrence = some (Laws.MultiInstance.recorded run index output results).occurrence := by
      obtain ⟨old, oldIn, oldNamed, oldParent⟩ := bodyLinked formed member
      obtain ⟨body, bodyIn, bodyNamed⟩ := List.mem_map.mp standing
      refine ⟨body, bodyIn, bodyNamed, ?_⟩
      rw [Laws.State.scope_unique formed.distinct (frame.scopesSubset bodyIn) oldIn (bodyNamed.trans oldNamed.symm)]
      exact oldParent
    have slots := setRun_slots left parented
    rw [Laws.MultiInstance.leftWith, Laws.MultiInstance.setRun_eq] at *
    exact ⟨Laws.State.slots_wellFormed left kept (left.busy.kept rfl rfl rfl rfl rfl
      (by simp only [Laws.State.keptAlive_eq])) (left.reach.kept rfl rfl rfl rfl rfl rfl) left.holders left.retainedIn left.resumes left.triggers
      left.owned.parkedScopes left.parkedTargets left.parkedArrived left.parkedIndexed slots, body, standing, placed⟩
  runs state _ next _ formed settledNext placedNext coherentNext _ _ _ parented := by
    have kept := Proofs.MultiInstance.settled_setRun formed.settled settledNext placedNext coherentNext
    have slots := setRun_slots formed parented
    rw [Laws.MultiInstance.setRun_eq] at *
    exact ⟨Laws.State.slots_wellFormed formed kept (formed.busy.kept rfl rfl rfl rfl rfl
      (by simp only [Laws.State.keptAlive_eq])) (formed.reach.kept rfl rfl rfl rfl rfl rfl) formed.holders formed.retainedIn formed.resumes
      formed.triggers formed.owned.parkedScopes formed.parkedTargets formed.parkedArrived formed.parkedIndexed slots, fun _ settled => settled⟩
  write _ scope writes rule formed :=
    ⟨queueWrite_wellFormed formed scope writes rule, fun _ settled => settled.signal fun _ same => by simp at same⟩

/-- Starts' operations record (`Laws.Starts.StartsOps`) of `WellFormed`. -/
theorem startsOps : Laws.Starts.StartsOps (Laws.State.WellFormed program) where
  clock _ atMs formed := Laws.State.clock_wellFormed formed atMs
  complete _ _ leave writes rule formed member begun _ := complete_wellFormed formed member begun leave writes rule

/-- Scopes' operations record (`Laws.Scopes.ScopesOps`) of `WellFormed`. -/
theorem scopesOps : Laws.Scopes.ScopesOps program (Laws.State.WellFormed program) where
  hold _ _ formed member := hold_wellFormed formed member
  owner _ _ _ formed member owned link := owner_begun formed member owned link
  complete _ _ leave writes rule formed member begun _ := complete_wellFormed formed member begun leave writes rule
  disarm _ host formed := Laws.State.disarm_wellFormed formed host
  clear le _ _ _ formed member begun ready := Laws.State.clearInside_inner formed member begun ready
  enter _ element locals _ _ formed member begun _ claimable :=
    Laws.State.enterScope_inner formed element locals member begun claimable
  arm _ _ element formed member begun _ := queueArm_wellFormed formed member begun element
  armScope _ _ formed stands := armScope_wellFormed formed (List.mem_map.mp stands)
  begin _ request formed stands inner flow _ nodup admitted _ :=
    Laws.State.signal_named_wellFormed formed stands nodup admitted (by simp [Laws.State.InnerPlaced, inner])
      ⟨by rw [flow]; exact .flow, fun _ => by rw [flow]; exact .flow⟩
      (Laws.State.signal_queueSound formed (fun _ _ _ same => by simp at same) (fun _ same => by simp at same)
        (fun _ _ _ same => by simp at same) (fun _ _ same => by simp at same) (fun _ _ _ _ same => by simp at same)
        (fun _ _ _ _ _ same => by simp at same) (fun _ _ same => by simp at same))
      (fun _ _ _ _ same => by simp at same) (fun _ _ _ _ _ same => by simp at same) fun _ _ same => by simp at same
  armed _ _ _ _ _ _ ready := ⟨by rw [Laws.State.signal_eq], Laws.State.Claimable.signal ready
    (fun _ same => by simp at same) (fun _ _ _ _ same => by simp at same) (fun _ _ _ _ _ _ same => by simp at same)
    fun _ _ same => by simp at same⟩
  scopeArmed _ _ _ _ ready := ⟨by rw [Laws.State.signal_eq], Laws.State.Claimable.signal ready
    (fun _ same => by simp at same) (fun _ _ _ _ same => by simp at same) (fun _ _ _ _ _ _ same => by simp at same)
    fun _ _ same => by simp at same⟩
  signalScopes _ _ := by rw [Laws.State.signal_eq]

/-- An occurrence a throw began is numbered under its element's own counter. -/
theorem begunFrom_role {inv : State → Prop} {state : State} {occurrence : Occurrence}
    (begun : Laws.State.BegunFrom inv state occurrence) : occurrence.role = .element :=
  let ⟨_, _, _, ⟨_, _, throws, _⟩⟩ := begun; throws.role

/-- A caught Cancel's compensation takes a counted trigger: the thrower of the Cancel raise it was taken off, which
`WellFormed` keeps counted while the raise is queued and its scope occurrence stands (`Laws.State.CancelCounted`). -/
theorem rollsBack_counted {state : State} {trigger : OccurrenceName} (formed : Laws.State.WellFormed program state)
    (rolls : Laws.State.RollsBack (Laws.State.WellFormed program) trigger state) :
    Laws.State.Counted state (Laws.State.triggerKey trigger) := by
  obtain ⟨base, raised, origin, rest⟩ := rolls
  obtain ⟨searched, popped, standsBase, rest⟩ := rest
  obtain ⟨cancel, steady, placed, named⟩ := rest
  obtain ⟨queue, unit, queued, rest⟩ := popped
  obtain ⟨found, rfl⟩ := rest
  have counted := (queued.queue.cancels raised origin (Laws.State.mem_allSignals_of found) cancel).2 standsBase
  have atBase : Laws.State.Counted { queue with queuedSignals := queue.queuedSignals.erase unit }
      (Laws.State.throwerKey queue origin) := Laws.State.Counted.congr (before := queue) rfl (.refl _) counted
  have atSearched : Laws.State.Counted searched (Laws.State.triggerKey trigger) := by
    rw [named]
    unfold Laws.State.triggerKey
    rw [steady.instances origin.scope]
    have same : Laws.State.throwerKey { queue with queuedSignals := queue.queuedSignals.erase unit } origin =
        Laws.State.throwerKey queue origin := by
      have kept := Laws.State.instanceOf_congr (s := queue)
        (t := { queue with queuedSignals := queue.queuedSignals.erase unit }) rfl rfl origin.scope
      unfold Laws.State.throwerKey; rw [kept]
    rw [← same] at atBase
    exact atBase.congr steady.activations steady.table
  rcases placed with rfl | ⟨host, rfl⟩
  · exact atSearched
  · exact atSearched.congr (by rw [Laws.State.disarm_def]) (.of_eq (by rw [Laws.State.disarm_def]))

/-- Propagation's operations record (`Laws.Propagation.PropagationOps`) of `WellFormed`. -/
theorem propagationOps : Laws.Propagation.PropagationOps program (Laws.State.WellFormed program) where
  complete _ _ leave writes rule formed member begun _ := complete_wellFormed formed member begun leave writes rule
  raise _ event _ formed member begun raises := raiseFrom_wellFormed formed member begun event (fun _ same => by cases same) []
    fun _ => let ⟨_, begunFrom, _⟩ := raises; begunFrom_role begunFrom
  fire _ _ _ formed := queue_wellFormed formed trivial
  batchIntents _ _ formed := formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply Laws.State.instanceOf_congr <;> rfl, recorded := id, items := .refl _,
      tokens := .refl _, signals := .refl _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl } rfl formed.startedOnce
      (formed.busy.frame rfl (Laws.State.busyScopes_congr rfl rfl rfl rfl rfl)) (formed.reach.kept rfl rfl rfl rfl rfl rfl)
  compensate _ _ _ _ _ _ formed member begun begunFrom _ named := queue_wellFormed formed ⟨fun _ same => by
    cases same
    refine ⟨fun _ _ same => by cases same; exact begun_settled formed member begun, fun _ same => by simp at same,
      fun waiting held => ?_⟩
    simp only [Option.bind_some, Laws.State.suspended?_complete, Option.some.injEq] at held
    subst held
    exact (formed.issued.occurrences _ member).scope, by
      subst named
      exact ⟨thrower_counted formed member (begunFrom_role begunFrom), fun _ none => by cases none⟩⟩
  terminate le _ _ formed member begun :=
    have cleared := Laws.State.clearInside_inner formed member begun (inner := none) (by simp)
    ⟨cleared.1, cleared.2.1⟩
  openEffect _ detail _ formed member begun unstarted role event :=
    have sited := Laws.State.effect_sited detail (.inr event)
    Laws.State.openItem_wellFormed formed (.effect detail) member begun unstarted role sited.1 sited.2
  signalOccurrences _ _ := by rw [Laws.State.signal_eq]
  signalFrame _ _ := by rw [Laws.State.signal_eq]; exact ⟨rfl, rfl⟩
  begin _ _ _ formed stands _ := by
    obtain ⟨entry, inside, named⟩ := stands
    exact bareBegin_wellFormed formed (by simp [Laws.State.names]) (List.mem_map.mpr ⟨entry, inside, named⟩) .flow
  cancel _ _ formed := queue_wellFormed formed trivial
  withdrawHeld _ scope formed := Laws.State.withdrawHeld_wellFormed formed scope
  occur _ _ _ _ _ _ formed _ _ := queue_wellFormed formed trivial
  write _ _ _ _ formed := queue_wellFormed formed trivial
  failCompensation _ _ _ _ _ formed := queue_wellFormed formed trivial
  fail _ _ formed := queue_wellFormed formed (by simp [Queueable])
  disarm _ host formed := ⟨Laws.State.disarm_wellFormed formed host, by rw [Laws.State.disarm_def]⟩
  rollBack le state scope _ _ _ parent _ formed stands host _ rolls _ _ := queue_wellFormed
    (Laws.State.clearAll_wellFormed formed (List.mem_map.mpr stands)) ⟨fun _ same => by
      cases same
      refine ⟨fun _ _ wrong => (by cases wrong), fun _ wrong => (by cases wrong), fun waiting held => ?_⟩
      simp only [Option.bind_some, Laws.State.suspended?_occur, Option.some.injEq] at held
      subst held
      obtain ⟨entry, inside, link, -⟩ := host
      rw [Laws.State.ScopeOccurrence.parent_eq] at link
      obtain ⟨segment, segments⟩ := Laws.State.ScopeOccurrenceId.parent?_eq_some.mp link
      have child : Laws.State.ScopeIssued state (.ofSegments (segment :: parent.segments)) := by
        rw [← segments, Laws.State.ScopeOccurrenceId.ofSegments_eta]; exact formed.issued.scopes entry inside
      have up := child.parent
      rw [Laws.State.ScopeOccurrenceId.ofSegments_eta] at up
      exact (Laws.State.clearInside_grows formed.distinct.scopesKeyed scope []).issued up,
    have cleared := Laws.State.clearInside_cleared (le := le) formed (List.mem_map.mpr stands) []
    ⟨(rollsBack_counted formed rolls).congr cleared.activations (fun _ _ held => cleared.issued ▸ held), fun id left => by
      obtain ⟨entry, inside, -, rfl⟩ := host
      obtain ⟨owner, member, rfl, -⟩ := formed.owned.scopeOwners entry inside id left
      exact cleared.occurrenceGrows _ (formed.issued.occurrences owner member)⟩⟩

/-- A fired item's scope occurrence stands, and so does its host, if any, begun there. -/
theorem fired_hangs {state : State} (formed : Laws.State.WellFormed program state) {item : OpenItem}
    (member : item ∈ itemList state.openItems) : ∀ id, item.site.host? = some id → ∃ occurrence ∈ (state.closeItem item.id).occurrences,
      occurrence.id = id ∧ occurrence.begun = true ∧ occurrence.scope = item.scope := by
  rw [Laws.State.closeItem_eq]
  exact fun id hung => formed.owned.attachments item member id (by rwa [Laws.State.openItem_attachedTo_def])

/-- The subscription hooks' operations record (`Laws.Subscriptions.SubscriptionsOps`) of `WellFormed`. -/
theorem subscriptionsOps : Laws.Subscriptions.SubscriptionsOps program (Laws.State.WellFormed program) where
  fire _ _ _ formed := queue_wellFormed formed trivial
  rekindJob _ item detail formed member phased :=
    Laws.State.rekindItem_wellFormed formed item.id (.job detail) (fun _ _ _ _ => Laws.State.job_awaits detail)
      fun other inside same => by
        rw [formed.distinct.items.eq_of_id inside member same]
        obtain ⟨was, held, kept⟩ := phased
        obtain ⟨anchorable, before, finish⟩ := (formed.sited item member).1.job held
        refine ⟨Laws.State.job_sited detail anchorable (fun incoming phase => before incoming (kept.trans phase))
          (fun phase => finish (kept.trans phase)), fun job found => ?_⟩
        rw [Laws.State.job_view] at found
        cases found
        exact ⟨was, held, kept⟩
  rekindTimer _ item detail formed member kept :=
    Laws.State.rekindItem_wellFormed formed item.id (.timer detail) (fun _ _ _ _ => Laws.State.triggers_await.1 detail)
      fun other inside same => by
        rw [formed.distinct.items.eq_of_id inside member same]
        obtain ⟨was, held, recurrence⟩ := kept
        obtain ⟨reservable, repeating⟩ := (formed.sited item member).1.timer held
        have sited := Laws.State.timer_sited detail reservable fun recurs => repeating (recurrence ▸ recurs)
        exact ⟨sited.1, fun _ found => by rw [sited.2] at found; cases found⟩
  rekindConditional _ id detail formed :=
    Laws.State.rekindItem_wellFormed formed id (.conditional detail) (fun _ _ _ _ => Laws.State.triggers_await.2.2.2 detail)
      fun item _ _ =>
        have sited := Laws.State.conditional_sited (program := program) item.element detail
        ⟨sited.1, fun _ found => by rw [sited.2] at found; cases found⟩
  disarm _ host formed := Laws.State.disarm_wellFormed formed host
  openTimer _ detail _ formed member begun unstarted role reservable repeating :=
    have sited := Laws.State.timer_sited detail reservable repeating
    Laws.State.openItem_wellFormed formed _ member begun unstarted role sited.1 sited.2
  openMessage _ detail _ formed member begun unstarted role reservable :=
    have sited := Laws.State.message_sited detail (.inr reservable)
    Laws.State.openItem_wellFormed formed _ member begun unstarted role sited.1 sited.2
  openSignal _ detail _ formed member begun unstarted role reservable :=
    have sited := Laws.State.signal_sited detail reservable
    Laws.State.openItem_wellFormed formed _ member begun unstarted role sited.1 sited.2
  openConditional _ detail occurrence formed member begun unstarted role :=
    have sited := Laws.State.conditional_sited (program := program) occurrence.element detail
    Laws.State.openItem_wellFormed formed _ member begun unstarted role sited.1 sited.2
  subscribeTimer _ detail element _ _ formed role stands hangs reservable repeating _ := by
    obtain ⟨entry, inside, named⟩ := stands
    have sited := Laws.State.timer_sited detail reservable repeating
    exact Laws.State.openSubscription_wellFormed formed _ element (List.mem_map.mpr ⟨entry, inside, named⟩) hangs
      (Laws.State.triggers_await.1 detail) sited.1 (jobRole := fun _ found => by rw [sited.2] at found; cases found)
      (unstarted := fun job => absurd job (Laws.State.role_element_ne_job role))
  subscribeMessage _ detail element _ _ formed role stands hangs reservable _ := by
    obtain ⟨entry, inside, named⟩ := stands
    have sited := Laws.State.message_sited detail (.inr reservable)
    exact Laws.State.openSubscription_wellFormed formed _ element (List.mem_map.mpr ⟨entry, inside, named⟩) hangs
      (Laws.State.triggers_await.2.1 detail) sited.1 (jobRole := fun _ found => by rw [sited.2] at found; cases found)
      (unstarted := fun job => absurd job (Laws.State.role_element_ne_job role))
  subscribeSignal _ detail element _ _ formed role stands hangs reservable _ := by
    obtain ⟨entry, inside, named⟩ := stands
    have sited := Laws.State.signal_sited detail reservable
    exact Laws.State.openSubscription_wellFormed formed _ element (List.mem_map.mpr ⟨entry, inside, named⟩) hangs
      (Laws.State.triggers_await.2.2.1 detail) sited.1 (jobRole := fun _ found => by rw [sited.2] at found; cases found)
      (unstarted := fun job => absurd job (Laws.State.role_element_ne_job role))
  subscribeConditional _ detail element _ _ formed role stands hangs _ _ := by
    obtain ⟨entry, inside, named⟩ := stands
    have sited := Laws.State.conditional_sited (program := program) element detail
    exact Laws.State.openSubscription_wellFormed formed _ element (List.mem_map.mpr ⟨entry, inside, named⟩) hangs
      (Laws.State.triggers_await.2.2.2 detail) sited.1 (jobRole := fun _ found => by rw [sited.2] at found; cases found)
      (unstarted := fun job => absurd job (Laws.State.role_element_ne_job role))
  follow _ item next failed formed member role reservable repeatable := by
    have sited := Laws.State.timer_sited next reservable fun _ => repeatable
    have stands := formed.owned.itemScopes item member
    have opened := Laws.State.openSubscription_wellFormed formed (.timer next) item.element stands
      (site := item.site) (fun id hung => formed.owned.attachments item member id (by rwa [Laws.State.openItem_attachedTo_def]))
      (Laws.State.triggers_await.1 next) sited.1
      (jobRole := fun _ found => by rw [sited.2] at found; cases found)
      (unstarted := fun job => absurd job (Laws.State.role_element_ne_job role))
    have inside := Laws.State.openSubscription_mem formed member (.timer next) item.element stands item.site
    have kept := Laws.State.timer_sited failed reservable fun _ => repeatable
    exact Laws.State.rekindItem_wellFormed opened item.id (.timer failed)
      (fun _ _ _ _ => Laws.State.triggers_await.1 failed) fun other present same => by
        rw [opened.distinct.items.eq_of_id present inside same]
        exact ⟨kept.1, fun _ found => by rw [kept.2] at found; cases found⟩
  subscribed state kind element scope site _ := by
    have reserves := Laws.State.reserve_reserves state element scope site.role
    rw [Laws.State.openSubscription_eq, Laws.State.putItem_eq]
    exact ⟨reserves.scopes, fun occurrence member => reserves.mem_of member, by rw [Laws.State.reserve_slots (role := _)]⟩
  closeComplete _ _ leave writes formed member _ :=
    have ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    fired_complete closed fired leave writes .outward
  gatewayComplete state item gateway leave writes formed member attached _ := by
    obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    obtain ⟨host, present, named, ⟨begun, _⟩⟩ := formed.owned.attachments item member gateway attached
    have disarmed := Laws.State.disarm_wellFormed closed gateway
    have kept : host ∈ ((state.closeItem item.id).disarm gateway).occurrences := by
      refine Laws.State.disarm_keeps_begun _ gateway ?_ begun
      rw [Laws.State.closeItem_eq]; exact present
    refine fired_complete (named ▸ complete_wellFormed disarmed kept begun _ _ _)
      ((Laws.State.disarm_fired fired gateway).signal (fun _ same => by simp at same) (fun _ _ _ same => ?_)
        (fun _ _ _ _ _ same => by simp at same) fun _ _ same => by simp at same) leave writes .outward
    obtain ⟨rfl, -⟩ := Signal.complete.inj same
    have := formed.attachedReserved item member (by rw [attached]; rfl) host present named
    rw [begun] at this
    cases this
  interruptComplete _ _ host leave writes formed member _ := by
    obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    obtain ⟨withdrawn, kept⟩ := Laws.State.withdrawOccurrence_fired closed fired host
    obtain ⟨withdrawn, kept⟩ := Laws.State.withdrawHeldOf_fired withdrawn kept host
    exact fired_complete (queue_wellFormed (signal := .cancel host) withdrawn trivial) (kept.signal (fun _ same => by simp at same)
      (fun _ _ _ same => by simp at same) (fun _ _ _ _ _ same => by simp at same) fun _ _ same => by simp at same) leave
      writes .outward
  reopenComplete _ item detail leave writes formed member role reservable repeatable _ := by
    obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    have sited := Laws.State.timer_sited detail reservable fun _ => repeatable
    obtain ⟨reopened, kept⟩ := Laws.State.openSubscription_fired closed fired (.timer detail) item.element fired.1
      (fired_hangs formed member) (Laws.State.triggers_await.1 detail) sited.1 sited.2
      fun job => absurd job (Laws.State.role_element_ne_job role)
    exact fired_complete reopened kept leave writes .outward
  occur _ _ _ _ _ formed _ _ _ _ := queue_wellFormed formed trivial
  insideBegin state item element writes formed member start _ := by
    obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    have hosted : Laws.State.WellFormed program ((state.closeItem item.id).withdrawHost item.scope) ∧
        Laws.State.Fired program ((state.closeItem item.id).withdrawHost item.scope) item := by
      rcases Laws.State.withdrawHost_cases (state.closeItem item.id) item.scope with same | ⟨host, same⟩ <;> rw [same]
      · exact ⟨closed, fired⟩
      · exact ⟨Laws.State.disarm_wellFormed closed host, Laws.State.disarm_fired fired host⟩
    obtain ⟨withdrawn, kept⟩ := Laws.State.withdrawInside_fired hosted.1 hosted.2 item.scope
    obtain ⟨withdrawn, kept⟩ := Laws.State.withdrawHeld_fired withdrawn kept item.scope
    exact fired_begin withdrawn kept start element writes
  closeBegin _ _ element writes formed member start _ :=
    have ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    fired_begin closed fired start element writes
  reopenBegin _ item detail element writes formed member role start reservable repeatable _ := by
    obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    have sited := Laws.State.timer_sited detail reservable fun _ => repeatable
    obtain ⟨reopened, kept⟩ := Laws.State.openSubscription_fired closed fired (.timer detail) item.element fired.1
      (fired_hangs formed member) (Laws.State.triggers_await.1 detail) sited.1 sited.2
      fun job => absurd job (Laws.State.role_element_ne_job role)
    exact fired_begin reopened kept start element writes
  bareBegin _ item _ _ formed member _ := bareBegin_wellFormed formed rfl (formed.owned.itemScopes item member) .flow
  jobBegin _ item _ formed member _ :=
    have ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    bareBegin_wellFormed (fired_complete closed fired (.flows []) [] .outward) rfl
      (by rw [Laws.State.signal_eq, Laws.State.closeItem_eq]; exact formed.owned.itemScopes item member) .flow

/-- The compensation hooks' operations record (`Laws.Compensation.CompensationOps`) of `WellFormed`. -/
theorem compensationOps : Laws.Compensation.CompensationOps program (Laws.State.WellFormed program) where
  store _ _ _ formed runs _ indexed retainedIn counted triggered tabled committed _ :=
    Laws.State.slots_wellFormed formed ⟨formed.settled.parked, formed.settled.bodies,
      fun run member => formed.settled.resumed run (runs run member), formed.settled.queued, formed.settled.placed,
      formed.settled.coherent, fun run member => formed.settled.runsPlaced run (runs run member), formed.settled.grouped,
      formed.settled.raised⟩ (formed.busy.kept rfl rfl rfl rfl rfl (by simp only [Laws.State.keptAlive_eq]))
      (formed.reach.kept rfl rfl rfl rfl rfl rfl) (indexed formed.holders) (retainedIn formed.retainedIn) (counted formed.resumes) (triggered formed.triggers)
      formed.owned.parkedScopes formed.parkedTargets formed.parkedArrived formed.parkedIndexed
      (formed.covered.slots.runs rfl rfl rfl (fun run member => .inl (runs run member)) tabled
        (committed formed.covered.committed))
  tabled _ formed := formed.covered.records
  retainedIndexed _ formed := formed.retainedIn
  keyTabled _ formed occurrence member := by
    rw [Laws.State.keyOf_eq]
    exact ⟨formed.covered.activations occurrence member, Laws.State.instanceOf_tabled formed.issued _⟩
  linkedIssued _ formed occurrence member _ linked := by
    rcases Former.instanceLinked_present formed linked with same | ⟨-, there⟩
    · exact same ▸ Former.present_issued formed (formed.owned.occurrenceScopes occurrence member)
    · exact Former.present_issued formed there
  issuePosition _ formed := Laws.State.issuePosition_wellFormed formed
  issued state := by rw [Laws.State.issuePosition_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  fail _ _ formed := queue_wellFormed formed (by simp [Queueable])

/-- The compensation runs' operations record (`Laws.Compensation.RunsOps`) of `WellFormed`. -/
theorem runsOps : Laws.Compensation.RunsOps program (Laws.State.WellFormed program) Laws.State.Settled where
  fits _ run formed member :=
    ⟨formed.settled.resumed run member, (formed.settled.runsPlaced run member).1, (formed.settled.runsPlaced run member).2⟩
  stands _ run formed member := ⟨formed.covered.runsStanding run member, formed.covered.resumesIssued run member,
    formed.covered.runTriggers run member⟩
  triggered _ _ _ _ _ _ formed queued := (formed.queue.compensates _ _ _ _ _ queued).2
  issued _ formed := formed.issued.scopes
  keyed _ formed := formed.distinct.scopesKeyed
  slotsIssued _ formed body member scope active := (formed.settled.placed body member scope active).1
  tabled _ formed := formed.covered.records
  retainedIndexed _ formed := formed.retainedIn
  store _ _ _ formed kept _ _ _ indexed retainedIn counted triggered tabled committed _ := ⟨Laws.State.slots_wellFormed formed ⟨formed.settled.parked, formed.settled.bodies,
    fun run member => (kept run member).elim (formed.settled.resumed run) (·.1.1), formed.settled.queued,
    formed.settled.placed, formed.settled.coherent, fun run member => (kept run member).elim (formed.settled.runsPlaced run) (·.1.2),
    formed.settled.grouped, formed.settled.raised⟩ (formed.busy.kept rfl rfl rfl rfl rfl (by simp only [Laws.State.keptAlive_eq]))
    (formed.reach.kept rfl rfl rfl rfl rfl rfl) (indexed formed.holders) (retainedIn formed.retainedIn) (counted formed.resumes) (triggered formed.triggers) formed.owned.parkedScopes formed.parkedTargets formed.parkedArrived formed.parkedIndexed
    (formed.covered.slots.runs rfl rfl rfl (fun run member => (kept run member).imp id (·.2)) tabled
      (committed formed.covered.committed)),
    fun _ settled => settled⟩
  enter _ element parent locals formed stands _ := ⟨Laws.State.enterScope_wellFormed formed element stands locals
    (fun _ same => by cases same), fun _ settled => settled.enter formed.historic formed.issuer element stands locals none⟩
  entered _ _ _ _ := by rw [Laws.State.enterScope_eq]; exact ⟨Laws.State.ScopeOccurrenceId.parent?_child _ _ _, rfl, rfl, rfl⟩
  fresh _ element _ locals formed stands := ⟨Laws.State.enterScope_fresh formed.historic formed.issuer element stands locals none,
    Laws.State.enterScope_table formed.issuer element _ locals none⟩
  signalled _ _ := by rw [Laws.State.signal_eq]; exact ⟨rfl, .refl _, rfl⟩
  signalGrows _ _ := by rw [Laws.State.signal_eq]; exact .refl _
  cancel _ _ formed := ⟨queue_wellFormed formed trivial, fun _ settled => settled.signal fun _ same => by simp at same⟩
  ready _ _ _ _ formed := ⟨queue_wellFormed formed trivial, fun _ settled => settled.signal fun _ same => by simp at same⟩
  complete _ _ leave writes rule formed settled _ := ⟨settled_wellFormed formed settled leave writes rule,
    fun _ settled => settled.signal fun _ same => by simp at same⟩
  occur _ _ _ _ _ _ formed _ _ := ⟨queue_wellFormed formed trivial, fun _ settled => settled.signal fun _ same => by simp at same⟩
  begin _ _ _ _ formed stands _ standing := ⟨bareBegin_wellFormed formed (by simp [Laws.State.names]) stands (by
      obtain ⟨entry, inside, named⟩ := List.mem_map.mp standing
      exact .compensation (named ▸ formed.issued.scopes entry inside)),
    fun _ settled => settled.begin (by simp [Laws.State.names])⟩
  leave le _ _ _ formed member link _ := by
    obtain ⟨left, standing, frame⟩ := Laws.State.leaveChild_wellFormed formed member link
    exact ⟨left, standing, frame.occurrenceGrows, frame.scopeGrows, fun _ kept => frame.scopesSubset kept, frame.slots.bodies, fun _ settled =>
      settled.transport frame.occurrenceGrows (fun _ present _ => .inl (frame.occurrencesSublist.subset present))
        fun _ queued => queued.shrink (fun _ member => frame.signals ▸ member) (fun _ member => frame.tokensSublist.subset member)⟩

/-- Data's share of the state invariant, measured at P0 (P2's budget rests on it): the registered write and removal
hooks keep `Laws.State.WellFormed`. -/
theorem registeredWrites_wellFormed {ctx : Ctx} {scope : ScopeOccurrenceId} {writes : List (String × Value)}
    {rule : WriteRule} {state after : State} (formed : Laws.State.WellFormed ctx.program state)
    (stands : Laws.Step.ScopeStands state scope)
    (ran : Registry.hooks.writeOutputs ctx scope writes rule state = .ok after) : Laws.State.WellFormed ctx.program after :=
  (registered_writeOutputs Proofs.State.operations Proofs.State.stateFacts _ _ _ _ _ _ formed stands ran).1

theorem registeredRemovals_wellFormed {ctx : Ctx} {scope : ScopeOccurrenceId} {names : List String} {state after : State}
    (formed : Laws.State.WellFormed ctx.program state) (stands : Laws.Step.ScopeStands state scope)
    (ran : Registry.hooks.removeVariables ctx scope names state = .ok after) : Laws.State.WellFormed ctx.program after :=
  registered_removeVariables Proofs.State.operations Proofs.State.stateFacts _ _ _ _ _ formed stands ran

/-! ## The registered hooks' contract

The records of `WellFormed` are filled above, so `Laws.Step.HookContract Registry.hooks Laws.State.WellFormed` is
proved (`registered_contract`), and the state-invariant lane's statements follow from the contract and `phases`. -/

/-- The feature records of `WellFormed`. -/
theorem registeredOps_wellFormed : RegisteredOps Laws.State.WellFormed where
  operations := Proofs.State.operations
  issuer _ _ formed := formed.issuer
  indexed _ _ formed := ⟨formed.rangeKeyed, formed.attached⟩
  work _ := workOps
  flow _ := flowOps
  join _ := joinOps
  multiInstance _ := multiInstanceOps
  starts _ := startsOps
  scopes _ := scopesOps
  subscriptions _ := subscriptionsOps
  compensation _ := compensationOps
  propagation _ := propagationOps
  runs _ := runsOps

/-- The registered hooks and `Step`'s phases keep the issuer resets of every micro-step beside `WellFormed` (DC12). -/
theorem registered_framing : Laws.Step.Framing Registry.hooks Laws.State.WellFormed :=
  Cancellation.framing_registered registeredOps_wellFormed phases.toClosurePhases pipelinePhases

/-- The registered hooks and `Step`'s phases keep what the commit compacts under relative to every closure's start. -/
theorem registered_keysAux : Laws.Step.StartKeeps Registry.hooks Proofs.State.KeysAux :=
  Cancellation.keysAux_registered registeredOps_wellFormed phases.toClosurePhases pipelinePhases

/-- A committed input keeps the registered hooks' state well-formed. -/
theorem registered_stepKeeps : Proofs.State.StepKeepsWellFormed Registry.hooks :=
  Proofs.State.stepKeepsWellFormed (registered_contract registeredOps_wellFormed Proofs.State.stateFacts) phases
    pipelinePhases registered_framing registered_keysAux

/-- A committed start makes a well-formed state under the registered hooks. -/
theorem registered_startIs : Proofs.State.StartIsWellFormed Registry.hooks :=
  Proofs.State.startIsWellFormed (registered_contract registeredOps_wellFormed Proofs.State.stateFacts) phases
    pipelinePhases registered_framing registered_keysAux initial_wellFormed

/-- Every instance a committed population run holds is well-formed under the registered hooks. -/
theorem registered_populationKeeps : Proofs.State.PopulationKeepsWellFormed Registry.hooks :=
  Proofs.State.populationKeepsWellFormed registered_stepKeeps registered_startIs

/-! ## The closure relation

The closure relation runs any enabled unit where `Step.settle` runs one (`Concurrency.fire`), and an invariant whose
phases hold whichever unit runs holds at every state it reaches (`Concurrency.reaches_carries`). The registered phases
give `WellFormed` there, and the pairs beside it of the parked arrivals, of the running bodies, of the held entries and
of the scope tree's nesting (`reaches_nested`, which the commit keeps, `step_nested`) from their hooks' obligations, as `Laws.Step.settle_parked` and `Laws.Step.settle_bodied` give them over `Step.settle`'s order. Where the
parked arrivals' pair holds, an offer fails only as the gateway's hook or the offer's micro-step does, neither of
`Step.offerParked`'s invariant failures (`fire_offer_failed`, `reaches_offer_failed`). -/

/-- `WellFormed` holds at every state the closure relation reaches under the registered hooks. -/
theorem reaches_wellFormed {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog} {state after : State}
    (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : Laws.State.WellFormed ctx.program state) (between : Laws.Step.Between state) :
    Laws.State.WellFormed ctx.program after ∧ Laws.Step.Between after :=
  have contract := registered_contract registeredOps_wellFormed Proofs.State.stateFacts
  Concurrency.reaches_carries contract phases.toClosurePhases Proofs.State.stateFacts
    (Laws.Step.complete_keeps contract bodyPhases pipelinePhases Proofs.State.stateFacts) registered_framing
    (fun _ _ held => held) reach holds between

/-- The parked arrivals' pair holds at every state the closure relation reaches under the registered hooks, from their
obligations (`Laws.Step.ParkedHooks`). -/
theorem reaches_parked (parks : Laws.Step.ParkedHooks Registry.hooks) {ctx : Ctx} {d d' : Option UnitKey}
    {log log' : Step.RunLog} {state after : State} (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : Laws.Step.ParkedInv ctx.program state) (between : Laws.Step.Between state) :
    Laws.Step.ParkedInv ctx.program after ∧ Laws.Step.Between after :=
  Concurrency.reaches_carries parks.contract (Laws.Step.phases_parked phases).toClosurePhases Proofs.State.stateFacts
    (Laws.Step.complete_parkedSound parks bodyPhases pipelinePhases Proofs.State.stateFacts) registered_framing
    (fun _ _ held => held.1) reach holds between

/-- The running bodies' pair holds at every state the closure relation reaches under the registered hooks, from the
pair's hook contract. -/
theorem reaches_bodied (contract : Laws.Step.HookContract Registry.hooks Laws.Step.BodiedInv) {ctx : Ctx}
    {d d' : Option UnitKey} {log log' : Step.RunLog} {state after : State}
    (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : Laws.Step.BodiedInv ctx.program state) (between : Laws.Step.Between state) :
    Laws.Step.BodiedInv ctx.program after ∧ Laws.Step.Between after :=
  Concurrency.reaches_carries contract (Laws.Step.phases_bodied phases).toClosurePhases Proofs.State.stateFacts
    (Laws.Step.complete_keeps contract (Laws.Step.bodyPhases_bodied bodyPhases)
      (Laws.Step.pipelinePhases_bodied pipelinePhases) Proofs.State.stateFacts) registered_framing
    (fun _ _ held => held.1) reach holds between

/-- The held entries' pair holds at every state the closure relation reaches under the registered hooks, from their
obligations (`Laws.Step.HeldHooks`), so every begin any schedule runs hands its arrival an occurrence no held entry names
(`Laws.Step.begin_unheld`). -/
theorem reaches_held (obligations : Laws.Step.HeldHooks Registry.hooks) {ctx : Ctx} {d d' : Option UnitKey}
    {log log' : Step.RunLog} {state after : State} (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : Laws.Step.HeldInv ctx.program state) (between : Laws.Step.Between state) :
    Laws.Step.HeldInv ctx.program after ∧ Laws.Step.Between after :=
  Concurrency.reaches_carries obligations.contract (Laws.Step.phases_held phases).toClosurePhases Proofs.State.stateFacts
    (Laws.Step.complete_keeps obligations.contract (Laws.Step.bodyPhases_held bodyPhases)
      (Laws.Step.pipelinePhases_held pipelinePhases) Proofs.State.stateFacts) registered_framing
    (fun _ _ held => held.1) reach holds between

/-- The scope tree and the work in it follow the IL nesting at every state the closure relation reaches under the
registered hooks, from the pair's hook contract (`Laws.Step.NestedInv`, DC17), which the removal bridge reads
(`Concurrency.Removal.removes_of_run`). -/
theorem reaches_nested (contract : Laws.Step.HookContract Registry.hooks Laws.Step.NestedInv) {ctx : Ctx}
    {d d' : Option UnitKey} {log log' : Step.RunLog} {state after : State}
    (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : Laws.Step.NestedInv ctx.program state) (between : Laws.Step.Between state) :
    Laws.Step.NestedInv ctx.program after ∧ Laws.Step.Between after :=
  Concurrency.reaches_carries contract (Laws.Step.closurePhases_nested phases.toClosurePhases) Proofs.State.stateFacts
    (Laws.Step.complete_keeps contract (Laws.Step.bodyPhases_nested bodyPhases)
      (Laws.Step.pipelinePhases_nested pipelinePhases) Proofs.State.stateFacts) registered_framing
    (fun _ _ held => held.1) reach holds between

/-- **The scope tree follows the IL nesting at the start of every input** under the registered hooks, from the pair's
hook contract: a committed `Step.step`, a start or one on a committed instance where the pair held, leaves it holding,
the commit's renaming included (`Laws.Step.phases_nested`), so every closure `reaches_nested` reads starts from it. -/
theorem step_nested (contract : Laws.Step.HookContract Registry.hooks Laws.Step.NestedInv) {program : Program}
    {before : Option State} {input : Input} {after : State}
    (held : ∀ state, before = some state → Laws.Step.NestedInv program state ∧ Laws.State.Committed state ∧
      Laws.Step.Rested Registry.hooks program state)
    (ran : Step.step Registry.hooks program before input = .ok after) :
    Laws.Step.NestedInv program after ∧ Laws.State.Committed after ∧ Laws.Step.Rested Registry.hooks program after :=
  Proofs.State.step_keeps contract (Laws.Step.phases_nested phases)
    (Laws.Step.complete_keeps contract (Laws.Step.bodyPhases_nested bodyPhases)
      (Laws.Step.pipelinePhases_nested pipelinePhases) Proofs.State.stateFacts) registered_framing registered_keysAux
    (fun _ _ holds => holds.1) (fun _ _ holds committed => Laws.Step.reset_nested holds committed)
    (fun instanceId variables businessKey => ⟨initial_wellFormed program instanceId variables businessKey,
      Laws.Step.armed_nests program instanceId variables businessKey⟩) held ran

/-- **An offer of the closure relation fails only as the gateway's hook or the offer's micro-step does**, in a state
where DC23's pair holds. -/
theorem fire_offer_failed {hooks : Hooks} {ctx : Ctx} {draining : Option UnitKey} {index : Nat} {state : State}
    {failure : Failure} (holds : Laws.Step.ParkedInv ctx.program state)
    (fired : Concurrency.fire hooks ctx draining (.offer index) state = some (.error failure)) :
    (∃ p ∈ state.slots.parked, ∃ header payload occurrence unit, state.occurrence? p.occurrence = some occurrence ∧
      UnitKey.offerUnit? occurrence.id (Step.offerRound state occurrence.id) = some unit ∧
      hooks.arriveGateway ctx header payload occurrence { state with issuing := unit, issueNext := 0 } = .error failure) ∨
    ∃ key gateway scope offered,
      Step.microStep hooks ctx key (.idle scope) (some gateway) scope (fun _ => .ok offered) state = .error failure := by
  simp only [Concurrency.fire] at fired
  split at fired
  · obtain ⟨waiting, at_, ran⟩ := Option.bind_eq_some_iff.mp fired
    have member : waiting ∈ state.slots.parked := List.mem_of_getElem? at_
    split at ran
    · rename_i stopped
      cases Option.some.inj ran
      exact .inl (Laws.Step.offerParked_slot_hookFailed holds member (fun _ inside => inside) stopped)
    · cases ran
    · rename_i gateway scope occurrence offered stepped
      have keyed := Laws.Step.offerParked_keyed (fun _ inside => inside) stepped
      split at ran
      · rename_i unkeyed
        rw [unkeyed] at keyed
        cases keyed
      · rename_i key _
        refine .inr ⟨key, gateway, scope, offered, ?_⟩
        cases made : Step.microStep hooks ctx key (.idle scope) (some gateway) scope (fun _ => .ok offered) state with
        | error e =>
          rw [made] at ran
          simp only [Except.map, Option.some.injEq, Except.error.injEq] at ran
          rw [ran]
        | ok after =>
          rw [made] at ran
          cases Option.some.inj ran
  · cases fired

/-- **Under the registered hooks, an offer fails only as the gateway's hook or the offer's micro-step does at every
state the closure relation reaches** from DC23's pair, given the hooks' obligations (`Laws.Step.ParkedHooks`): the
pair holds there (`reaches_parked`). -/
theorem reaches_offer_failed (parks : Laws.Step.ParkedHooks Registry.hooks) {ctx : Ctx} {d d' : Option UnitKey}
    {log log' : Step.RunLog} {state after : State} (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : Laws.Step.ParkedInv ctx.program state) (between : Laws.Step.Between state) {index : Nat} {failure : Failure}
    (fired : Concurrency.fire Registry.hooks ctx d' (.offer index) after = some (.error failure)) :
    (∃ p ∈ after.slots.parked, ∃ header payload occurrence unit, after.occurrence? p.occurrence = some occurrence ∧
      UnitKey.offerUnit? occurrence.id (Step.offerRound after occurrence.id) = some unit ∧
      Registry.hooks.arriveGateway ctx header payload occurrence { after with issuing := unit, issueNext := 0 } =
        .error failure) ∨
    ∃ key gateway scope offered,
      Step.microStep Registry.hooks ctx key (.idle scope) (some gateway) scope (fun _ => .ok offered) after = .error failure :=
  fire_offer_failed (reaches_parked parks reach holds between).1 fired

/-! ## The cancellation lane

`Kernel.Proofs.Cancellation` proves the lane's statements for any hooks, or for the registered hooks from their feature
records and phases beside `WellFormed` (`Kernel.Proofs.Cancellation.Registered`), which this module fills. -/

/-- Queued work naming a removed scope occurrence has no effect under the registered hooks. -/
theorem registered_queuedWorkInert : Cancellation.QueuedWorkInert Registry.hooks :=
  Cancellation.queuedWorkInert

/-- An input addressed to a removed occurrence is rejected without effect under the registered hooks. -/
theorem registered_lateInputRejected : Cancellation.LateInputRejected Registry.hooks :=
  Cancellation.lateInputRejected

/-- Subtree removal under the registered hooks leaves nothing of the removed subtree. -/
theorem registered_subtreeRemoved : Cancellation.SubtreeRemoved Registry.hooks :=
  Cancellation.subtreeRemoved_registered registeredOps_wellFormed phases pipelinePhases

/-- Every begun occurrence an input on a running instance removes under the registered hooks ends once in its
journal. -/
theorem registered_removedEndOnce : Cancellation.RemovedEndOnce Registry.hooks :=
  Cancellation.removedEndOnce_registered registeredOps_wellFormed phases pipelinePhases

/-! ## The Multi-Instance lane

`Kernel.Proofs.MultiInstance.Hooks` proves what the lane's hooks enter through `Laws.MultiInstance.MultiInstanceOps`,
which this module fills for `Laws.State.WellFormed`. -/

/-- Under `cibLocals` the registered hooks enter each instance holding its `loopCounter`. -/
theorem registered_countersEntered : MultiInstance.CountersEntered Registry.hooks := by
  refine ⟨fun ctx _ _ loop _ state _ formed member begun cib apart ran => ?_,
    fun ctx _ _ _ state _ formed stands cib apart ran => ?_⟩
  · rw [Laws.Registry.hooks_arriveMultiInstance] at ran
    rcases MultiInstance.arriveMultiInstance_counted multiInstanceOps formed member begun
      (enterBody_wellFormed formed member begun _)
      (fun _ kept present => ⟨queueArm_wellFormed kept present begun _, fun _ settled => settled.signal fun _ same => by
        simp at same⟩) cib
      (Laws.MultiInstance.itemName_ne apart.1 apart.2.1 apart.2.2) ran with ⟨held, same⟩ | counted
    · subst same
      exact MultiInstance.nothingCounted fun other inside scope active =>
        (multiInstanceOps.placed _ other formed (by rwa [Laws.Hooks.hold_eq, Laws.State.putHeld_eq] at inside) scope active).1
    · exact counted
  · rw [Laws.Registry.hooks_instanceCompleted] at ran
    exact MultiInstance.instanceCompleted_counted multiInstanceOps formed stands cib
      (fun _ _ looped => Laws.MultiInstance.itemName_ne (apart _ _ looped).1 (apart _ _ looped).2.1
        (apart _ _ looped).2.2) ran

/-- A committed registered instance completion found CIB's counters held under `cibLocals`. -/
theorem registered_countersRead : MultiInstance.CountersRead Registry.hooks :=
  fun _ _ _ _ _ _ _ _ _ formed cib ran member owns looped slot => by
    rw [Laws.Registry.hooks_instanceCompleted] at ran
    exact MultiInstance.instanceCompleted_countersHeld formed.keyed (formed.formed _ member).owned
      (formed.formed _ member).coherent cib ran member owns looped slot

/-! ## The Multi-Instance output collection

What the registered `Hooks.completeBody` and `Hooks.instanceCompleted` queue is a body's completion writing what
`Laws.MultiInstance.WritesCollection` allows (`Laws.MultiInstance.finish_spec`, `MultiInstance.instanceCompleted_queues`),
the write of its counters, or the begins of its next instances; telling them apart is a `Signal` discrimination, made
here. -/

/-- What a completion writes under the output collection's name lists every slot's output in item order, when the loop
names its output data item (`MultiInstance.OutputsNamed`) and the slots fit the loop. -/
theorem collectsWritten {program : Program} {loop : MultiInstance} {run : MultiInstanceRun} {name : String}
    {written : List (String × Value)} (writes : Laws.MultiInstance.WritesCollection program loop run written)
    (named : MultiInstance.OutputsNamed program loop) (collection : loop.outputCollection = some name)
    (fits : Laws.MultiInstance.OutputsFit run loop) (value : Value) (present : (name, value) ∈ written) :
    ∃ outputs, collectionItems value = some outputs ∧ Laws.MultiInstance.Collects run (some outputs) := by
  obtain ⟨aggregates, _, listed⟩ := writes name value present
  obtain ⟨outputs, lists, collects⟩ := listed (named aggregates (by rw [collection]; rfl)) fits
  exact ⟨outputs, Laws.Hooks.collectionItems_lists lists, collects⟩

/-- A body's completion under the registered hooks writes the output collection listing every slot's output in item
order. -/
theorem registered_collectsOnCompletion : MultiInstance.CollectsOnCompletion Registry.hooks := by
  refine ⟨fun ctx _ _ loop _ state _ run _ formed named looped member owns collection ran => ?_,
    fun _ _ _ _ _ _ run loop _ formed named looped member owns collection ran => ?_⟩
  · rw [Laws.Registry.hooks_completeBody] at ran
    obtain ⟨found, located, finished⟩ := Laws.MultiInstance.completeBody_spec ran
    have one := Laws.MultiInstance.runOf?_keyed formed.keyed located member owns
    subst finished one
    obtain ⟨written, same, writes⟩ := Laws.MultiInstance.finish_spec ctx loop found state
    refine ⟨[.complete found.occurrence .outgoing written .outward],
      by rw [same, Laws.State.signal_eq, Laws.State.Queues, Laws.State.allSignals_append], ?_⟩
    intro queued inside _ value present shape
    have one := List.mem_singleton.mp inside
    subst one
    rcases shape with ⟨_, _, _, same⟩ | ⟨_, _, same⟩
    · obtain ⟨-, -, listed, -⟩ := Signal.complete.inj same
      subst listed
      exact collectsWritten writes named collection ((formed.formed found member).shaped loop looped).2.2.1 value present
    · cases same
  · rw [Laws.Registry.hooks_instanceCompleted] at ran
    obtain ⟨found, other, index, rest⟩ := MultiInstance.instanceCompleted_queues ran
    obtain ⟨output, done, _, queues⟩ := rest
    obtain ⟨new, queued, each⟩ := queues
    refine ⟨new, queued, fun _ _ _ _ inside value present => ?_⟩
    rcases each _ inside with ⟨_, _, _, same⟩ | ⟨_, same⟩ | ⟨_, same, writes, only⟩
    · cases same
    · cases same
    · obtain ⟨-, -, listed, -⟩ := Signal.complete.inj same
      have one := only run member owns
      subst listed one
      have looped' : other = loop := Option.some.inj ((done.looped : _ = some other).symm.trans looped)
      subst looped'
      have each := formed.formed found (Laws.MultiInstance.found_mem done.found)
      have fits := (each.shaped other done.looped).2.2.1
      exact collectsWritten writes named collection
        (MultiInstance.recorded_fits fits done.fits done.looped (done.recorded_instances each.coherent _)) value present

/-- A body's completion under the registered hooks writes its output collection once every slot is filled. -/
theorem registered_collectionWritten : MultiInstance.CollectionWritten Registry.hooks := by
  refine ⟨fun ctx _ _ loop _ state _ run _ formed member owns aggregates named filled ran => ?_,
    fun _ _ _ _ _ _ run _ _ _ formed looped member owns slot others aggregates named ran => ?_⟩
  · rw [Laws.Registry.hooks_completeBody] at ran
    obtain ⟨found, located, finished⟩ := Laws.MultiInstance.completeBody_spec ran
    have one := Laws.MultiInstance.runOf?_keyed formed.keyed located member owns
    subst finished one
    obtain ⟨written, value, same, present⟩ := Laws.MultiInstance.finish_collects ctx found state aggregates named filled
    refine ⟨[.complete found.occurrence .outgoing written .outward],
      by rw [same, Laws.State.signal_eq, Laws.State.Queues, Laws.State.allSignals_append], written, value, ?_, present⟩
    rw [owns]
    exact List.mem_singleton_self _
  · rw [Laws.Registry.hooks_instanceCompleted] at ran
    exact MultiInstance.instanceCompleted_collects formed.keyed (formed.formed run member).owned
      (formed.formed run member).coherent ran member owns looped slot others aggregates named

/-- An instance's completion under the registered hooks that leaves a slot of its body unfilled queues no completion
writing the output collection. -/
theorem registered_stopsUncollected : MultiInstance.StopsUncollected Registry.hooks := by
  intro _ _ _ _ _ _ run _ name ran member owns unfilled _ _
  rw [Laws.Registry.hooks_instanceCompleted] at ran
  obtain ⟨_, _, _, rest⟩ := MultiInstance.instanceCompleted_queues ran
  obtain ⟨_, _, _, queues⟩ := rest
  obtain ⟨new, queued, each⟩ := queues
  refine ⟨new, queued, fun _ _ _ _ inside value present => ?_⟩
  rcases each _ inside with ⟨_, _, _, same⟩ | ⟨_, same⟩ | ⟨_, same, writes, only⟩
  · cases same
  · cases same
  · obtain ⟨-, -, listed, -⟩ := Signal.complete.inj same
    have one := only run member owns
    subst listed one
    obtain ⟨slot, inside', open_⟩ := unfilled
    obtain ⟨filled, is⟩ := (writes name value present).2.1 slot inside'
    exact open_ filled is

/-! ## The former lanes

The statements of `Kernel.Proofs.Former` read `Hooks.writeOutputs` or no hook: each holds of every hooks record whose
`writeOutputs` is Data's, and of every `Laws.Step.StateFacts`. `CalledReadsIsolated` and `FailedSourcesRead` read no
hook and are proved where they are stated. -/

/-- A write from inside a called instance under the registered hooks changes no frame outside it. -/
theorem registered_calledWritesIsolated : Former.CalledWritesIsolated Registry.hooks :=
  Former.calledWritesIsolated Laws.Registry.hooks_writeOutputs

/-- An outward write under the registered hooks lands at the nearest owner within the writer's instance. -/
theorem registered_outputsAtNearestOwner : Former.OutputsAtNearestOwner Registry.hooks :=
  Former.outputsAtNearestOwner Laws.Registry.hooks_writeOutputs

/-- An outward write of a Scope's item under the registered hooks lands in its declaring occurrence. -/
theorem registered_outputsAtDeclaringOccurrence : Former.OutputsAtDeclaringOccurrence Registry.hooks :=
  Former.outputsAtDeclaringOccurrence Laws.Registry.hooks_writeOutputs

/-- A scope occurrence with a live child, a nested Call's root among them, is never the idle one the closure completes. -/
theorem stateFacts_nestedCallKeepsRootBusy : Former.NestedCallKeepsRootBusy :=
  Former.nestedCallKeepsRootBusy Proofs.State.stateFacts

/-- An input carrying a value outside the domain is rejected whole under the registered hooks. -/
theorem registered_valuesRejectedWhole : Former.ValuesRejectedWhole Registry.hooks :=
  Former.valuesRejectedWhole Registry.hooks

/-- A Call's return continues exactly its caller under the registered hooks. -/
theorem registered_returnContinuesCaller : Former.ReturnContinuesCaller Registry.hooks :=
  Former.returnContinuesCaller Laws.Registry.hooks_completeCall

/-- A Call installs its evaluated inputs as its called root's variables under the registered hooks. -/
theorem registered_callInstallsSnapshot : Former.CallInstallsSnapshot Registry.hooks :=
  Former.callInstallsSnapshot Laws.Registry.hooks_arriveActivity

/-- The registered hooks keep `WellFormed` and the lane invariant of called instances (`Former.Formed`): the feature
records follow from `WellFormed`'s and the lane's frames. -/
theorem formed_contract : Laws.Step.HookContract Registry.hooks Former.Formed :=
  registered_contract_of
    (Proofs.Cancellation.featureOps_frame registeredOps_wellFormed.toFeatureOps
      (fun program => (Former.callsFormed_alongside program).toFrameAlongside) Former.callsFormed_occursAlongside)
    (multiInstanceKeeps_of fun program => Proofs.Cancellation.multiInstanceOps_alongside
      (Former.callsFormed_alongside program) (registeredOps_wellFormed.multiInstance program))
    (Proofs.Cancellation.compensationKeeps_frame registeredOps_wellFormed Former.callsFormed_stores
      Former.callsFormed_occursAlongside)
    Proofs.State.stateFacts

/-- A committed input or start under the registered hooks keeps `Former.Formed`, from a before-state that keeps it. -/
theorem registered_formed {program : Program} {before : Option State} {input : Input} {after : State}
    (entry : ∀ state, before = some state → Former.Formed program state ∧ Laws.State.Committed state ∧ Laws.Step.Rested Registry.hooks program state)
    (ran : Step.step Registry.hooks program before input = .ok after) :
    Former.Formed program after ∧ Laws.State.Committed after ∧ Laws.Step.Rested Registry.hooks program after :=
  Proofs.State.step_keeps formed_contract (Former.formed_phases phases)
    (Laws.Step.complete_keeps formed_contract (Former.formed_phases phases).toBodyPhases
      (Former.callsFormed_pipelinePhases pipelinePhases) Proofs.State.stateFacts)
    registered_framing registered_keysAux (fun _ _ holds => holds.1) (fun _ _ holds => Former.formed_reset holds)
    (fun instanceId variables businessKey => ⟨initial_wellFormed program instanceId variables businessKey,
      Former.callsFormed_initial program instanceId variables businessKey⟩)
    entry ran

/-- A committed start keeps the lane invariant of called instances under the registered hooks. -/
theorem registered_callsFormedAtStart : Former.CallsFormedAtStart Registry.hooks := fun _ _ _ ran =>
  (registered_formed (fun _ given => by cases given) ran).1.2

/-- Every instance a committed population run holds keeps the lane invariant of called instances under the registered
hooks. -/
theorem registered_callsFormedInPopulation : Former.CallsFormedInPopulation Registry.hooks :=
  fun _ _ _ ran member inside =>
    (Laws.Population.runStimuli_held (good := fun program s => Former.Formed program s ∧ Laws.State.Committed s ∧
      Laws.Step.Rested Registry.hooks program s)
      ⟨fun _ _ _ _ holds stepped => registered_formed (fun _ given => by cases given; exact holds) stepped,
        fun _ _ _ stepped => registered_formed (fun _ given => by cases given) stepped⟩ ran member inside).1.2

/-- The registered hooks keep `WellFormed` and the placement lane under its premise (`Former.PlacedForm`): the feature
records follow from `WellFormed`'s and the lane's frames. -/
theorem placed_contract : Laws.Step.HookContract Registry.hooks Former.PlacedForm :=
  registered_contract_of
    (Proofs.Cancellation.featureOps_frame registeredOps_wellFormed.toFeatureOps
      (fun program => (Former.placedAlongside program).toFrameAlongside) Former.placedOccursAlongside)
    (multiInstanceKeeps_of fun program => Proofs.Cancellation.multiInstanceOps_alongside
      (Former.placedAlongside program) (registeredOps_wellFormed.multiInstance program))
    (Proofs.Cancellation.compensationKeeps_frame registeredOps_wellFormed Former.placedStores
      Former.placedOccursAlongside)
    Proofs.State.stateFacts

/-- A committed input or start under the registered hooks keeps `Former.PlacedForm`, from a before-state that keeps
it. -/
theorem registered_placedForm {program : Program} {before : Option State} {input : Input} {after : State}
    (entry : ∀ state, before = some state → Former.PlacedForm program state ∧ Laws.State.Committed state ∧ Laws.Step.Rested Registry.hooks program state)
    (ran : Step.step Registry.hooks program before input = .ok after) :
    Former.PlacedForm program after ∧ Laws.State.Committed after ∧ Laws.Step.Rested Registry.hooks program after :=
  have phases := Proofs.Frame.phases_alongside phases Former.placedStepAlongside Former.placing_reissue
  Proofs.State.step_keeps placed_contract phases
    (Laws.Step.complete_keeps placed_contract phases.toBodyPhases (Former.placed_pipelinePhases pipelinePhases)
      Proofs.State.stateFacts)
    registered_framing registered_keysAux (fun _ _ holds => holds.1) (fun _ _ holds => Former.placed_reset holds)
    (fun instanceId variables businessKey => ⟨initial_wellFormed program instanceId variables businessKey,
      fun _ => Former.placedLane_initial program instanceId variables businessKey⟩)
    entry ran

/-- A committed input under the registered hooks keeps the placement lane of a well-formed state of a program whose
references stay in one process. -/
theorem registered_placed {program : Program} {before after : State} {input : Input}
    (references : Laws.IL.ReferencesPlaced program) (rest : Laws.Step.AtRest Registry.hooks program before)
    (placed : Former.PlacedLane program before)
    (ran : Step.step Registry.hooks program (some before) input = .ok after) : Former.PlacedLane program after :=
  (registered_placedForm (fun _ given => by cases given; exact ⟨⟨rest.formed, fun _ => placed⟩, rest.committed, rest.rested⟩)
    ran).1.2 references

/-- A committed start keeps the placement lane under the registered hooks. -/
theorem registered_placedAtStart : Former.PlacedAtStart Registry.hooks := fun _ _ _ references ran =>
  (registered_placedForm (fun _ given => by cases given) ran).1.2 references

/-- Every instance a committed population run holds keeps the placement lane under the registered hooks. -/
theorem registered_placedInPopulation : Former.PlacedInPopulation Registry.hooks :=
  fun _ _ _ ran member inside references =>
    (Laws.Population.runStimuli_held (good := fun program s => Former.PlacedForm program s ∧ Laws.State.Committed s ∧
      Laws.Step.Rested Registry.hooks program s)
      ⟨fun _ _ _ _ holds stepped => registered_placedForm (fun _ given => by cases given; exact holds) stepped,
        fun _ _ _ stepped => registered_placedForm (fun _ given => by cases given) stepped⟩ ran member inside).1.2 references

/-- A committed input under the registered hooks names every called root it creates by its Call, keeps the lane
invariant of called instances and the placement lane, and leaves each called identity naming one instance. -/
theorem registered_calledIdentityUnique : Former.CalledIdentityUnique Registry.hooks :=
  fun _ _ before _ apart references rest calls placed ran =>
    have after := (registered_formed (before := some before)
      (fun _ given => by cases given; exact ⟨⟨rest.formed, calls⟩, rest.committed, rest.rested⟩) ran).1
    have placedAfter := registered_placed references rest placed ran
    ⟨fun _ member _ called => after.2.named.owner after.1 member called, after.2, placedAfter,
      Former.identitiesApart_of after.1 after.2 (Former.ownersPlaced_of after.1 after.2 placedAfter.placed apart)⟩

/-- The registered hooks, told of no writes, change nothing (`Laws.Subscriptions.offerWrites_nil`): the premise the join
diamond (`Proofs.Concurrency.join_arrivals_commute`) and the scope-entry diamond (`Laws.Step.scope_entries_commute`)
take of their hooks, so both hold of the real hooks from a state that logged no write, as a conclusion
(`Step.conclude`) and an input's start leave it. -/
theorem registered_unwritten (ctx : Ctx) (t : State) : Registry.hooks.written ctx [] t = .ok t := by
  rw [Laws.Registry.hooks_written]
  exact Laws.Subscriptions.offerWrites_nil ctx t

end Kernel.Proofs.Step
