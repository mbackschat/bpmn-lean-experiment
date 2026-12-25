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
public import Kernel.Proofs.Concurrency.Loop
public import Kernel.Proofs.Concurrency.Tasks
public import Kernel.Proofs.Concurrency.Offer
public import Kernel.Laws.Subscriptions.Conditions
public import Kernel.Laws.Step.Bodied
public import Kernel.Laws.Step.Held
public import Kernel.Laws.Step.Nested
public import Kernel.Proofs.Step.Subscriptions
public import Kernel.Proofs.Step.Work
public import Kernel.Proofs.Step.Scopes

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

/-- A flow token moved into an Exclusive Gateway with no `asyncBefore` job, whose arrival is its job's
(`Laws.Flow.standBefore_keeps`), leaves exactly the flows `Laws.Flow.ExclusiveTakes` allows (BPMN 2.0.2
§13.4.2, Table 13.2): the micro-step's body begins a fresh occurrence of the Gateway on that flow in the token's scope
occurrence and enqueues its completion, and nothing else, on the first candidate whose condition holds, else the default.
Each condition reads the variables visible from the token's scope occurrence and the logical time of the state the token
arrived in, so beginning the occurrence changes nothing a condition reads. The body runs under the micro-step's unit as
the issuer (DC12), which no condition reads. Stated for a program that declares no listener, whose start and take
listeners are silent (listener design D9). -/
def ExclusiveArrival : Prop :=
  ∀ (ctx : Ctx) (unit : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (gateway : ElementId) (header : Header)
    (payload : GatewayPayload) (candidates : List FlowId) (default : Option FlowId) (state after : State),
    (∀ id, ctx.program.executionListeners id = []) →
    (∀ flow record, ctx.program.flow? flow = some record → record.listeners = []) →
    ctx.program.target? flow = some gateway →
    ctx.program.element? gateway = some (.gateway header payload) →
    payload.kind = .exclusive candidates default → payload.envelope.asyncBefore = false →
    Step.moveToken Registry.hooks ctx unit (.flow flow scope source) state = .ok after →
    ∃ next sourceType begun occurrence taken evaluated,
      Step.arrive Registry.hooks ctx flow scope source { state with issuing := unit, issueNext := 0 } = .ok next ∧
      { state with issuing := unit, issueNext := 0 }.beginOccurrence { element := gateway, scope, incoming := some flow }
        (Step.roleOf ctx.program { element := gateway, scope, incoming := some flow }) sourceType = (begun, occurrence) ∧
      occurrence.element = gateway ∧ occurrence.scope = scope ∧ occurrence.incoming = some flow ∧
      next = begun.signal (.complete occurrence.id (.flows taken) (.values []) .outward) ∧
      Laws.Flow.ExclusiveTakes candidates default
        (Laws.Flow.candidateHolds ctx
          { variables := state.visible ctx.program scope, nowMs := state.logicalTimeMs, bounds := ctx.program.options.bounds })
        evaluated (some taken)

/-- The representative theorem of P0: `Step`'s token routing and dispatch (`Laws.Step`), the registered Gateway hook
(`Laws.Registry`), Flow's Exclusive Gateway lemma (`Laws.Flow`) and what a condition reads (`Laws.Hooks`,
`Laws.State`), composed without opening a body. -/
theorem exclusiveArrival : ExclusiveArrival := by
  intro ctx unit flow scope source gateway header payload candidates default state after silent untaken target element kind
    immediate ran
  obtain ⟨_, _, next, ⟨_, arrived, _⟩⟩ := Laws.Step.microStep_ok (Laws.Step.moveToken_flow ran)
  obtain ⟨reached, reachedTarget, ⟨taken, goes, took, arrival⟩⟩ := Laws.Step.arrive_ok arrived
  have same : reached = gateway := Option.some.inj (reachedTarget.symm.trans target)
  subst same
  obtain ⟨untouched, going⟩ := Laws.Step.tookTo_silent (by rw [Laws.Registry.hooks_take]; exact Laws.Listeners.take_silent untaken) took
  subst untouched going
  obtain ⟨no, _⟩ | ⟨_, arrival⟩ := arrival
  · cases no
  obtain ⟨standing, _⟩ | ⟨_, begun_⟩ := arrival
  · simp [element, Laws.IL.jobBefore_gateway, immediate] at standing
  obtain ⟨sourceType, begun, occurrence, ⟨_, made, dispatched⟩⟩ := Laws.Step.begin_ok begun_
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
  rw [Laws.Step.dispatch_gateway (isGateway ▸ element)] at dispatched
  have arriving := Laws.Step.gatewayBegin_idle (by rw [Laws.Registry.hooks_opensArms]; exact Laws.Flow.opensArms_exclusive kind)
    (by rw [Laws.Registry.hooks_listen]; exact Laws.Listeners.listen_silent silent) dispatched
  rw [Laws.Registry.hooks_arriveGateway] at arriving
  obtain ⟨taken, evaluated, signalled, takes⟩ := Laws.Flow.arriveGateway_exclusive kind arriving
  rw [inScope, Laws.Hooks.evalContext_eq, Laws.State.visible_congr (s := state) scopes variables,
    time] at takes
  exact ⟨next, sourceType, begun, occurrence, taken, evaluated, arrived, made, isGateway, inScope, onFlow, signalled,
    takes⟩

/-! ## The phases `Step` runs itself -/

/-- A start's fresh instance (`Laws.Step.step_keeps`'s `initial`). -/
theorem initial_wellFormed (program : Program) (instanceId : String) (variables : List (String × Value))
    (businessKey : Option String) :
    Laws.State.WellFormed program (State.initial instanceId variables businessKey) :=
  Laws.State.initial_wellFormed instanceId variables businessKey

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
    offered := fun _ _ count formed => Laws.State.offered_wellFormed formed count
    dequeue := fun _ _ _ formed fewer => Laws.State.dequeue_wellFormed formed fewer.sublist
    unqueue := fun _ _ unit _ formed => Laws.State.unqueue_wellFormed formed unit
    untoken := fun _ _ unit _ formed => Laws.State.untoken_wellFormed formed unit
    queueWrite := fun _ _ scope writes writer formed => queueWrite_wellFormed formed scope writes writer
    queueRemove := fun _ _ scope names source formed => queueRemove_wellFormed formed scope names source
    queueRelease := fun _ _ occurrence formed => queueRelease_wellFormed formed occurrence
    takeHeld := fun _ _ id formed => Laws.State.takeHeld_wellFormed formed id
    holdWrites := fun _ _ id writes formed => holdWrites_wellFormed formed id writes
    recordActivation := fun _ _ occurrence formed => recordActivation_wellFormed formed occurrence
    ownsListed := fun _ _ _ formed listed => Laws.State.ownedBy_nil formed.owners listed
    fireUntimed := fun _ _ key fired formed queued => (formed.queue.fires key fired queued).2
    endRecorded := fun _ _ status failure formed queued => formed.queue.ends status failure queued
    admittedSignal := fun _ _ _ _ formed found => Laws.State.admitted_signal formed found
    admittedToken := fun _ _ _ _ formed taken => by
      obtain ⟨_, found, rfl⟩ := taken.found
      exact Laws.State.admitted_token formed found
    completeQueued := fun _ _ _ _ _ _ formed completed => Laws.State.complete_completable formed completed
    resumable := fun _ _ _ _ _ _ _ _ formed found => ⟨Laws.State.resumable_signal formed found, exitsFrom_erased formed found⟩
    raisable := fun _ _ _ _ _ formed found => Laws.State.raisable_signal formed found
    housed := fun _ _ _ formed member => Laws.State.housed_wellFormed formed member
    issued := fun _ _ _ formed member => formed.issued.occurrences _ member
    keyed := fun _ _ formed => formed.distinct.items, issuer := fun _ _ formed => formed.issuer
    bodied := fun _ _ occurrence formed member => formed.bodyRoles occurrence member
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
      ⟨Laws.State.begin_wellFormed formed request role sourceType (mem stands) admitted.2.1 (fun e => .inl (roled e)) bodied admitted.2.2.2.1,
        Laws.State.begin_entry formed request role sourceType (mem stands) admitted.1 admitted.2.1
          admitted.2.2.1 admitted.2.2.2.2⟩
    reserve := fun _ _ element scope formed stands _ _ => Laws.State.reserve_wellFormed formed element scope (mem stands)
    cancel := fun _ le _ id formed _ => Laws.State.cancel_wellFormed formed id }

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
  startReserved _ _ _ sourceType formed member unnamed _ :=
    Laws.State.startReserved_closeOwnItems_wellFormed formed sourceType member unnamed.1
  removeOccurrence _ _ _ _ formed member free :=
    ⟨(Laws.State.removeOccurrence_wellFormed formed member free).1,
      List.mem_map.mp (Laws.State.removeOccurrence_wellFormed formed member free).2⟩
  recordEnd _ _ key terminal formed := Laws.State.recordEnd_wellFormed formed key terminal

/-! ## The feature records of `WellFormed`

The operations record each feature states for its lemmas, filled here from `Laws.State`, Work's and Subscriptions' in
their own modules (`Kernel.Proofs.Step.Work`, `Kernel.Proofs.Step.Subscriptions`), and the frame facts the registered
hooks' contract reads beside them. -/

/-- Flow's operations record (`Laws.Flow.FlowOps`) of `WellFormed`. -/
theorem flowOps : Laws.Flow.FlowOps program (Laws.State.WellFormed program) where
  emit _ _ flows _ formed stands _ _ := by
    obtain ⟨entry, inside, named⟩ := stands
    exact Laws.State.emit_wellFormed formed flows (List.mem_map.mpr ⟨entry, inside, named⟩)
  complete _ _ leave writes rule formed member begun _ := complete_wellFormed formed member begun leave writes rule
  openBefore _ element _ _ _ _ formed stands _ ends := by
    obtain ⟨entry, inside, named⟩ := stands
    exact Laws.State.openJob_wellFormed formed _ element (List.mem_map.mpr ⟨entry, inside, named⟩)
      (Laws.State.stands_before.mpr ⟨rfl, ends⟩) (by nofun)
  openAfter _ element _ _ _ _ _ formed stands _ numbered := by
    obtain ⟨entry, inside, named⟩ := stands
    exact Laws.State.openJob_wellFormed formed _ element (List.mem_map.mpr ⟨entry, inside, named⟩)
      (Laws.State.stands_after.mpr rfl) (by nofun) _ fun _ held => Laws.State.sourceTabled_numbered (by simpa [held] using numbered)
  openFinish _ element _ _ _ formed stands _ outflowless := by
    obtain ⟨entry, inside, named⟩ := stands
    exact Laws.State.openJob_wellFormed formed _ element (List.mem_map.mpr ⟨entry, inside, named⟩)
      (Laws.State.stands_finish.mpr ⟨rfl, outflowless⟩) (by nofun)

/-- The gateway an arrival runs is the arriving occurrence's element (`Laws.Flow.GatewayOf`): its own, or the one a join
wait's flow leads to, which a parked occurrence's record arrived at (`Laws.State.WellFormed.parkedRecord`). -/
theorem gatewayOf_element {state : State} (formed : Laws.State.WellFormed program state) {occurrence : Occurrence}
    {header : Header} {payload : GatewayPayload} (member : occurrence ∈ state.occurrences)
    (gateway : Laws.Flow.GatewayOf program state occurrence header payload) : header.id = occurrence.element := by
  obtain ⟨element, typed, how⟩ := gateway
  rw [← Laws.Step.gateway?_header typed]
  rcases how with found | ⟨waiting, waits, named, found⟩
  · exact Laws.IL.element?_header found
  · obtain ⟨target, ends, typed'⟩ := Option.bind_eq_some_iff.mp found
    rw [Laws.IL.element?_header typed']
    have := (formed.parkedRecord waits member named.symm).2.2
    rw [ends] at this
    exact Option.some.inj this

/-- Flow's join operations record (`Laws.Flow.JoinOps`) of `WellFormed`, what a join completes having settled. -/
theorem joinOps : Laws.Flow.JoinOps program (Laws.State.WellFormed program) Laws.State.Settled where
  park state waiting formed waits target := by
    obtain ⟨occurrence, member, named, begun⟩ := waits
    rw [Laws.State.park_eq]
    refine Laws.State.slots_wellFormed formed ⟨fun found inside => ?_, formed.settled.bodies, formed.settled.resumed,
      formed.settled.queued, formed.settled.placed, formed.settled.coherent, formed.settled.runsPlaced,
      formed.settled.raised, formed.settled.apart⟩ (by have b := Laws.State.park_busy formed.busy waiting; rw [Laws.State.park_eq] at b; exact b)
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
      formed.settled.runsPlaced, formed.settled.raised, formed.settled.apart⟩ b r formed.holders formed.retainedIn formed.resumes formed.triggers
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
  obtain ⟨standing, parent⟩ := formed.covered.bodies run.occurrence run.asRecord member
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
  slotScopesIssued _ formed _ held := formed.settled.slotScope_issued held
  recordWrites _ facts formed := ⟨Laws.State.recordWrites_wellFormed formed facts, fun _ settled => by
    rw [Laws.State.recordWrites_eq]; exact settled⟩
  stage _ element _ body dueMs priority formed stands _ settled looping _ :=
    ⟨Laws.State.openInstanceJob_wellFormed formed dueMs priority element stands settled.1 looping
        (Laws.Step.looping_unstarted looping),
      fun _ held => Laws.State.openInstanceJob_settled formed dueMs priority element stands body held,
      (Laws.State.openInstanceJob_frame _ dueMs priority element _ body).2.2 formed.issuer⟩
  standAfter state run index scope writes _ formed member slot stands _ := by
    have body := formed.settled.bodies run member
    have kept := Proofs.MultiInstance.settled_setRun (next := { run with awaiting := run.awaiting.insert index writes })
      formed.settled body
      ((formed.settled.placed run member).of_instances (Proofs.MultiInstance.awaiting_instances run index writes) rfl)
      (Proofs.MultiInstance.awaiting_coherent (formed.settled.coherent run member)
        ((formed.settled.coherent run member).held_of slot) writes)
      fun other inside context running stands' => by
        rw [Proofs.MultiInstance.awaiting_instances]
        exact formed.settled.apart run member other inside context running stands'
    have slots := setRun_slots formed (next := { run with awaiting := run.awaiting.insert index writes })
      (bodyLinked (run := run) formed member)
    have set : Laws.State.WellFormed program
        (Feature.MultiInstance.setRun state { run with awaiting := run.awaiting.insert index writes }) := by
      rw [Laws.MultiInstance.setRun_eq] at kept slots ⊢
      exact Laws.State.slots_wellFormed formed kept (formed.busy.kept rfl rfl rfl rfl rfl
        (by simp only [Laws.State.keptAlive_eq])) (formed.reach.kept rfl rfl rfl rfl rfl rfl) formed.holders
        formed.retainedIn formed.resumes formed.triggers formed.owned.parkedScopes formed.parkedTargets
        formed.parkedArrived formed.parkedIndexed slots
    have standsSet : scope ∈ Laws.State.scopeIds
        (Feature.MultiInstance.setRun state { run with awaiting := run.awaiting.insert index writes }) := by
      rw [Laws.MultiInstance.setRun_eq]; exact stands
    have issuedSet : Laws.State.OccurrenceIssued
        (Feature.MultiInstance.setRun state { run with awaiting := run.awaiting.insert index writes }) run.occurrence := by
      rw [Laws.MultiInstance.setRun_eq]; exact body.1
    rw [Laws.MultiInstance.stand_eq]
    refine ⟨set, Laws.State.openInstanceAfterJob_wellFormed set _ _ standsSet issuedSet, fun _ settled => ?_⟩
    exact Laws.State.openInstanceAfterJob_settled set _ _ _ standsSet _ (by rw [Laws.MultiInstance.setRun_eq]; exact settled)
  enter _ element parent locals formed stands source _ :=
    have owned := source.owned
    ⟨Laws.State.enterScope_wellFormed formed element stands locals owned,
      fun _ settled => settled.enter formed.historic formed.issuer element stands locals none, Laws.State.enterScope_fresh formed.historic formed.issuer element stands
        locals none⟩
  bind _ _ _ formed stands _ := ⟨Laws.State.bindLocals_wellFormed formed stands, fun _ settled => by
    rw [Laws.State.bindLocals_eq]; exact settled⟩
  begin _ _ formed bare _ stands continued _ _ _ := ⟨bareBegin_wellFormed formed bare stands (by
      obtain ⟨_, same, body⟩ := continued
      rw [same]; exact .multiInstance body.1), fun _ settled => settled.begin bare⟩
  defer _ _ formed _ bare _ := ⟨Laws.State.deferBegins_wellFormed formed
      (fun request member => ⟨(bare request member).1, (bare request member).2.1⟩) fun request member => by
        obtain ⟨_, same, body⟩ := (bare request member).2.2.1
        rw [same]; exact .multiInstance body.1,
    fun _ settled => settled.defer fun request member => (bare request member).1⟩
  record le state run index scope how results formed member slot stands _ := by
    obtain ⟨below, parentOf⟩ := formed.settled.placed run member _ (List.mem_of_getElem? slot)
    obtain ⟨entry, inside, named⟩ := List.mem_map.mp stands
    subst named
    obtain ⟨left, standing, frame⟩ := Laws.State.leaveChild_wellFormed formed inside (parentOf entry inside rfl).1
    have body : Laws.State.Settled (state.leaveScope le entry.id) run.occurrence :=
      (formed.settled.bodies run member).transport frame.occurrenceGrows
        (fun _ present _ => .inl (frame.occurrencesSublist.subset present))
        (fun _ queued => queued.shrink (fun _ member => frame.signals ▸ member) (fun _ member => frame.tokensSublist.subset member))
    have view : (Laws.MultiInstance.recorded run index how results).instances =
        run.instances.set index how.slot :=
      (Laws.MultiInstance.recorded_instances run index how results).trans (Laws.State.endedBy_instances_of slot how)
    have placed : Laws.State.Placed (state.leaveScope le entry.id) (Laws.MultiInstance.recorded run index how results) :=
      fun inner active => (formed.settled.placed run member).transport (Laws.State.leaveScope_grows formed.distinct.scopesKeyed entry.id)
        (fun _ present => .inl (frame.scopesSubset present)) inner
        ((List.mem_or_eq_of_mem_set (view ▸ active)).resolve_right fun ended => how.slot_ne_active _ ended.symm)
    have coherent := formed.settled.coherent run member
    have filled := Laws.State.endedBy_coherent coherent (by rw [← coherent.getElem?]; exact slot) how
    have kept := Proofs.MultiInstance.settled_setRun (next := Laws.MultiInstance.recorded run index how results)
      left.settled body placed (Laws.MultiInstance.coherent_recorded filled results)
      ((formed.settled.apart run member).shrink frame.slots.runs
        (fun _ _ _ _ stands => by
          obtain ⟨entry, inside, named⟩ := List.mem_map.mp stands
          exact List.mem_map.mpr ⟨entry, frame.scopesSubset inside, named⟩)
        fun _ active => (List.mem_or_eq_of_mem_set (view ▸ active)).resolve_right fun ended => how.slot_ne_active _ ended.symm)
    have parented : ∃ body ∈ (state.leaveScope le entry.id).scopes,
        body.id = (Laws.MultiInstance.recorded run index how results).scope ∧
        body.parent = some (Laws.MultiInstance.recorded run index how results).occurrence.scope ∧
          body.occurrence = some (Laws.MultiInstance.recorded run index how results).occurrence := by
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
  runs state _ next _ formed settledNext placedNext coherentNext opens _ held parented _ := by
    have kept := Proofs.MultiInstance.settled_setRun formed.settled settledNext placedNext coherentNext
      (Proofs.MultiInstance.opens_apart formed.settled opens fun waits => (held waits).1)
    have slots := setRun_slots formed parented
    rw [Laws.MultiInstance.setRun_eq] at *
    exact ⟨Laws.State.slots_wellFormed formed kept (formed.busy.kept rfl rfl rfl rfl rfl
      (by simp only [Laws.State.keptAlive_eq])) (formed.reach.kept rfl rfl rfl rfl rfl rfl) formed.holders formed.retainedIn formed.resumes
      formed.triggers formed.owned.parkedScopes formed.parkedTargets formed.parkedArrived formed.parkedIndexed slots, fun _ settled => settled⟩
  write _ scope writes writer formed _ :=
    ⟨queueWrite_wellFormed formed scope writes writer, fun _ settled => settled.signal fun _ same => by simp at same⟩

/-- What a body's own entry keeps `WellFormed` by (`Laws.MultiInstance.BodyOps`). -/
theorem bodyOps : Laws.MultiInstance.BodyOps program (Laws.State.WellFormed program) Laws.State.Settled where
  toMultiInstanceOps := multiInstanceOps
  hold _ _ formed member _ := hold_wellFormed formed member
  enterBody _ occurrence formed member begun unowned :=
    Laws.State.enterScope_wellFormed formed _ (formed.owned.occurrenceScopes _ member) _ (Laws.Flow.EntrySource.owned
      (.inl ⟨occurrence, member, rfl, begun, rfl, rfl, unowned⟩))

/-- Starts' operations record (`Laws.Starts.StartsOps`) of `WellFormed`. -/
theorem startsOps : Laws.Starts.StartsOps (Laws.State.WellFormed program) where
  complete _ _ leave writes rule formed member begun _ := complete_wellFormed formed member begun leave writes rule

/-- An occurrence a throw began is numbered under its element's own counter. -/
theorem begunFrom_role {inv : State → Prop} {state : State} {occurrence : Occurrence}
    (begun : Laws.State.BegunFrom inv state occurrence) : occurrence.role = .element :=
  let ⟨_, ⟨_, _, _, ⟨_, _, throws, _⟩⟩, _⟩ := begun; throws.role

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
  hostLeave _ _ formed settled := settled_wellFormed formed settled .raised (.values []) .outward
  raise _ event _ formed member begun raises _ := raiseFrom_wellFormed formed member begun event (fun _ same => by cases same) []
    fun _ => let ⟨_, begunFrom, _⟩ := raises; begunFrom_role begunFrom
  fire _ _ _ _ _ formed member signalled :=
    queue_wellFormed formed ⟨fireSound_of_open formed member ⟨signalled, _, _, rfl⟩, fun _ => nofun⟩
  batchIntents _ _ formed := formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply Laws.State.instanceOf_congr <;> rfl, recorded := id, items := .refl _,
      tokens := .refl _, signals := .refl _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl } rfl formed.startedOnce
      (formed.busy.frame rfl (Laws.State.busyScopes_congr rfl rfl rfl rfl rfl)) (formed.reach.kept rfl rfl rfl rfl rfl rfl)
  compensate _ _ _ _ _ _ formed member begun begunFrom _ named _ := queue_wellFormed formed ⟨fun _ same => by
    cases same
    refine ⟨fun _ _ same => by cases same; exact begun_settled formed member begun,
      fun waiting held => ?_, fun _ _ _ wrong => absurd (Option.some.inj wrong) Laws.State.complete_ne_raise⟩
    simp only [Option.bind_some, Laws.State.suspended?_complete, Option.some.injEq] at held
    subst held
    exact (formed.issued.occurrences _ member).scope, by
      subst named
      exact ⟨thrower_counted formed member (begunFrom_role begunFrom), fun _ none => by cases none⟩⟩
  failScope le _ _ _ _ _ _ formed found catcher _ := failExit_wellFormed le formed found catcher
  terminate le _ _ formed member begun :=
    have cleared := Laws.State.clearInside_inner formed member begun (inner := none) (by simp)
    ⟨cleared.1, cleared.2.1⟩
  openEffect _ detail _ formed member begun unstarted role event :=
    have sited := Laws.State.effect_sited detail (.inr event)
    Laws.State.openItem_wellFormed formed (.effect detail) member begun unstarted role sited.1 sited.2
      fun subscribed => absurd subscribed (Laws.State.effect_unsubscribed detail)
  signalOccurrences _ _ := by rw [Laws.State.signal_eq]
  signalItems _ _ := by rw [Laws.State.signal_eq]
  signalFrame _ _ := by rw [Laws.State.signal_eq]; exact ⟨rfl, rfl⟩
  begin _ _ _ _ _ formed stands _ := by
    obtain ⟨entry, inside, named⟩ := stands
    exact bareBegin_wellFormed formed (by simp [Laws.State.names]) (List.mem_map.mpr ⟨entry, inside, named⟩) .flow
  cancel _ _ formed := queue_wellFormed formed trivial
  withdrawHeld _ scope formed := Laws.State.withdrawHeld_wellFormed formed scope
  carry _ carried formed := carryUnoffered_wellFormed formed carried
  occur _ _ _ _ _ _ _ formed _ _ := queue_wellFormed formed trivial
  write _ _ _ _ formed := queue_wellFormed formed trivial
  endInstance _ _ _ formed recorded := queue_wellFormed formed recorded
  disarm _ host formed := ⟨Laws.State.disarm_wellFormed formed host, by rw [Laws.State.disarm_def]⟩
  rollBack le state scope _ _ _ parent _ formed stands host _ rolls _ _ := queue_wellFormed
    (Laws.State.clearAll_wellFormed formed (List.mem_map.mpr stands)) ⟨fun _ same => by
      cases same
      refine ⟨fun _ _ wrong => absurd wrong.symm Laws.State.complete_ne_occur, fun waiting held => ?_,
        fun _ _ _ wrong => absurd (Option.some.inj wrong) Laws.State.occur_ne_raise⟩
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
      obtain ⟨entry, inside, -, rfl, -⟩ := host
      obtain ⟨owner, member, rfl, -⟩ := formed.owned.scopeOwners entry inside id left
      exact cleared.occurrenceGrows _ (formed.issued.occurrences owner member)⟩⟩

/-- The compensation hooks' operations record (`Laws.Compensation.CompensationOps`) of `WellFormed`. -/
theorem compensationOps : Laws.Compensation.CompensationOps program (Laws.State.WellFormed program) where
  store _ _ _ formed runs _ indexed retainedIn counted triggered tabled committed _ :=
    Laws.State.slots_wellFormed formed ⟨formed.settled.parked, formed.settled.bodies,
      fun run member => formed.settled.resumed run (runs run member), formed.settled.queued, formed.settled.placed,
      formed.settled.coherent, fun run member => formed.settled.runsPlaced run (runs run member),
      formed.settled.raised, formed.settled.apart_store fun run member _ running => .inl ⟨run, runs run member, running⟩⟩
      (formed.busy.kept rfl rfl rfl rfl rfl (by simp only [Laws.State.keptAlive_eq]))
      (formed.reach.kept rfl rfl rfl rfl rfl rfl) (indexed formed.holders) (retainedIn formed.retainedIn) (counted formed.resumes) (triggered formed.triggers)
      formed.owned.parkedScopes formed.parkedTargets formed.parkedArrived formed.parkedIndexed
      (formed.covered.slots.runs rfl rfl rfl (fun run member => .inl (runs run member)) tabled
        (committed formed.covered.committed)) (exitRuns := fun run member => .inl (runs run member))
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
    ⟨formed.settled.resumed run member, formed.settled.runsPlaced run member⟩
  stands _ run formed member := ⟨formed.covered.runsStanding run member, formed.covered.resumesIssued run member,
    formed.covered.runTriggers run member, formed.exits.runs run member⟩
  triggered _ _ _ _ _ _ formed queued := (formed.queue.compensates _ _ _ _ _ queued).2
  issued _ formed := formed.issued.scopes
  keyed _ formed := formed.distinct.scopesKeyed
  slotScopesIssued _ formed _ held := formed.settled.slotScope_issued held
  tabled _ formed := formed.covered.records
  retainedIndexed _ formed := formed.retainedIn
  store _ _ _ formed kept fresh _ _ indexed retainedIn counted triggered tabled committed _ := ⟨Laws.State.slots_wellFormed formed ⟨formed.settled.parked, formed.settled.bodies,
    fun run member => (kept run member).elim (formed.settled.resumed run) (·.1.1), formed.settled.queued,
    formed.settled.placed, formed.settled.coherent, fun run member => (kept run member).elim (formed.settled.runsPlaced run) (·.1.2),
    formed.settled.raised, formed.settled.apart_store fresh⟩ (formed.busy.kept rfl rfl rfl rfl rfl (by simp only [Laws.State.keptAlive_eq]))
    (formed.reach.kept rfl rfl rfl rfl rfl rfl) (indexed formed.holders) (retainedIn formed.retainedIn) (counted formed.resumes) (triggered formed.triggers) formed.owned.parkedScopes formed.parkedTargets formed.parkedArrived formed.parkedIndexed
    (formed.covered.slots.runs rfl rfl rfl
      (fun run member => (kept run member).imp id fun fit => ⟨fit.2.1, fit.2.2.1, fit.2.2.2.1⟩) tabled
      (committed formed.covered.committed)) (exitRuns := fun run member => (kept run member).imp id (·.2.2.2.2)),
    fun _ settled => settled⟩
  recordWrites _ facts formed := ⟨Laws.State.recordWrites_wellFormed formed facts, fun _ settled => by
    rw [Laws.State.recordWrites_eq]; exact settled⟩
  enter _ element parent locals formed stands _ := ⟨Laws.State.enterScope_wellFormed formed element stands locals
    (fun _ same => by cases same), fun _ settled => settled.enter formed.historic formed.issuer element stands locals none⟩
  entered _ _ _ _ := by rw [Laws.State.enterScope_eq]; exact ⟨Laws.State.ScopeOccurrenceId.parent?_child _ _ _, rfl, rfl, rfl⟩
  fresh _ element _ locals formed stands := ⟨Laws.State.enterScope_fresh formed.historic formed.issuer element stands locals none,
    Laws.State.enterScope_table formed.issuer element _ locals none⟩
  signalled _ _ := by rw [Laws.State.signal_eq]; exact ⟨rfl, .refl _, rfl⟩
  signalGrows _ _ := by rw [Laws.State.signal_eq]; exact .refl _
  cancel _ _ formed := ⟨queue_wellFormed formed trivial, fun _ settled => settled.signal fun _ same => by simp at same⟩
  raise _ _ _ _ _ decided formed found :=
    have facts := Laws.State.exitOwner_raisable formed found decided
    ⟨queue_wellFormed formed ⟨facts.1, fun _ hosted => by
        rw [Laws.State.exitOrigin_def] at hosted; cases hosted; exact facts.2,
      fun cancel => by rw [Laws.State.isCancel_error] at cancel; cases cancel⟩,
      fun _ settled => settled.signal fun _ same => by simp at same⟩
  ready _ _ _ _ formed := ⟨queue_wellFormed formed trivial, fun _ settled => settled.signal fun _ same => by simp at same⟩
  complete _ _ leave writes rule formed settled _ := ⟨settled_wellFormed formed settled leave writes rule,
    fun _ settled => settled.signal fun _ same => by simp at same⟩
  occur _ _ _ _ _ _ formed _ _ := ⟨queue_wellFormed formed trivial, fun _ settled => settled.signal fun _ same => by simp at same⟩
  begin _ _ _ _ formed stands _ standing := ⟨bareBegin_wellFormed formed (by simp [Laws.State.names]) stands (by
      obtain ⟨entry, inside, named⟩ := List.mem_map.mp standing
      exact .compensation (named ▸ formed.issued.scopes entry inside)),
    fun _ settled => settled.begin (by simp [Laws.State.names])⟩
  stand _ _ _ _ dueMs priority formed standing _ keyed stood :=
    have grows := Laws.State.openHandlerJob_grows formed.issuer dueMs priority _ _
    ⟨Laws.State.openHandlerJob_wellFormed formed dueMs priority standing
        (let ⟨ordinal, same⟩ := keyed; ⟨_, ordinal, same⟩),
      grows.1, grows.2, fun _ settled => Laws.State.openHandlerJob_settled formed dueMs priority _ standing settled⟩
  leave le _ _ _ formed member link _ := by
    obtain ⟨left, standing, frame⟩ := Laws.State.leaveChild_wellFormed formed member link
    exact ⟨left, standing, frame.occurrenceGrows, frame.scopeGrows, fun _ kept => frame.scopesSubset kept, frame.slots.bodies, fun _ settled =>
      settled.transport frame.occurrenceGrows (fun _ present _ => .inl (frame.occurrencesSublist.subset present))
        fun _ queued => queued.shrink (fun _ member => frame.signals ▸ member) (fun _ member => frame.tokensSublist.subset member)⟩

/-- Data's share of the state invariant, measured at P0 (P2's budget rests on it): the registered write and removal
hooks keep `Laws.State.WellFormed`. -/
theorem registeredWrites_wellFormed {ctx : Ctx} {scope : ScopeOccurrenceId} {writes : List (String × Value)}
    {writer : Writer} {state after : State} (formed : Laws.State.WellFormed ctx.program state)
    (stands : Laws.Step.ScopeStands state scope)
    (ran : Registry.hooks.writeOutputs ctx scope writes writer state = .ok after) : Laws.State.WellFormed ctx.program after :=
  (registered_writeOutputs Proofs.State.operations Proofs.State.stateFacts _ _ _ _ _ _ formed stands ran).1

theorem registeredRemovals_wellFormed {ctx : Ctx} {scope : ScopeOccurrenceId} {names : List String}
    {source : WriteSource} {state after : State}
    (formed : Laws.State.WellFormed ctx.program state) (stands : Laws.Step.ScopeStands state scope)
    (ran : Registry.hooks.removeVariables ctx scope names source state = .ok after) : Laws.State.WellFormed ctx.program after :=
  registered_removeVariables Proofs.State.operations Proofs.State.stateFacts _ _ _ _ _ _ formed stands ran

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
  multiInstance _ := bodyOps
  starts _ := startsOps
  scopes _ := scopesOps
  subscriptions _ := subscriptionsOps
  compensation _ := compensationOps
  propagation _ := propagationOps
  listeners _ := {
    raise := fun s _ code message marked carried formed member begun => by
      cases marked
      · exact raiseCarrying_wellFormed formed member begun code message carried
      · exact raiseCarrying_wellFormed (Laws.State.markEndRaised_wellFormed formed _)
          ((Laws.State.markEndRaised_occurrences s _).symm ▸ member) begun code message carried
    raiseTaken := fun _ _ _ _ _ _ _ formed _ ⟨⟨entry, inside, named⟩, _⟩ => Laws.State.raiseCarrying_eq _ _ _ ▸
      queue_wellFormed (Laws.State.offered_wellFormed formed _) ⟨fun _ => ⟨named ▸ formed.issued.scopes entry inside, fun _ same => (by cases same),
        fun _ _ same => (by cases same)⟩, fun _ same => (by cases same),
        fun cancel => by rw [Laws.State.isCancel_error] at cancel; cases cancel⟩ }
  runs _ := runsOps

/-- The registered hooks and `Step`'s phases keep the issuer resets of every micro-step beside `WellFormed` (DC12). -/
theorem registered_framing : Laws.Step.Framing Registry.hooks Proofs.Step.registeredWrites Laws.State.WellFormed :=
  Cancellation.framing_registered registeredOps_wellFormed phases.toClosurePhases pipelinePhases

/-- The registered hooks and `Step`'s phases keep what the commit compacts under relative to every closure's start. -/
theorem registered_keysAux : Laws.Step.StartKeeps Registry.hooks Proofs.Step.registeredWrites Proofs.State.KeysAux :=
  Cancellation.keysAux_registered registeredOps_wellFormed phases.toClosurePhases pipelinePhases

/-- **A start's job is always placed**: nothing a start input runs before the job moves a scope occurrence
(`Laws.Step.rootOpened_keeps`), so the fresh instance's root, which declares the start, opens it: `job-unplaced` is
unreachable for a start, which fails only as its priority's evaluation does (R-43), never as a semantic failure. `unrun`
is what `Step.microStep` checks of the input's unit first. -/
theorem registered_startPlaced {ctx : Ctx} {start : ElementId} {payload : StartPayload} {trigger : StartTrigger}
    {at_ : Option Nat} {instanceId : String} {variables : List (String × Value)} {businessKey : Option String}
    {fresh opened : State} (stands : ctx.program.standingStart? start = some payload)
    (clocked : Step.advanceClock at_ ((State.initial instanceId variables businessKey).queueBatch (.ofRoot .seed)) = .ok fresh)
    (unrun : fresh.transitions.contains (.ofRoot .input) = false)
    (ran : Laws.Step.RootOpened Registry.hooks ctx payload trigger { fresh with issuing := .ofRoot .input, issueNext := 0 } opened)
    {cause : SemanticCause} {code : String} :
    Registry.hooks.standBefore ctx start none State.root (Step.markOffered .ran opened opened) ≠
      .error (.semanticFailure cause code) := by
  have formed := Laws.Step.advanceClock_keeps phases.toBodyPhases (phases.queueBatch ctx.program _ _ _ (Laws.Step.groupsRoots_none _)
    (Laws.Step.groupsQueued_initial _ _ _) (Laws.State.Journalled.seed _) (Laws.State.initial_wellFormed _ _ _)) clocked
  have entered := phases.enterUnit _ _ _ formed unrun (by simp) (Laws.Step.advanceClock_between (Proofs.State.initial_between _ _ _).1 clocked)
  have kept := (Laws.Step.rootOpened_keeps (registered_contract registeredOps_wellFormed Proofs.State.stateFacts)
    phases.toBodyPhases entered (Proofs.State.operations.rootStands _ _ entered) ran).2
  rw [Laws.Registry.hooks_standBefore]
  exact Laws.Flow.standBefore_root (Laws.Step.standingStart?_declared stands) fun entry inside _ => by
    rw [Laws.Step.markOffered_ran] at inside; exact Laws.Step.fresh_bare clocked entry (kept ▸ inside)

/-- **A Scope start's job is always placed**: the begin of a Scope hands its behaviour (`Step.scopeBehave`) a
state where the scope occurrence it entered stands for its element, calling no instance (`Laws.Step.ScopeEntered`, kept
by the begin's frame, `Laws.Step.beginScope_keeps`), and that scope occurrence declares the start whose job stands there,
so `job-unplaced` is unreachable for it, which fails only as its priority's evaluation does (R-43). -/
theorem registered_scopeStartPlaced {ctx : Ctx} {header : Header} {occurrence : Occurrence} {scope : ScopeOccurrenceId}
    {start : ElementId} {state : State} (formed : Laws.State.WellFormed ctx.program state)
    (entered : Laws.Step.ScopeEntered state occurrence scope) (named : header.id = occurrence.element)
    (stands : ctx.program.standingScopeStart? header.id = some start) {cause : SemanticCause} {code : String} :
    Registry.hooks.standBefore ctx start none scope state ≠ .error (.semanticFailure cause code) := by
  obtain ⟨entry, inside, same, recorded⟩ := entered
  rw [Laws.Registry.hooks_standBefore, ← same]
  exact Laws.Flow.standBefore_entered formed.distinct.scopesKeyed inside (by rw [named]; exact recorded.2.1) recorded.2.2.2.1
    (Laws.Step.standingScopeStart?_declared stands)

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
give `WellFormed` there, and the pairs beside it of the queued tokens, of the parked arrivals, of the running bodies, of the held entries and
of the scope tree's nesting (`reaches_nested`, which the commit keeps, `step_nested`) from their hooks' obligations, as `Laws.Step.settle_parked` and `Laws.Step.settle_bodied` give them over `Step.settle`'s order. Where the
parked arrivals' pair holds, a join ready at rest is ready in its turn (`registered_ready_in_turn`), so a round fails only
as a gateway's hook or a firing's micro-step does, with none of `Step.fireJoin`'s or `Step.offerParked`'s invariant failures
(`reaches_round_failed`). -/

/-- `WellFormed` holds at every state the closure relation reaches under the registered hooks. -/
theorem reaches_wellFormed {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog} {state after : State}
    (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : Laws.State.WellFormed ctx.program state) (between : Laws.Step.Between state) :
    Laws.State.WellFormed ctx.program after ∧ Laws.Step.Between after :=
  have contract := registered_contract registeredOps_wellFormed Proofs.State.stateFacts
  Concurrency.reaches_carries contract phases.toClosurePhases Proofs.State.stateFacts
    (Laws.Step.complete_keeps contract bodyPhases pipelinePhases Proofs.State.stateFacts) registered_framing
    (fun _ _ held => held) reach holds between

/-- No deferred action is queued at any state the closure relation reaches under the registered hooks and an
order-invariant schedule (`Laws.Step.NoDeferred`), so none of its units is one. -/
theorem reaches_noDeferred {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog} {state after : State}
    (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : Laws.State.WellFormed ctx.program state ∧ Laws.Step.NoDeferred ctx.program state) (between : Laws.Step.Between state) :
    (Laws.State.WellFormed ctx.program after ∧ Laws.Step.NoDeferred ctx.program after) ∧ Laws.Step.Between after :=
  have contract := registered_contract (Cancellation.registeredOps_alongside registeredOps_wellFormed
    Proofs.Frame.noDeferred_alongside Proofs.Frame.noDeferred_stores Proofs.Frame.noDeferred_occurs) Proofs.State.stateFacts
  have phases := Proofs.Frame.phases_alongside phases Proofs.Frame.noDeferred_step fun _ _ _ held => held
  Concurrency.reaches_carries contract phases.toClosurePhases Proofs.State.stateFacts
    (Laws.Step.complete_keeps contract phases.toBodyPhases (Proofs.Frame.noDeferred_pipelinePhases pipelinePhases)
      Proofs.State.stateFacts) registered_framing (fun _ _ held => held.1) reach holds between

/-- The parked arrivals' pair holds at every state the closure relation reaches under the registered hooks, from their
obligations (`Laws.Step.ParkedHooks`). -/
theorem reaches_parked (parks : Laws.Step.ParkedHooks Registry.hooks Proofs.Step.registeredWrites) {ctx : Ctx} {d d' : Option UnitKey}
    {log log' : Step.RunLog} {state after : State} (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : Laws.Step.ParkedInv ctx.program state) (between : Laws.Step.Between state) :
    Laws.Step.ParkedInv ctx.program after ∧ Laws.Step.Between after :=
  Concurrency.reaches_carries parks.contract (Laws.Step.phases_parked phases).toClosurePhases Proofs.State.stateFacts
    (Laws.Step.complete_parkedSound parks bodyPhases pipelinePhases Proofs.State.stateFacts) registered_framing
    (fun _ _ held => held.1) reach holds between

/-- The running bodies' pair holds at every state the closure relation reaches under the registered hooks, from the
pair's hook contract. -/
theorem reaches_bodied (contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites Laws.Step.BodiedInv) {ctx : Ctx}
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
theorem reaches_held (obligations : Laws.Step.HeldHooks Registry.hooks Proofs.Step.registeredWrites) {ctx : Ctx} {d d' : Option UnitKey}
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
theorem reaches_nested (contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites Laws.Step.NestedInv) {ctx : Ctx}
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
theorem step_nested (contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites Laws.Step.NestedInv) {program : Program}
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
      Laws.State.initial_nests (program := program) instanceId variables businessKey⟩) held ran

/-- The registered hooks' notices note no cancellation and log no write, and a notice of no write changes nothing. -/
theorem registered_notices : Laws.Step.NoticesDrained Registry.hooks where
  written ctx writes state _ ran :=
    ⟨Cancellation.registered_keeps (·.cancelled = state.draft.cancelled) ctx writes state _ (by simp) ran,
      Cancellation.registered_writes state.writes ctx writes state _ (by simp) ran⟩
  unwritten ctx state := by rw [Laws.Registry.hooks_written]; exact Laws.Subscriptions.offerWrites_nil ctx state

/-- Flow's gateway hook gives a round its turns (`Laws.Flow.join_turn`, `Laws.Flow.fires_after`). -/
theorem registered_turns : Laws.Step.JoinTurns Registry.hooks where
  change invariant positive targets ends parked ran := by
    rw [Laws.Registry.hooks_arriveGateway] at ran
    exact Laws.Flow.join_turn invariant positive targets ends parked ran
  again change apart targets ends parkedS parkedT beside arrived ran fires := by
    rw [Laws.Registry.hooks_arriveGateway] at ran ⊢
    exact Laws.Flow.fires_after change apart targets ends parkedS parkedT beside arrived ran fires

/-- What the firings of a round keep beside DC23's pair under the registered hooks. -/
theorem registered_fireJoin_keeps (parks : Laws.Step.ParkedHooks Registry.hooks Proofs.Step.registeredWrites) {ctx : Ctx}
    {slot : SlotKey} {s left : State} {key : UnitKey} (held : Laws.Step.ParkedInv ctx.program s ∧ Laws.Step.Between s)
    (fired : Step.fireJoin Registry.hooks ctx slot s = .ok (key, left)) :
    Laws.Step.ParkedInv ctx.program { left with reporting := [] } ∧ Laws.Step.Between { left with reporting := [] } := by
  have closurePhases := (Laws.Step.phases_parked phases).toClosurePhases
  have carried := Laws.Step.fireStep_carries parks.contract closurePhases Proofs.State.stateFacts
    (Laws.Step.complete_parkedSound parks bodyPhases pipelinePhases Proofs.State.stateFacts) registered_framing
    (fun _ _ held => held.1) held.1 held.2 (Laws.Step.fireStep_join (pick := .free) fired)
  exact ⟨closurePhases.unreport _ _ carried.1, carried.2.untabled, carried.2.seed, carried.2.seeded⟩

/-- **Under the registered hooks a join ready at rest is ready in its turn** (DC16), from a well-formed state between two
micro-steps: every join of its round fires at the state the round's earlier firings left, so `Step.fireJoin` never finds a
join of a round refused. -/
theorem registered_ready_in_turn {ctx : Ctx} (ends : Laws.IL.IncomingEnds ctx.program) {state mid : State}
    {slots earlier later : List SlotKey} {slot : SlotKey} {keys : List UnitKey}
    (holds : Laws.State.WellFormed ctx.program state) (between : Laws.Step.Between state) (drained : Laws.Step.Drained state)
    (ready : Step.readyJoins Registry.hooks ctx state = .ok slots) (split : slots = earlier ++ slot :: later)
    (ran : Concurrency.fireRound Registry.hooks ctx earlier state = .ok (keys, mid)) :
    ∃ found, Step.offerSlot Registry.hooks ctx mid slot = .ok (some found) := by
  have contract := registered_contract registeredOps_wellFormed Proofs.State.stateFacts
  refine Concurrency.ready_in_turn registered_turns registered_notices ends
    (inv := fun s => Laws.State.WellFormed ctx.program s ∧ Laws.Step.Between s) (fun _ held => held.1)
    (fun slot s key left held fired => ?_) ⟨holds, between⟩ drained ready split ran
  have carried := Laws.Step.fireStep_carries contract phases.toClosurePhases Proofs.State.stateFacts
    (Laws.Step.complete_keeps contract bodyPhases pipelinePhases Proofs.State.stateFacts) registered_framing
    (fun _ _ held => held) held.1 held.2 (Laws.Step.fireStep_join (pick := .free) fired)
  exact ⟨phases.toClosurePhases.unreport _ _ carried.1, carried.2.untabled, carried.2.seed, carried.2.seeded⟩

/-- `registered_ready_in_turn` at every state the closure relation reaches from a well-formed, drained one between two
micro-steps, as an attempted input leaves it (`Concurrency.opensAttempt_drained`). -/
theorem reaches_ready_in_turn {ctx : Ctx} (ends : Laws.IL.IncomingEnds ctx.program) {d d' : Option UnitKey}
    {log log' : Step.RunLog} {start state mid : State} {slots earlier later : List SlotKey} {slot : SlotKey}
    {keys : List UnitKey} (reach : Concurrency.Reaches Registry.hooks ctx d log start d' log' state)
    (holds : Laws.State.WellFormed ctx.program start) (between : Laws.Step.Between start) (drained : Laws.Step.Drained start)
    (ready : Step.readyJoins Registry.hooks ctx state = .ok slots) (split : slots = earlier ++ slot :: later)
    (ran : Concurrency.fireRound Registry.hooks ctx earlier state = .ok (keys, mid)) :
    ∃ found, Step.offerSlot Registry.hooks ctx mid slot = .ok (some found) :=
  have reached := reaches_wellFormed reach holds between
  registered_ready_in_turn ends reached.1 reached.2 (Concurrency.reaches_drained registered_notices reach drained)
    ready split ran

/-- **Under the registered hooks, a round fails only as one of its joins does at every state the closure relation
reaches** from DC23's pair and a drained state, given the hooks' obligations (`Laws.Step.ParkedHooks`): the pair holds
there (`reaches_parked`) and at every state the round's firings reach. -/
theorem reaches_round_failed (parks : Laws.Step.ParkedHooks Registry.hooks Proofs.Step.registeredWrites) {ctx : Ctx}
    (ends : Laws.IL.IncomingEnds ctx.program) {d d' : Option UnitKey} {log log' : Step.RunLog} {state after : State}
    (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after) (holds : Laws.Step.ParkedInv ctx.program state)
    (between : Laws.Step.Between state) (drained : Laws.Step.Drained state) {failure : Failure}
    (fired : Concurrency.fire Registry.hooks ctx d' .round after = some (.error failure)) :
    ∃ mid, Laws.Step.ParkedInv ctx.program mid ∧ Concurrency.JoinFails Registry.hooks ctx mid failure := by
  obtain ⟨mid, held, fails⟩ := Concurrency.fire_round_failed registered_turns registered_notices ends
    (inv := fun s => Laws.Step.ParkedInv ctx.program s ∧ Laws.Step.Between s) (fun _ held => held.1)
    (fun _ _ _ _ held fired => registered_fireJoin_keeps parks held fired) (reaches_parked parks reach holds between)
    (Concurrency.reaches_drained registered_notices reach drained) fired
  exact ⟨mid, held.1, fails⟩

/-- Every committed state of a run under the registered hooks is one an input may start from. -/
theorem committed_atRest {program : Program} {state : State} (run : Concurrency.Committed Registry.hooks program state) :
    Laws.Step.AtRest Registry.hooks program state := by
  induction run with
  | start ran => exact registered_startIs _ _ _ ran
  | step _ ran ih => exact registered_stepKeeps _ _ _ _ ih ran

/-- **Under the registered hooks the closure of an attempted input never refuses a join that was ready** (DC16):
`Step.settle` from where it begins, and the loop `Step.step` runs (`Concurrency.LoopUnrefused`). -/
theorem registered_unrefused {program : Program} (ends : Laws.IL.IncomingEnds program) {input : Input} {start : State}
    (opens : Concurrency.OpensAttempt Registry.hooks program input start) :
    (∀ before fuel work failure, Step.settle Registry.hooks (Laws.Step.inputCtx Registry.hooks program before input) fuel work
        (Step.RunLog.record {} (.ofRoot .input)) [] start = .error failure →
      Concurrency.FailsUnrefused Registry.hooks (Laws.Step.inputCtx Registry.hooks program before input)
        (Step.RunLog.record {} (.ofRoot .input)) start failure) ∧
      Concurrency.LoopUnrefused Registry.hooks program input start :=
  have contract := registered_contract registeredOps_wellFormed Proofs.State.stateFacts
  Concurrency.opensAttempt_unrefused contract phases.toClosurePhases Proofs.State.stateFacts
    (Laws.Step.complete_keeps contract bodyPhases pipelinePhases Proofs.State.stateFacts) registered_framing
    (fun _ run => committed_atRest run)
    (fun _ _ _ => ⟨initial_wellFormed program _ _ _, (Proofs.State.initial_between _ _ _).1⟩) registered_turns registered_notices ends opens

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
  refine ⟨fun ctx _ _ loop _ _ _ _ _ _ begun cib apart entry formed member frame ran => ?_,
    fun ctx _ _ state _ formed stands cib apart ran => ?_⟩
  · rw [Laws.Registry.hooks_behaveBody] at ran
    rw [Laws.Registry.hooks_enterBody] at entry
    exact MultiInstance.behaveBody_counted multiInstanceOps entry formed member begun frame.scopes
      (congrArg (·.multiInstances) frame.slots) cib (Laws.MultiInstance.itemName_ne apart.1 apart.2.1 apart.2.2) ran
  · rw [Laws.Registry.hooks_instanceCompleted, Laws.Registry.hooks_instanceEnded] at ran
    exact MultiInstance.instanceLeft_counted multiInstanceOps formed stands cib
      (fun _ _ looped => Laws.MultiInstance.itemName_ne (apart _ _ looped).1 (apart _ _ looped).2.1
        (apart _ _ looped).2.2)
      (ran.elim (fun ⟨_, ran⟩ => Laws.MultiInstance.instanceCompleted_left ran) Laws.MultiInstance.instanceEnded_left)

/-- A committed registered instance completion found CIB's counters held under `cibLocals`. -/
theorem registered_countersRead : MultiInstance.CountersRead Registry.hooks :=
  fun _ _ _ _ _ _ _ _ _ formed cib ran member owns looped slot => by
    rw [Laws.Registry.hooks_instanceCompleted] at ran
    exact MultiInstance.instanceCompleted_countersHeld formed.keyed (formed.formed _ member).owned
      (formed.formed _ member).coherent cib ran member owns looped slot

/-! ## The Multi-Instance output collection

What the registered `Hooks.completeBody` and `Hooks.instanceCompleted` queue is a body's completion writing what
`Laws.MultiInstance.WritesCollection` allows (`Laws.MultiInstance.finish_spec`, `MultiInstance.instanceLeft_queues`),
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
    refine ⟨[.complete found.occurrence .outgoing (.values written) .outward],
      by rw [same, Laws.State.signal_eq, Laws.State.Queues, Laws.State.allSignals_append], ?_, ?_⟩
    · intro queued inside _ _ _ _ shape
      have one := List.mem_singleton.mp inside
      subst one
      exact ⟨written, (Signal.complete.inj shape).2.2.1.symm⟩
    intro queued inside _ value present shape
    have one := List.mem_singleton.mp inside
    subst one
    rcases shape with ⟨_, _, _, same⟩ | ⟨_, _, same⟩
    · obtain ⟨-, -, listed, -⟩ := Signal.complete.inj same
      cases listed
      exact collectsWritten writes named collection ((formed.formed found member).shaped loop looped).2.2.1 value present
    · cases same
  · rw [Laws.Registry.hooks_instanceCompleted] at ran
    rcases MultiInstance.instanceLeft_queues (Laws.MultiInstance.instanceCompleted_left ran) with ⟨found, other, index, rest⟩ | stood
    rotate_left
    · exact ⟨[], by rw [Laws.State.Queues, stood, List.append_nil], fun _ _ _ _ inside => absurd inside List.not_mem_nil⟩
    obtain ⟨how, done, _, queues⟩ := rest
    obtain ⟨new, queued, each⟩ := queues
    refine ⟨new, queued, fun _ _ _ _ inside => ?_⟩
    rcases each _ inside with ⟨_, _, _, same⟩ | ⟨_, same⟩ | ⟨_, same, writes, only⟩
    · cases same
    · cases same
    · obtain ⟨-, -, listed, -⟩ := Signal.complete.inj same
      refine ⟨_, listed, fun value present => ?_⟩
      have one := only run member owns
      subst one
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
    refine ⟨[.complete found.occurrence .outgoing (.values written) .outward],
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
  rcases MultiInstance.instanceLeft_queues (Laws.MultiInstance.instanceCompleted_left ran) with ⟨_, _, _, rest⟩ | stood
  rotate_left
  · exact ⟨[], by rw [Laws.State.Queues, stood, List.append_nil], fun _ _ _ _ inside => absurd inside List.not_mem_nil⟩
  obtain ⟨_, _, _, queues⟩ := rest
  obtain ⟨new, queued, each⟩ := queues
  refine ⟨new, queued, fun _ _ _ _ inside => ?_⟩
  rcases each _ inside with ⟨_, _, _, same⟩ | ⟨_, same⟩ | ⟨_, same, writes, only⟩
  · cases same
  · cases same
  · obtain ⟨-, -, listed, -⟩ := Signal.complete.inj same
    refine ⟨_, listed, fun value present => ?_⟩
    have one := only run member owns
    subst one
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
  Former.returnContinuesCaller Laws.Registry.hooks_completeCall (fun wrote => Laws.Data.writeOutputs_inPlace wrote)
    fun _ _ _ _ none => by
    rw [Laws.Registry.workHooks_calledListen]; exact Laws.Listeners.calledEnd_silent none

/-- Under the registered hooks an effect's raise (`Feature.Work.raiseFrom` with `Data.writeOutputs`, the raise path of
`Registry.hooks.effectResult`, `Laws.Registry.hooks_effectResult`) queues its raise and nothing else: the writer queues
nothing (`Laws.Data.writeOutputs_batchSignals`), so `Laws.Work.raiseFrom_queue`'s premise holds (C9). -/
theorem registered_raiseFrom_queue {ctx : Ctx} {item : OpenItem} {place : Feature.Work.LocalPlace} {code : String}
    {message : Option String} {variables patch : List (String × Value)} {state after : State}
    (ran : Feature.Work.raiseFrom Feature.Data.writeOutputs ctx item place code message variables patch state = .ok after) :
    ∃ event origin, after.batchSignals = state.batchSignals ++ [.raise event origin] :=
  Laws.Work.raiseFrom_queue (fun wrote => Laws.Data.writeOutputs_batchSignals wrote) ran

/-- A Call installs its evaluated inputs as its called root's variables under the registered hooks. -/
theorem registered_callInstallsSnapshot : Former.CallInstallsSnapshot Registry.hooks :=
  Former.callInstallsSnapshot Laws.Registry.hooks_enterActivity Laws.Registry.hooks_behaveActivity
    (fun _ _ _ _ opened => by
      rw [Laws.Registry.workHooks_openCalled] at opened; exact Laws.Subscriptions.openStarts_stores opened)
    fun _ _ _ _ _ stood => by
      rw [Laws.Registry.workHooks_standCalled] at stood; exact Laws.Flow.standBefore_stores stood

/-- The registered hooks keep `WellFormed` and the lane invariant of called instances (`Former.Formed`): the feature
records follow from `WellFormed`'s and the lane's frames. -/
theorem formed_contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites Former.Formed :=
  registered_contract_of
    (Proofs.Cancellation.featureOps_frame registeredOps_wellFormed.toFeatureOps
      (fun program => (Former.callsFormed_alongside program).toFrameAlongside) Former.callsFormed_occursAlongside)
    (multiInstanceKeeps_of fun program => Proofs.Cancellation.multiInstanceOps_alongside
      (Former.callsFormed_alongside program) (Former.callsFormed_occursAlongside program).instances
      (registeredOps_wellFormed.multiInstance program))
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
theorem placed_contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites Former.PlacedForm :=
  registered_contract_of
    (Proofs.Cancellation.featureOps_frame registeredOps_wellFormed.toFeatureOps
      (fun program => (Former.placedAlongside program).toFrameAlongside) Former.placedOccursAlongside)
    (multiInstanceKeeps_of fun program => Proofs.Cancellation.multiInstanceOps_alongside
      (Former.placedAlongside program) (Former.placedOccursAlongside program).instances
      (registeredOps_wellFormed.multiInstance program))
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

/-- The registered hooks begin a plain User Task as the concurrency proofs ask. -/
theorem registered_tasks {ctx : Ctx} (declared : Laws.Hooks.Declared ctx) : Concurrency.TaskHooks Registry.hooks ctx where
  enters user bare unmapped single unframed _ _ := by rw [Laws.Registry.hooks_enterActivity]; exact Laws.Work.enterActivity_plain user bare unmapped single unframed ..
  timers user untimed _ _ := by rw [Laws.Registry.hooks_openTimers]; exact Laws.Work.openTimers_untimed user untimed ..
  behaves user occurrence inputs := by rw [Laws.Registry.hooks_behaveActivity]; exact Laws.Work.behaveActivity_user declared user occurrence inputs

/-- The registered hooks open a catch Event's item as the concurrency proofs ask. -/
theorem registered_catch {ctx : Ctx} (declared : Laws.Hooks.Declared ctx) : Concurrency.CatchHook Registry.hooks ctx where
  opens subscription occurrence unpriced := by
    rw [Laws.Registry.hooks_openCatch]; exact Laws.Subscriptions.openCatch_waits declared subscription occurrence unpriced

/-- The registered hooks end a unit quietly in a program that declares no listener. -/
theorem registered_quiet {ctx : Ctx} (executions : ∀ id, ctx.program.executionListeners id = []) (takes : ∀ flow record, ctx.program.flow? flow = some record → record.listeners = [])
    (own : ctx.program.listeners = []) (called : ∀ process ∈ ctx.program.processes, process.listeners = []) : Concurrency.QuietHooks Registry.hooks ctx where
  listen _ _ _ _ := by rw [Laws.Registry.hooks_listen]; exact Laws.Listeners.listen_silent executions
  take _ _ _ _ := by rw [Laws.Registry.hooks_take]; exact Laws.Listeners.take_silent takes
  process _ _ _ := by rw [Laws.Registry.hooks_processListen]; exact Laws.Listeners.processListen_silent own called
  cancelled occurrence state := by
    rw [Laws.Registry.hooks_cancelled]
    refine Laws.Listeners.cancelledEnds_unheard executions (fun _ _ named => ?_) occurrence state
    obtain ⟨_, _, resolved⟩ := Laws.Registry.listenersHooks_calledProcess named
    exact called _ (Laws.Work.calledProcess_mem resolved)
  written := registered_unwritten ctx

/-- The registered hooks offer a commit's writes as the concurrency proofs ask. -/
theorem registered_offer {ctx : Ctx} [Std.TransCmp ctx.issuerOrder] (declared : Laws.Hooks.Declared ctx) :
    Concurrency.OfferHook Registry.hooks ctx (Feature.Subscriptions.predicateHolds ctx) where
  offers edge := ⟨PilotOffered.wakes ctx, fun writes s formed ready => by
    have : PilotAccuracy.OpsHold := ⟨fun _ => subscriptionsOps⟩
    rw [Laws.Registry.hooks_written]
    exact Laws.Subscriptions.offerWrites_runs declared edge writes formed ready⟩

/-! ## A Timer's fire at an Activity

Every way a fire reaches `Step.fireItem`, a Timer input's lookup or a queued firing, hands it a fitted one, and a fitted
Timer's fire on an Activity's item that is no job runs `Feature.Work.fireTimeout` on the item's Timer. So
`activity-timer-without-timer`, and `Feature.Subscriptions.trigger`'s arm at a timeout listener's site, are unreachable
from a well-formed state; the code keeps each check. -/

/-- A fitted Timer's fire on an Activity's item that is no job runs the timeout of the item's own Timer. -/
theorem fireItem_fireTimeout {ctx : Ctx} {item : OpenItem} {at_ : Nat} {state : State}
    (unjobbed : item.kind.view.job = none) (active : ((ctx.program.element? item.element).bind (·.activity?)).isSome = true)
    (fits : Laws.State.FiredFits (.timer at_) item.kind) : ∃ timer, item.kind.view.timer = some timer ∧
      Step.fireItem Registry.hooks ctx item (.timer at_) state = Feature.Work.fireTimeout item timer at_ state := by
  obtain ⟨⟨header, payload⟩, activity⟩ := Option.isSome_iff_exists.mp active
  obtain ⟨timer, found, ran⟩ := Laws.Work.triggerActivity_timer (hooks := Registry.workHooks) (ctx := ctx)
    (write := Feature.Data.writeOutputs) (header := header) (payload := payload) (state := state) fits unjobbed
  exact ⟨timer, found, by rw [Laws.Step.fireItem_activity unjobbed activity, Laws.Registry.hooks_triggerActivity, ran]⟩

/-- What fits an item at a timeout listener's site is a Timer's fire, and runs that timeout, whether the fire runs in the
well-formed state `held` the item is open in or in the one the closure took the fire off its queue into. -/
theorem fireItem_timeout {ctx : Ctx} {item : OpenItem} {fired : Fired} {held state : State} {task : OccurrenceId}
    {listener : String} (formed : Laws.State.WellFormed ctx.program held) (member : item ∈ itemList held.openItems)
    (site : item.site = .timeout task listener) (fits : Laws.State.FiredFits fired item.kind) :
    ∃ at_ timer, fired = .timer at_ ∧ item.kind.view.timer = some timer ∧
      Step.fireItem Registry.hooks ctx item fired state = Feature.Work.fireTimeout item timer at_ state := by
  obtain ⟨active, isTimer⟩ := Laws.Subscriptions.timeout_activity formed member site
  have placed := (formed.sited item member).2.2.2
  rw [site] at placed
  obtain ⟨at_, timed⟩ := fits_timer (.inr isTimer) fits
  obtain ⟨timer, found, ran⟩ := fireItem_fireTimeout (state := state) (placed.unjobbed nofun nofun fun _ => nofun) active (timed ▸ fits)
  exact ⟨at_, timer, timed, found, timed ▸ ran⟩

/-- `fireItem_fireTimeout` for the item a Timer input names (`Step.timerItem?`). -/
theorem timerFire_activity {ctx : Ctx} {state : State} {occurrence : OccurrenceRef} {item : OpenItem} {at_ : Nat}
    (named : Step.timerItem? ctx state occurrence = some item) (unjobbed : item.kind.view.job = none)
    (active : ((ctx.program.element? item.element).bind (·.activity?)).isSome = true) :
    ∃ timer, item.kind.view.timer = some timer ∧
      Step.fireItem Registry.hooks ctx item (.timer at_) state = Feature.Work.fireTimeout item timer at_ state :=
  fireItem_fireTimeout unjobbed active (timerFire_fits at_ (Laws.Step.timerItem?_eq ▸ named)).2

/-- `fireItem_fireTimeout` for a queued Timer's fire the closure takes off a well-formed queue (`Laws.State.Popped`). -/
theorem dispatchFire_activity {ctx : Ctx} {key : ItemKey} {at_ : Nat} {state : State} {item : OpenItem}
    (popped : Laws.State.Popped (Laws.State.WellFormed ctx.program) (.fire key (.timer at_)) state)
    (found : state.openItems[key]? = some item) (unjobbed : item.kind.view.job = none)
    (active : ((ctx.program.element? item.element).bind (·.activity?)).isSome = true) :
    ∃ timer, item.kind.view.timer = some timer ∧
      Step.dispatchSignal Registry.hooks ctx (.fire key (.timer at_)) state =
        (Feature.Work.fireTimeout item timer at_ state).mapError (Step.locate (some item.element)) := by
  obtain ⟨timer, timed, ran⟩ := fireItem_fireTimeout (state := state) unjobbed active
    (Laws.Subscriptions.popped_fire_fits popped found)
  exact ⟨timer, timed, by rw [Laws.Step.dispatchSignal_fire found, ran]⟩

end Kernel.Proofs.Step
