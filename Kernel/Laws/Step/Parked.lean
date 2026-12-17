module

public import Kernel.Laws.Step.Keeps
public import Kernel.Laws.State.Parked.Stands

/-! # Laws of the step function: a parked arrival's record stands across the closure (DC23)

`Laws.State.ParkedSound` beside `WellFormed` (`ParkedInv`) across `Step`'s own phases (`phases_parked`), the completion
pipeline (`complete_parkedSound`) and so a whole closure (`settle_parked`), from what the hooks must keep
(`ParkedHooks`). Removing a record keeps the record-stands form only for an occurrence no arrival is parked as, which
the phases read from where the removal's occurrence comes from: a cancellation taken off a queue that kept the pair
(`cancel_parkedSound`), and a completion taken off one, or the fresh key of a reservation (`completion_unparked`).
Under the pair, `Step.offerParked` of a parked arrival takes neither `parked-without-gateway` arm
(`offerParked_parkedSound`). The lift to `Step.step` is `Kernel.Proofs.State.step_keeps` with these, in the lane that
discharges `ParkedHooks` for the registered hooks, which already lies in every feature's rebuild cone (guard 15).
Nothing executable imports this module; it reads no hook body.
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

/-- `WellFormed` with DC23's record-stands pair beside it. -/
def ParkedInv (program : Program) (s : State) : Prop := WellFormed program s ∧ ParkedSound s

/-- **What the hooks must keep of `ParkedInv`**, one obligation per `Hooks` field, never per mechanism pair (KD7): the
hook contract of the pair, and of the three hooks the completion pipeline runs between starting the completing
occurrence and removing its record, that they park nothing, so that occurrence stays unparked until its record goes.
Apart from `HookContract`, so the registered hooks' contract of `WellFormed` stands unchanged; the registered hooks
discharge it with the feature bodies (K5b). The join's park (`Hooks.arriveGateway`) is where the substance lies: it
parks only an arrival whose record stands (`Laws.State.park_parkedSound`'s premises) and queues completions only of
arrivals it unparked. -/
structure ParkedHooks (hooks : Hooks) (hookWrites : Laws.Step.PipelineWrites) : Prop where
  contract : HookContract hooks hookWrites ParkedInv
  leave : ∀ ctx occurrence state after, ParkedInv ctx.program state → hooks.leave ctx occurrence state = .ok after →
    ∀ w ∈ after.slots.parked, w ∈ state.slots.parked
  writeOutputs : ∀ ctx scope writes writer state after, ParkedInv ctx.program state →
    hooks.writeOutputs ctx scope writes writer state = .ok after → ∀ w ∈ after.slots.parked, w ∈ state.slots.parked
  completed : ∀ ctx occurrence state after, ParkedInv ctx.program state →
    hooks.completed ctx occurrence state = .ok after → ∀ w ∈ after.slots.parked, w ∈ state.slots.parked

/-! ## The occurrence a removal runs on -/

/-- A cancellation taken off a queue that kept the pair names no parked arrival: the queue's `ParkedUncompleted`
excluded it, and taking it off moves no arrival. -/
theorem popped_unparked {program : Program} {state : State} {id : OccurrenceId}
    (popped : Popped (ParkedInv program) (.cancel id) state) : ∀ w ∈ state.slots.parked, w.occurrence ≠ id := by
  obtain ⟨queue, unit, held, taken⟩ := popped
  obtain ⟨found, rfl⟩ := taken
  intro w member same
  have queued : Signal.cancel id ∈ allSignals queue := (allSignals_pop found).mem_iff.mpr (List.mem_cons_self ..)
  exact (held.2.uncompleted w member).2 (by rw [same]; exact queued)

/-- **The cancellation phase** (`BodyPhases.cancel`) keeps the pair, from the queue it was taken off. -/
theorem cancel_parkedSound {program : Program} {le : Issue → Issue → Bool} {state : State} {id : OccurrenceId}
    (holds : ParkedInv program state) (popped : Popped (ParkedInv program) (.cancel id) state) :
    ParkedInv program (state.cancelOccurrence le id) :=
  ⟨cancel_wellFormed holds.1 id, cancelOccurrence_parkedSound holds.1 holds.2 (popped_unparked popped)⟩

/-- The occurrence a completion pipeline runs on is no parked arrival: a completion taken off a queue that kept the pair,
which `ParkedUncompleted` excluded, or the fresh key of a reservation, never issued before while every parked arrival's
record stands, so was issued. -/
theorem completion_unparked {program : Program} {state : State} {id : OccurrenceId}
    (origin : CompletionFrom (ParkedInv program) state id) : ∀ w ∈ state.slots.parked, w.occurrence ≠ id := by
  rcases origin with ⟨held, holds, ⟨leave, writes, rule, queued⟩, kept⟩ | ⟨held, element, scope, reserved⟩
  · obtain ⟨_, _, rfl⟩ := kept
    intro w member same
    exact (holds.2.uncompleted w member).1 leave writes rule (by rw [same]; exact queued)
  · obtain ⟨holds, stands, made, named⟩ := reserved
    subst made
    intro w member same
    have old : w ∈ held.slots.parked := reserve_slots held element scope ▸ member
    obtain ⟨o, present, oNamed⟩ := holds.2.stands w old
    have reserves := reserve_reserves held element scope
    apply reserves.fresh holds.1.issuer (by rw [reserves.placed]; exact stands.mem)
    rw [named, ← same, ← oNamed]
    exact holds.1.issued.occurrences o present

/-! ## `Step`'s own phases -/

/-- The phases a micro-step's body runs keep the pair beside `WellFormed`: the reads are `WellFormed`'s, and each state
operation keeps the pair by its `Laws.State` law. -/
theorem bodyPhases_parked (phases : BodyPhases WellFormed) : BodyPhases ParkedInv where
  clock _ _ atMs holds := ⟨phases.clock _ _ atMs holds.1, holds.2.same rfl rfl fun _ inside => inside⟩
  offered _ _ count holds := ⟨phases.offered _ _ count holds.1, holds.2.same rfl rfl fun _ inside => inside⟩
  dequeue _ _ signals holds fewer := ⟨phases.dequeue _ _ signals holds.1 fewer, holds.2.same rfl rfl (allSignals_batch fewer.sublist)⟩
  unqueue _ _ unit issuer holds := ⟨phases.unqueue _ _ unit issuer holds.1, holds.2.same rfl rfl allSignals_unqueue⟩
  untoken _ s unit issuer holds :=
    ⟨phases.untoken _ _ unit issuer holds.1, by rw [takeToken_eq]; exact holds.2.same rfl rfl fun _ inside => inside⟩
  queueWrite _ _ scope writes writer holds :=
    ⟨phases.queueWrite _ _ scope writes writer holds.1, signal_parkedSound holds.2 fun _ _ => ⟨fun _ _ _ => nofun, nofun⟩⟩
  queueRemove _ _ scope names source holds :=
    ⟨phases.queueRemove _ _ scope names source holds.1, signal_parkedSound holds.2 fun _ _ => ⟨fun _ _ _ => nofun, nofun⟩⟩
  queueRelease _ _ occurrence holds :=
    ⟨phases.queueRelease _ _ occurrence holds.1, signal_parkedSound holds.2 fun _ _ => ⟨fun _ _ _ => nofun, nofun⟩⟩
  takeHeld _ _ id holds :=
    ⟨phases.takeHeld _ _ id holds.1, by rw [takeHeld_def, dropHeld_eq]; exact holds.2.same rfl rfl fun _ inside => inside⟩
  recordActivation _ _ occurrence holds :=
    ⟨phases.recordActivation _ _ occurrence holds.1, by rw [recordActivation_eq]; exact holds.2.same rfl rfl fun _ inside => inside⟩
  fireUntimed _ _ key fired holds := phases.fireUntimed _ _ key fired holds.1
  ownsListed _ _ id holds := phases.ownsListed _ _ id holds.1
  endRecorded _ _ status failure holds := phases.endRecorded _ _ status failure holds.1
  admittedSignal _ _ unit request holds := phases.admittedSignal _ _ unit request holds.1
  admittedToken _ _ request popped holds := phases.admittedToken _ _ request popped holds.1
  completeQueued _ _ id leave writes rule holds := phases.completeQueued _ _ id leave writes rule holds.1
  resumable _ _ scope activity trigger leave resume unit holds :=
    phases.resumable _ _ scope activity trigger leave resume unit holds.1
  raisable _ _ raised origin unit holds := phases.raisable _ _ raised origin unit holds.1
  housed _ _ occurrence holds := phases.housed _ _ occurrence holds.1
  issued _ _ occurrence holds := phases.issued _ _ occurrence holds.1
  keyed _ _ holds := phases.keyed _ _ holds.1
  issuer _ _ holds := phases.issuer _ _ holds.1
  bodied _ _ occurrence holds := phases.bodied _ _ occurrence holds.1
  newest _ _ request role sourceType holds := phases.newest _ _ request role sourceType holds.1
  unrun _ _ request role sourceType holds := phases.unrun _ _ request role sourceType holds.1
  unowned _ _ request role sourceType holds := phases.unowned _ _ request role sourceType holds.1
  parkedBegun _ _ waiting occurrence holds := phases.parkedBegun _ _ waiting occurrence holds.1
  endInstance _ le _ status failure holds recorded := by
    refine ⟨phases.endInstance _ le _ status failure holds.1 recorded, ?_⟩
    rw [endInstance_eq]
    exact clearRoot_parkedSound holds.1 holds.2 status failure
  -- An admitted request's named reservation is unclaimed, so no arrival is parked as it (`SlotCompletes`).
  begin _ _ request role sourceType holds stands admitted roled bodied assigned origin :=
    have begun := phases.begin _ _ request role sourceType holds.1 stands admitted roled bodied assigned
      (origin.mono fun _ held => held.1)
    ⟨⟨begun.1, begin_parkedSound holds.1.distinct.occurrencesKeyed holds.2 (fun w member reserved =>
      (admitted.2.1 w.occurrence (by simp [names, reserved])).2.2.2 (.inl ⟨w, member, rfl⟩)) role sourceType⟩, begun.2⟩
  reserve _ _ element scope holds stands pending popped :=
    have reserved := phases.reserve _ _ element scope holds.1 stands
      (let ⟨held, kept, waiting⟩ := pending; ⟨held, kept.1, waiting⟩)
      (let ⟨leave, writes, rule, queued⟩ := popped; ⟨leave, writes, rule, queued.imp fun _ held => held.1⟩)
    ⟨⟨reserved.1, reserve_parkedSound holds.2 element scope⟩, reserved.2⟩
  cancel _ _ _ _ holds popped := cancel_parkedSound holds popped

/-- **The commit's renaming** (`Step.compact`): a parked arrival is renamed with its key, and the key of every record
stands renamed (`compact_occurrenceKey_mem`), whatever two records the renaming sends to one key. -/
theorem compact_stands {schedule : BranchSchedule} {start : State} {log : RunLog} {s t : State}
    (ran : compactSpec schedule start log s = .ok t) (stands : RecordStands s) : RecordStands t := by
  intro w member
  obtain ⟨old, inside, rfl⟩ := compact_parked_of ran member
  obtain ⟨o, present, named⟩ := stands old inside
  obtain ⟨n, kept, same⟩ := compact_occurrenceKey_mem ran present
  exact ⟨n, kept, by rw [same, named]⟩

/-- Ordering the journal (`Step.orderJournal`) keeps the pair: the ordering keeps the arrivals and the records, the
renaming keeps the record-stands form, and the committed state queues no signal. -/
theorem orderJournal_parkedSound {program : Program} {schedule : BranchSchedule} {start state : State} {log : RunLog}
    {after : State} (formed : WellFormed program state) (sound : ParkedSound state) (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) : ParkedSound after := by
  have ran := orderJournal_spec formed counted batches made
  have facts := ordered_facts log formed counted batches
  have quiet := (compact_quiet ran ⟨facts.quietSignals, facts.quietTokens⟩).1
  refine ⟨compact_stands ran (sound.same (t := ordered log state) rfl rfl fun _ inside => ?_).stands, fun _ _ => ?_⟩
  · rw [facts.quietSignals] at inside; cases inside
  · rw [quiet]; exact ⟨fun _ _ _ => List.not_mem_nil, List.not_mem_nil⟩

/-- `Step`'s phases keep the pair beside `WellFormed`: the body's by `bodyPhases_parked`, the rest touching neither the
arrivals nor the records and queueing no signal, and the ordering by `orderJournal_parkedSound`. -/
theorem phases_parked (phases : Phases WellFormed) : Phases ParkedInv :=
  { bodyPhases_parked phases.toBodyPhases with
    journal := fun _ _ unit transition holds fresh started ended =>
      ⟨phases.journal _ _ unit transition holds.1 fresh started ended, holds.2.same rfl rfl fun _ inside => inside⟩
    queueBatch := fun _ s unit grouped groups apart journalled holds =>
      ⟨phases.queueBatch _ _ unit grouped groups apart journalled holds.1,
        holds.2.same (by rw [queueBatch_grouped_eq]) (by rw [queueBatch_grouped_eq]) fun _ inside =>
          let ⟨_, perm, sub⟩ := allSignals_queueBatch s unit grouped
          sub.subset (perm.subset inside)⟩
    enterUnit := fun _ _ unit holds unrun unseeded untabled =>
      ⟨phases.enterUnit _ _ unit holds.1 unrun unseeded untabled, holds.2.same rfl rfl fun _ inside => inside⟩
    leaveUnit := fun _ _ holds ran seed =>
      ⟨phases.leaveUnit _ _ holds.1 ran seed, holds.2.same rfl rfl fun _ inside => inside⟩
    unreport := fun _ _ holds => ⟨phases.unreport _ _ holds.1, holds.2.same rfl rfl fun _ inside => inside⟩
    runOrder := fun _ start s log holds counted batches keys after made =>
      ⟨phases.runOrder _ start s log holds.1 counted batches keys after made,
        orderJournal_parkedSound holds.1 holds.2 counted batches made⟩ }

/-! ## The completion pipeline -/

/-- **The completion pipeline keeps the pair** (`PipelineKeeps`): the walk of `complete_keeps`, carrying that the
completing occurrence is no parked arrival (`completion_unparked`) to its removal, since no phase between parks
(`ParkedHooks`). -/
theorem complete_parkedSound {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (parks : ParkedHooks hooks hookWrites) (phases : BodyPhases WellFormed)
    (pipeline : PipelinePhases WellFormed) (facts : StateFacts) : PipelineKeeps hooks ParkedInv := by
  intro ctx id leave writes rule state after holds free unstaged source origin ran
  have unparked := completion_unparked origin
  obtain ⟨occurrence, sourceType, begun, steps⟩ := complete_ok ran
  obtain ⟨left, selected, written, steps⟩ := steps
  obtain ⟨found, _, leaving, steps⟩ := steps
  obtain ⟨made, choosing, writing, finishes⟩ := steps
  obtain ⟨member, named⟩ := facts.found _ _ _ found
  obtain ⟨begunMember, begunFlag, begunId, reservation⟩ := facts.startReserved state occurrence sourceType member
  obtain ⟨begunScope, reservedScopes, begunElement, reservedInstances⟩ := reservation
  have closedSlots : ((state.startReserved occurrence sourceType).1.closeOwnItems id).slots = state.slots := by
    rw [closeOwnItems_def]; exact (startReserved_facts sourceType member).2.2.2.2.2.2
  have closedHolds : ParkedInv ctx.program ((state.startReserved occurrence sourceType).1.closeOwnItems id) := by
    rw [← named]
    exact ⟨pipeline.startReserved _ state occurrence sourceType holds.1 member ⟨named ▸ free, unstaged occurrence member named⟩,
      closeOwnItems_parkedSound (startReserved_parkedSound holds.1.distinct.occurrencesKeyed holds.2 member sourceType) _⟩
  obtain ⟨closedFrame, closedFree⟩ := facts.closeOwnItems (state.startReserved occurrence sourceType).1 id
    (startReserved_openItems state occurrence sourceType ▸ phases.keyed _ _ holds.1)
  subst made
  have inClosed := closedFrame.begun _ begunMember begunFlag
  obtain ⟨leftHolds, leftFrame, detached⟩ := parks.contract.leave _ _ _ _ closedHolds inClosed leaving
  have leftUnparked : ∀ w ∈ left.slots.parked, w.occurrence ≠ id := fun w inside =>
    unparked w (closedSlots ▸ parks.leave _ _ _ _ closedHolds leaving w inside)
  have stands : ScopeStands left (state.startReserved occurrence sourceType).2.scope := by
    obtain ⟨entry, inside, same⟩ := phases.housed _ state occurrence holds.1 member
    refine ⟨entry, ?_, same.trans begunScope.symm⟩
    rw [leftFrame.scopes, closedFrame.scopes, reservedScopes]
    exact inside
  obtain ⟨writtenHolds, writtenFrame⟩ := parks.contract.writeOutputs _ _ _ _ _ _ leftHolds stands writing
  have writtenUnparked : ∀ w ∈ written.slots.parked, w.occurrence ≠ id := fun w inside =>
    leftUnparked w (parks.writeOutputs _ _ _ _ _ _ leftHolds writing w inside)
  have identity : (state.startReserved occurrence sourceType).2.id = id := begunId.trans named
  have free : ∀ (frame : State), (∀ item ∈ itemList frame.openItems, item ∈ itemList left.openItems) →
      ∀ item ∈ itemList frame.openItems, item.id.occurrence ≠ (state.startReserved occurrence sourceType).2.id ∧
        item.attachedTo ≠ some (state.startReserved occurrence sourceType).2.id := fun frame within item member => by
    rw [identity]
    have inLeft := within item member
    exact ⟨closedFree item (leftFrame.items item inLeft), identity ▸ detached item inLeft⟩
  have inWritten := writtenFrame.begun _ (leftFrame.begun _ inClosed begunFlag) begunFlag
  have toWritten : ∀ (later : State), (Laws.State.Keyed.Sub later.slots.instances written.slots.instances) →
      (∀ entry ∈ later.scopes, entry ∈ written.scopes) →
      Laws.Flow.LeavesFrom (ParkedInv ctx.program) ctx.program later (state.startReserved occurrence sourceType).2 selected :=
    fun later instances scopes => ((source occurrence member named).chosen
      (by rw [← begunElement]; exact parks.contract.select _ _ _ _ _ choosing)).shrink
      (by
        have := closedFrame.instances.trans (leftFrame.instances.trans (writtenFrame.instances.trans instances))
        rwa [reservedInstances] at this)
      (fun entry inside => by
        have := scopes entry inside
        rwa [writtenFrame.scopes, leftFrame.scopes, closedFrame.scopes, reservedScopes] at this)
      begunId begunElement begunScope
  cases finishes with
  | raised continuing =>
    obtain ⟨removedFormed, removedStands⟩ := pipeline.removeOccurrence _ ctx.positionLe written _ writtenHolds.1 inWritten
      (free written writtenFrame.items)
    rw [identity] at removedFormed removedStands
    obtain ⟨entry, inside, named⟩ := removedStands
    obtain ⟨removedScopes, removedInstances⟩ := facts.removeOccurrence written ctx.positionLe id
    obtain ⟨endedScopes, endedInstances⟩ := facts.recordEnd (written.removeOccurrence ctx.positionLe id) (written.keyOf
      (state.startReserved occurrence sourceType).2) .cancelled
    have removedSound := removeOccurrence_parkedSound (le := ctx.positionLe) writtenHolds.1 writtenHolds.2 writtenUnparked
    exact continueAfter_keeps parks.contract
      ⟨pipeline.recordEnd _ _ _ _ removedFormed, recordEnd_parkedSound removedSound _ _⟩
      ⟨entry, endedScopes.symm ▸ inside, named⟩
      (toWritten _ (fun k v found => removedInstances k v (endedInstances ▸ found))
        (fun entry member => removedScopes entry (endedScopes ▸ member))) continuing
  | @left _ _ retained _ _ retaining continuing =>
    obtain ⟨retainedHolds, retainedFrame⟩ := parks.contract.completed _ _ _ _ writtenHolds inWritten retaining
    have retainedUnparked : ∀ w ∈ retained.slots.parked, w.occurrence ≠ id := fun w inside =>
      writtenUnparked w (parks.completed _ _ _ _ writtenHolds retaining w inside)
    obtain ⟨removedFormed, removedStands⟩ := pipeline.removeOccurrence _ ctx.positionLe _ _ retainedHolds.1
      (retainedFrame.begun _ inWritten begunFlag)
      (free _ fun item member => writtenFrame.items item (retainedFrame.items item member))
    rw [identity] at removedFormed removedStands
    obtain ⟨removedScopes, removedInstances⟩ := facts.removeOccurrence _ ctx.positionLe id
    have removedSound := removeOccurrence_parkedSound (le := ctx.positionLe) retainedHolds.1 retainedHolds.2
      retainedUnparked
    have continued := continueAfter_keeps parks.contract ⟨removedFormed, removedSound⟩ removedStands
      (toWritten _ (retainedFrame.instances.trans removedInstances)
        (fun entry member => retainedFrame.scopes ▸ removedScopes entry member)) continuing
    exact ⟨pipeline.recordEnd _ _ _ _ continued.1, recordEnd_parkedSound continued.2 _ _⟩

/-! ## The closure -/

/-- **A closure keeps the pair** (`Step.settle`): from the obligations of the hooks (`ParkedHooks`) and the phases of
`WellFormed`, by the walk of `settle_carries`. -/
theorem settle_parked {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (parks : ParkedHooks hooks hookWrites) (phases : Phases WellFormed)
    (pipeline : PipelinePhases WellFormed) (facts : StateFacts) (framing : Framing hooks hookWrites WellFormed) {ctx : Ctx}
    {fuel work : Nat} {log : RunLog} {round : List SlotKey} {state : State} {after : State × RunLog} (holds : ParkedInv ctx.program state)
    (between : Between state) (ran : settle hooks ctx fuel work log round state = .ok after) :
    ParkedInv ctx.program after.1 ∧ Between after.1 :=
  settle_carries parks.contract (phases_parked phases).toClosurePhases facts
    (complete_parkedSound parks phases.toBodyPhases pipeline facts) framing (fun _ _ held => held.1) fuel work log round state
    after holds between ran

/-! ## The offer of a parked arrival -/

/-- **Under the pair, `Step.offerParked` of a parked arrival takes neither `parked-without-gateway` arm**: its flow leads
to a gateway (`WellFormed.parkedGateway`) and its record stands (`RecordStands`), so it fails only as its offer unit's
keying or the gateway's hook does. -/
theorem offerParked_parkedSound {program : Program} {s : State} (formed : WellFormed program s) (stands : RecordStands s)
    {w : Parked} (parked : w ∈ s.slots.parked) {hooks : Hooks} {ctx : Ctx} (same : ctx.program = program)
    {failure : Failure} (stopped : offerParked hooks ctx s w [w] = .error failure) :
    ∃ header payload occurrence, s.occurrence? w.occurrence = some occurrence ∧
      ((UnitKey.offerUnit? occurrence.id (offerRound s occurrence.id) = none ∧
          failure = .semanticFailure .invariant "offer-unit-unkeyed") ∨
        ∃ unit, UnitKey.offerUnit? occurrence.id (offerRound s occurrence.id) = some unit ∧
          hooks.arriveGateway ctx header payload occurrence { s with issuing := unit, issueNext := 0 } = .error failure) := by
  obtain ⟨_, header, payload, lookups⟩ := formed.parkedGateway parked
  obtain ⟨target, gateway, _⟩ := lookups
  obtain ⟨o, present, named⟩ := stands w parked
  have found : s.occurrence? w.occurrence = some o := named ▸ occurrence?_of_mem formed.distinct.occurrencesKeyed present
  exact ⟨header, payload, o, found, offerParked_failed (same ▸ target) gateway found stopped⟩

end Kernel.Laws.Step
