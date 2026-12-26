module

public import Kernel.Laws.Step.Keeps
public import Kernel.Laws.Step.Interrupt
public import Kernel.Laws.State.Attached

/-! # Laws of the step function: a parked arrival's record stands across the closure (DC23)

`Laws.State.ParkedSound` beside `WellFormed` (`ParkedInv`) across `Step`'s own phases (`phases_parked`), the completion
pipeline (`complete_parkedSound`) and so a whole closure (`settle_parked`), from what the hooks must keep
(`ParkedHooks`). Removing a record keeps the record-stands form only for an occurrence no arrival is parked as, which
the phases read from where the removal's occurrence comes from: a cancellation taken off a queue that kept the pair
(`cancel_parkedSound`), and a completion taken off one, or the fresh key of a reservation (`completion_unparked`).
Under the pair, `Step.offerParked` of a parked arrival takes neither `parked-without-gateway` arm
(`offerParked_parkedSound`). The lift to `Step.step` is `Kernel.Proofs.State.step_keeps` with these, in the lane that
composes the registered hooks, which already lies in every feature's rebuild cone (guard 15); `ParkedHooks` is false of
those hooks as stated.
Nothing executable imports this module; it reads no hook body.
-/

@[expose] public section

/-! ## A parked arrival's record stands (DC23)

DC23's record-stands form: every parked arrival's occurrence record stands, the form L1 of settle agreement reads so
that `Step.offerParked` finds the record it offers (its third `parked-without-gateway` arm; the other two are
`WellFormed.parkedGateway`'s). It is stated apart from `WellFormed`, beside its conditional `ParkedArrived`, together
with what the removal of a record needs and no `WellFormed` clause gives: no queued completion or cancellation names a
parked arrival (`ParkedUncompleted`). One law per writer family of the state operations: the frame, parking and
unparking, disarming, clearing and leaving a scope occurrence, removing a record, withdrawing and cancelling an
occurrence, beginning a request (the re-key of DC26 included), reserving, starting a reservation and queueing a signal.
The commit's renaming is proved with the closure, below.
-/

namespace Kernel.Laws.State

variable {program : Program} {le : Issue → Issue → Bool}

/-- **DC23's record-stands form**: every parked arrival's occurrence record stands. -/
def RecordStands (s : State) : Prop :=
  ∀ waiting ∈ s.slots.parked, ∃ occurrence ∈ s.occurrences, occurrence.id = waiting.occurrence

/-- No queued signal completes or cancels a parked arrival's occurrence: what removing a record needs to keep
`RecordStands`, since the completion pipeline and a cancellation remove the record of the occurrence they run on. -/
def ParkedUncompleted (s : State) : Prop :=
  ∀ waiting ∈ s.slots.parked, (∀ leave writes rule, Signal.complete waiting.occurrence leave writes rule ∉ allSignals s) ∧
    Signal.cancel waiting.occurrence ∉ allSignals s

/-- The two together: the invariant that `Laws.Step.Parked` carries beside `WellFormed`. -/
structure ParkedSound (s : State) : Prop where
  stands : RecordStands s
  uncompleted : ParkedUncompleted s

/-! ## The frame -/

/-- A change that parks nothing new, queues no signal, and keeps the record of each arrival still parked keeps both. -/
theorem ParkedSound.frame {s t : State} (sound : ParkedSound s) (parked : ∀ w ∈ t.slots.parked, w ∈ s.slots.parked)
    (signals : ∀ x ∈ allSignals t, x ∈ allSignals s)
    (kept : ∀ w ∈ t.slots.parked, ∀ o ∈ s.occurrences, o.id = w.occurrence → ∃ o' ∈ t.occurrences, o'.id = w.occurrence) :
    ParkedSound t where
  stands w member :=
    let ⟨o, present, named⟩ := sound.stands w (parked w member)
    kept w member o present named
  uncompleted w member :=
    let ⟨done, gone⟩ := sound.uncompleted w (parked w member)
    ⟨fun leave writes rule inside => done leave writes rule (signals _ inside), fun inside => gone (signals _ inside)⟩

/-- A change of neither the parked arrivals nor the records that queues no signal keeps both. -/
theorem ParkedSound.same {s t : State} (sound : ParkedSound s) (parked : t.slots.parkedMap = s.slots.parkedMap)
    (occurrences : t.occurrenceMap = s.occurrenceMap) (signals : ∀ x ∈ allSignals t, x ∈ allSignals s) : ParkedSound t :=
  sound.frame (fun w member => by rw [parked_eq, parked] at member; exact member) signals
    fun _ _ o present named => ⟨o, by rw [occurrences_congr occurrences]; exact present, named⟩

/-- Queueing a signal that completes and cancels no parked arrival keeps both. -/
theorem signal_parkedSound {s : State} (sound : ParkedSound s) {signal : Signal}
    (apart : ∀ w ∈ s.slots.parked, (∀ leave writes rule, signal ≠ .complete w.occurrence leave writes rule) ∧
      signal ≠ .cancel w.occurrence) : ParkedSound (s.signal signal) := by
  rw [signal_eq]
  refine ⟨fun w member => sound.stands w member, fun w member => ?_⟩
  obtain ⟨done, gone⟩ := sound.uncompleted w member
  rw [allSignals_append]
  refine ⟨fun leave writes rule inside => ?_, fun inside => ?_⟩
  · rcases List.mem_append.mp inside with old | new
    · exact done leave writes rule old
    · exact (apart w member).1 leave writes rule (List.mem_singleton.mp new).symm
  · rcases List.mem_append.mp inside with old | new
    · exact gone old
    · exact (apart w member).2 (List.mem_singleton.mp new).symm

/-! ## Parking and unparking -/

/-- **The join's park** (`State.park`): parking an arrival whose record stands, which no queued signal completes or
cancels, keeps both. -/
theorem park_parkedSound {s : State} (sound : ParkedSound s) {waiting : Parked}
    (present : ∃ o ∈ s.occurrences, o.id = waiting.occurrence)
    (unqueued : (∀ leave writes rule, Signal.complete waiting.occurrence leave writes rule ∉ allSignals s) ∧
      Signal.cancel waiting.occurrence ∉ allSignals s) : ParkedSound (s.park waiting) := by
  rw [park_eq]
  refine ⟨fun w member => ?_, fun w member => ?_⟩ <;>
  · rw [parked_eq] at member
    rcases mem_parkedList_insert.mp member with rfl | ⟨old, _⟩
    · first | exact present | exact unqueued
    · first | exact sound.stands w old | exact sound.uncompleted w old

/-- **The join's unpark** (`State.unpark`): taking arrivals off keeps both. -/
theorem unpark_parkedSound {s : State} (sound : ParkedSound s) (consumed : List Parked) :
    ParkedSound (s.unpark consumed) := by
  rw [unpark_eq]
  exact sound.frame (fun w member => by rw [parked_eq] at member ⊢; exact mem_parkedList_unconsumed member)
    (fun _ inside => inside) fun _ _ o present named => ⟨o, present, named⟩

/-! ## Disarming and withdrawing -/

/-- Disarming (`State.disarm`) drops only unbegun reservations, and a parked arrival's record is begun
(`SlotsSettled.parked`). -/
theorem disarm_parkedSound {s : State} (sound : ParkedSound s) (settled : SlotsSettled s) (host : OccurrenceId) :
    ParkedSound (s.disarm host) := by
  have shape := disarm_def s host
  refine sound.frame (fun w member => by rw [shape] at member; exact member)
    (fun x inside => by rw [shape] at inside; exact inside) fun w member o present named => ?_
  have old : w ∈ s.slots.parked := by rw [shape] at member; exact member
  exact ⟨o, disarm_keeps_begun s host present ((settled.parked w old).2.1 o present named), named⟩

/-- Withdrawing an occurrence's items (`State.withdrawOccurrence`) queues no signal, keeps the slots and drops no begun
record. -/
theorem withdrawOccurrence_parked (s : State) (id : OccurrenceId) :
    allSignals (s.withdrawOccurrence id) = allSignals s ∧ (s.withdrawOccurrence id).slots = s.slots ∧
      ∀ o ∈ s.occurrences, o.begun = true → o ∈ (s.withdrawOccurrence id).occurrences := by
  have kept := withdrawAll_kept (s.ownedBy id) ((s.closeOwnItems id).disarm id)
  have closed : (s.closeOwnItems id).occurrenceMap = s.occurrenceMap := by rw [closeOwnItems_def]
  refine ⟨?_, (withdrawOccurrence_kept s id).2.2, fun o member begun => ?_⟩
  · rw [withdrawOccurrence_def]
    simp only [allSignals, kept.batchSignals, kept.queuedSignals]
    rw [disarm_def, closeOwnItems_def]
  · rw [withdrawOccurrence_def, occurrences_congr kept.occurrenceMap]
    exact disarm_keeps_begun _ id (by rw [occurrences_congr closed]; exact member) begun

/-! ## Clearing and leaving a scope occurrence -/

/-- **Removal by range** (`State.clearInside`): a cleared arrival goes with its scope occurrence's key range, and a
record that goes lies within the cleared scope occurrence, which its key leads with. -/
theorem clearInside_parkedSound {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    (present : scope ∈ scopeIds s) (keep : List OccurrenceId) (sound : ParkedSound s) :
    ParkedSound (s.clearInside le scope keep) :=
  have cleared := clearInside_cleared (le := le) formed present keep
  sound.frame cleared.slots.parked (fun _ inside => cleared.signals ▸ inside) fun w member o present named =>
    ⟨o, (cleared.occurrences o).mpr ⟨present, .inl (by
      rw [← formed.owned.occurrenceKeys o present, named]; exact cleared.parkedOutside w member)⟩, named⟩

/-- Leaving a scope occurrence (`State.leaveScope`), as clearing it. -/
theorem leaveScope_parkedSound {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    (present : scope ∈ scopeIds s) (sound : ParkedSound s) : ParkedSound (s.leaveScope le scope) :=
  have left := leaveScope_left (le := le) formed present
  sound.frame left.slots.parked (fun _ inside => left.signals ▸ inside) fun w member o present named =>
    ⟨o, (left.occurrences o).mpr ⟨present, by
      rw [← formed.owned.occurrenceKeys o present, named]; exact left.parkedOutside w member⟩, named⟩

/-- An instance end (`Step.endInstance`): the instance root cleared, its status and failure recorded. -/
theorem clearRoot_parkedSound {s : State} (formed : WellFormed program s) (sound : ParkedSound s)
    (status : InstanceStatus) (failure : Option InstanceFailure) :
    ParkedSound { s.clearInside le State.root with status, failure } :=
  (clearInside_parkedSound formed formed.rooted.1 [] sound).same rfl rfl fun _ inside => inside

/-! ## Removing a record -/

/-- **Removing a record** (`State.withoutRecord`) of an occurrence no arrival is parked as. -/
theorem withoutRecord_parkedSound {s : State} (keyed : OccurrencesKeyed s.occurrenceMap) (sound : ParkedSound s)
    {id : OccurrenceId} (unparked : ∀ w ∈ s.slots.parked, w.occurrence ≠ id) : ParkedSound (s.withoutRecord id) := by
  have shape := withoutRecord_eq s id
  refine sound.frame (fun w member => by rw [shape] at member; exact member)
    (fun x inside => by rw [shape] at inside; exact inside) fun w member o present named => ?_
  have old : w ∈ s.slots.parked := by rw [shape] at member; exact member
  refine ⟨o, ?_, named⟩
  rw [withoutRecord_occurrences keyed]
  exact List.mem_filter.mpr ⟨present, by rw [named]; simpa using unparked w old⟩

/-- **Removing an occurrence** (`State.removeOccurrence`) no arrival is parked as: leaving the scope occurrences it
owns, then dropping its record. -/
theorem removeOccurrence_parkedSound {s : State} (formed : WellFormed program s) (sound : ParkedSound s)
    {id : OccurrenceId} (unparked : ∀ w ∈ s.slots.parked, w.occurrence ≠ id) :
    ParkedSound (s.removeOccurrence le id) :=
  (removeOccurrence_kept (le := le) (P := fun t => ParkedSound t ∧ ∀ w ∈ t.slots.parked, w.occurrence ≠ id) formed
    (fun t entry formed member _ kept =>
      have present : entry.id ∈ scopeIds t := List.mem_map.mpr ⟨entry, member, rfl⟩
      ⟨leaveScope_parkedSound formed present kept.1,
        fun w inside => kept.2 w ((leaveScope_left (le := le) formed present).slots.parked w inside)⟩)
    (fun _ _ aligned kept => by
      obtain ⟨_, _, rfl⟩ := aligned
      exact ⟨kept.1.same rfl rfl fun _ inside => inside, kept.2⟩)
    (fun t keyed _ kept => ⟨withoutRecord_parkedSound keyed kept.1 kept.2,
      fun w inside => kept.2 w (by rw [withoutRecord_eq] at inside; exact inside)⟩)
    ⟨sound, unparked⟩).1

/-- **Cancelling an occurrence** (`State.cancelOccurrence`) no arrival is parked as: its items withdrawn, then its
record removed and its end journalled. -/
theorem cancelOccurrence_parkedSound {s : State} (formed : WellFormed program s) (sound : ParkedSound s)
    {id : OccurrenceId} (unparked : ∀ w ∈ s.slots.parked, w.occurrence ≠ id) :
    ParkedSound (s.cancelOccurrence le id) := by
  cases found : s.occurrence? id with
  | none => rw [cancelOccurrence_absent found]; exact sound
  | some occurrence =>
    obtain ⟨ended, cancelled, cancels⟩ := cancelOccurrence_some (le := le) found
    rw [cancels]
    have closed := closeOwnItems_wellFormed formed id
    have withdrawn := (withdrawAll (((s.closeOwnItems id).disarm id).scopes.filter (·.occurrence == some id)) _
      (disarm_wellFormed closed id)).1
    rw [← withdrawOccurrence_eq formed.owners] at withdrawn
    obtain ⟨signals, slots, begunKept⟩ := withdrawOccurrence_parked s id
    have old : ∀ w ∈ (s.withdrawOccurrence id).slots.parked, w ∈ s.slots.parked := fun w member => by
      rw [slots] at member; exact member
    have kept : ParkedSound (s.withdrawOccurrence id) :=
      sound.frame old (fun _ inside => signals ▸ inside) fun w member o present named =>
        ⟨o, begunKept o present ((formed.settled.parked w (old w member)).2.1 o present named), named⟩
    exact (removeOccurrence_parkedSound withdrawn kept fun w member => unparked w (old w member)).same rfl rfl
      fun _ inside => inside

/-! ## Records put -/

/-- **Beginning a request** (`State.beginOccurrence`) whose named reservation no arrival is parked as: the begun
occurrence replaces the record under its identity, and a reservation it re-keys (DC26) is the named one. -/
theorem begin_parkedSound {s : State} (keyed : OccurrencesKeyed s.occurrenceMap) (sound : ParkedSound s)
    {request : BeginRequest} (unparked : ∀ w ∈ s.slots.parked, request.reserved ≠ some w.occurrence)
    (role : ActivationRole) (sourceType : String) : ParkedSound (s.beginOccurrence request role sourceType).1 := by
  have begins := beginOccurrence_begins (state := s) request (fun _ => keyed) role sourceType
  refine sound.frame (fun w member => begins.slots ▸ member) (fun _ inside => begins.signals ▸ inside)
    fun w member o present named => ?_
  by_cases same : o.id = (s.beginOccurrence request role sourceType).2.id
  · exact ⟨_, begins.begun_mem, same ▸ named⟩
  refine ⟨o, ?_, named⟩
  rw [occurrences_eq, begins.occurrenceMap]
  refine mem_occurrenceList_insert_of (occurrencesKeyed_filter keyed _) (mem_occurrenceList_filter_val.mpr ⟨present, ?_⟩)
    same
  have apart := unparked w (begins.slots ▸ member)
  rw [← named] at apart
  simp [apart]

/-- **A reservation** (`State.reserve`) adds a record and touches neither the slots nor the queues. -/
theorem reserve_parkedSound {s : State} (sound : ParkedSound s) (element : ElementId) (scope : ScopeOccurrenceId) :
    ParkedSound (s.reserve element scope).1 :=
  have reserves := reserve_reserves s element scope
  sound.frame (fun _ member => reserve_slots s element scope ▸ member) (fun _ inside => reserves.signals ▸ inside)
    fun _ _ o present named => ⟨o, reserves.mem_of present, named⟩

/-- **Starting a reservation** (`State.startReserved`) puts it, begun, under its identity. -/
theorem startReserved_parkedSound {s : State} (keyed : OccurrencesKeyed s.occurrenceMap) (sound : ParkedSound s)
    {occurrence : Occurrence} (member : occurrence ∈ s.occurrences) (sourceType : String) :
    ParkedSound (s.startReserved occurrence sourceType).1 := by
  have facts := startReserved_facts (state := s) sourceType member
  have started := facts.1
  have startedId := facts.2.2.1
  have slots := facts.2.2.2.2.2.2
  cases unbegun : occurrence.begun
  · obtain ⟨draft, made⟩ := startReserved_placed s occurrence sourceType unbegun
    refine sound.frame (fun _ inside => slots ▸ inside) (fun _ inside => by rw [made] at inside; exact inside)
      fun w _ o present named => ?_
    by_cases same : o.id = occurrence.id
    · exact ⟨_, started, startedId.trans (same ▸ named)⟩
    refine ⟨o, ?_, named⟩
    rw [made, occurrences_eq]
    exact mem_occurrenceList_insert_of keyed present same
  · rw [startReserved_begun s sourceType unbegun]; exact sound

/-- Closing an occurrence's own items (`State.closeOwnItems`) touches neither the records, the slots nor the queues. -/
theorem closeOwnItems_parkedSound {s : State} (sound : ParkedSound s) (id : OccurrenceId) :
    ParkedSound (s.closeOwnItems id) := by
  rw [closeOwnItems_def]; exact sound.same rfl rfl fun _ inside => inside

/-- Journalling an end (`State.recordEnd`) touches neither the records, the slots nor the queues. -/
theorem recordEnd_parkedSound {s : State} (sound : ParkedSound s) (key : OccurrenceKey) (terminal : Terminal) :
    ParkedSound (s.recordEnd key terminal) := by
  rw [recordEnd_eq]; exact sound.same rfl rfl fun _ inside => inside

/-- An input's reset of the journal, the drafts and the outboxes (`Step.step`) touches neither the records, the slots nor
the queues. -/
theorem reset_parkedSound {s : State} (sound : ParkedSound s) :
    ParkedSound { s with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := s.nextOrder } :=
  sound.same rfl rfl fun _ inside => inside

/-- A start's fresh instance parks nothing. -/
theorem initial_parkedSound (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    ParkedSound (State.initial instanceId variables businessKey) where
  stands w member := by simp [initial_eq, parked_eq] at member
  uncompleted w member := by simp [initial_eq, parked_eq] at member

end Kernel.Laws.State

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

/-- `WellFormed` with DC23's record-stands pair beside it. -/
def ParkedInv (program : Program) (s : State) : Prop := WellFormed program s ∧ ParkedSound s

/-- **What the hooks must keep of `ParkedInv`**, one obligation per `Hooks` field, never per mechanism pair (KD7): the
hook contract of the pair, and of the three hooks the completion pipeline runs between starting the completing
occurrence and removing its record, that they park nothing, so that occurrence stays unparked until its record goes.
Apart from `HookContract`, so the registered hooks' contract of `WellFormed` stands unchanged. It is
false of the registered hooks: `HookContract.arriveLink` and `arriveStart` accept a parked join arrival, which the hooks
complete (docs/kernel/k5b/PILOT-FINDINGS-LEDGER.md, PF5). The join's park (`Hooks.arriveGateway`) is where the substance lies: it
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
  · obtain ⟨holds, stands, made, ⟨named, -⟩⟩ := reserved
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
  holdWrites _ _ id writes holds :=
    ⟨phases.holdWrites _ _ id writes holds.1, by rw [holdWrites_eq]; exact holds.2.same rfl rfl fun _ inside => inside⟩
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
      (let ⟨leave, writes, rule, rest⟩ := popped; ⟨leave, writes, rule, rest.imp fun _ queued => queued.imp fun _ held => held.1⟩)
    ⟨⟨reserved.1, reserve_parkedSound holds.2 element scope⟩, reserved.2⟩
  cancel _ _ _ _ holds popped := cancel_parkedSound holds popped
  interrupt _ _ _ _ holds stands := interruptInside_jobs holds.1 holds.2 stands
    (disarm_parkedSound holds.2 holds.1.settled) (fun _ formed present _ sound => clearInside_parkedSound formed present _ sound)
    (fun _ _ sound => sound.same rfl rfl fun _ inside => inside) fun _ _ sound => sound.same rfl rfl fun _ inside => inside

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
  intro ctx id leave writes rule offers state after holds free unstaged source origin ran
  have unparked := completion_unparked origin
  obtain ⟨occurrence, sourceType, caught, rest₀⟩ := complete_ok ran
  obtain ⟨cut, found, _, rest₀⟩ := rest₀
  obtain ⟨catching, steps⟩ := rest₀
  obtain ⟨member, named⟩ := facts.found _ _ _ found
  obtain ⟨begunMember, begunFlag, begunId, reservation⟩ := facts.startReserved state occurrence sourceType member
  obtain ⟨begunScope, reservedScopes, begunElement, reservedInstances⟩ := reservation
  have closedSlots : ((state.startReserved occurrence sourceType).1.closeOwnItems id).slots = state.slots := by
    rw [closeOwnItems_def]; exact (startReserved_facts sourceType member).2.2.2.2.2.2
  have closedHolds : ParkedInv ctx.program ((state.startReserved occurrence sourceType).1.closeOwnItems id) := by
    rw [← named]
    exact ⟨pipeline.startReserved _ state occurrence sourceType holds.1 member ⟨named ▸ free, unstaged occurrence member named⟩
        (named ▸ origin.mono fun _ held => held.1),
      closeOwnItems_parkedSound (startReserved_parkedSound holds.1.distinct.occurrencesKeyed holds.2 member sourceType) _⟩
  obtain ⟨closedFrame, closedFree⟩ := facts.closeOwnItems (state.startReserved occurrence sourceType).1 id
    (startReserved_openItems state occurrence sourceType ▸ phases.keyed _ _ holds.1)
  have inClosed := closedFrame.begun _ begunMember begunFlag
  obtain ⟨caughtHolds, caughtFrame, caughtHung⟩ : ParkedInv ctx.program caught ∧
      BeginFrame ((state.startReserved occurrence sourceType).1.closeOwnItems id) caught ∧
      Hung ((state.startReserved occurrence sourceType).1.closeOwnItems id) caught := by
    rcases offerCaught_ok catching with ⟨-, rfl, -⟩ | evaluated
    · exact ⟨closedHolds, .refl _, fun item inside => ⟨item, inside, rfl, rfl⟩⟩
    · exact (fun ⟨kept, frame, hung, _⟩ => ⟨kept, frame, hung⟩)
        (parks.contract.evaluateBegun _ _ _ _ _ _ _ _ closedHolds evaluated)
  rcases steps with ⟨-, rfl⟩ | ⟨begun, left, selected, rest⟩
  · exact caughtHolds
  obtain ⟨leaving, made, choosing, heard⟩ := rest
  subst made
  have inCaught := caughtFrame.occurrences _ inClosed
  obtain ⟨leftHolds, leftFrame, detached⟩ := parks.contract.leave _ _ _ _ caughtHolds inCaught leaving
  have begunLeft := leftFrame.begun _ inCaught begunFlag
  rcases heard with out | ⟨offered, heard⟩
  · exact listensOut_keeps parks.contract (fun _ _ count held =>
      ⟨phases.offered _ _ count held.1, held.2.same rfl rfl fun _ inside => inside⟩) leftHolds begunLeft begunFlag out
  obtain ⟨_, written, through, heard⟩ := heard
  obtain ⟨_, writing, finishes⟩ := heard
  obtain ⟨offeredHolds, offeredFrame, hung⟩ := listensThrough_keeps parks.contract (fun _ _ count held =>
      ⟨phases.offered _ _ count held.1, held.2.same rfl rfl fun _ inside => inside⟩) leftHolds begunLeft begunFlag through
  have leftUnparked : ∀ w ∈ left.slots.parked, w.occurrence ≠ id := fun w inside =>
    unparked w (closedSlots ▸ caughtFrame.slots ▸ parks.leave _ _ _ _ caughtHolds leaving w inside)
  have stands : ScopeStands offered (state.startReserved occurrence sourceType).2.scope := by
    obtain ⟨entry, inside, same⟩ := phases.housed _ state occurrence holds.1 member
    refine ⟨entry, ?_, same.trans begunScope.symm⟩
    rw [offeredFrame.scopes, leftFrame.scopes, caughtFrame.scopes, closedFrame.scopes, reservedScopes]
    exact inside
  have offeredUnparked : ∀ w ∈ offered.slots.parked, w.occurrence ≠ id := fun w inside =>
    leftUnparked w (offeredFrame.slots ▸ inside)
  obtain ⟨writtenHolds, writtenFrame⟩ := parks.contract.writeOutputs _ _ _ _ _ _ offeredHolds stands writing
  have writtenUnparked : ∀ w ∈ written.slots.parked, w.occurrence ≠ id := fun w inside =>
    offeredUnparked w (parks.writeOutputs _ _ _ _ _ _ offeredHolds writing w inside)
  have identity : (state.startReserved occurrence sourceType).2.id = id := begunId.trans named
  have free : ∀ (frame : State), (∀ item ∈ itemList frame.openItems, item ∈ itemList offered.openItems) →
      ∀ item ∈ itemList frame.openItems, item.id.occurrence ≠ (state.startReserved occurrence sourceType).2.id ∧
        item.attachedTo ≠ some (state.startReserved occurrence sourceType).2.id := fun frame within item member => by
    rw [identity]
    obtain ⟨old, inLeft, same, on⟩ := hung item (within item member)
    rw [← same, ← on]
    obtain ⟨older, inClosed, same', -⟩ := caughtHung old (leftFrame.items old inLeft)
    exact ⟨by rw [← same']; exact closedFree older inClosed, identity ▸ detached old inLeft⟩
  have inWritten := writtenFrame.begun _ (offeredFrame.occurrences _ begunLeft) begunFlag
  have toWritten : ∀ (later : State), (Laws.State.Keyed.Sub later.slots.instances written.slots.instances) →
      (∀ entry ∈ later.scopes, entry ∈ written.scopes) →
      Laws.Flow.LeavesFrom (ParkedInv ctx.program) ctx.program later (state.startReserved occurrence sourceType).2 selected :=
    fun later instances scopes => ((source occurrence member named).chosen
      (by rw [← begunElement]; exact parks.contract.select _ _ _ _ _ choosing)).shrink
      (by
        have := closedFrame.instances.trans ((caughtFrame.slots ▸ leftFrame.instances).trans
          ((offeredFrame.slots ▸ writtenFrame.instances).trans instances))
        rwa [reservedInstances] at this)
      (fun entry inside => by
        have := scopes entry inside
        rwa [writtenFrame.scopes, offeredFrame.scopes, leftFrame.scopes, caughtFrame.scopes, closedFrame.scopes,
          reservedScopes] at this)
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
    exact continueAfter_keeps parks.contract (fun _ _ count held =>
        ⟨phases.offered _ _ count held.1, held.2.same rfl rfl fun _ inside => inside⟩)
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
    have continued := continueAfter_keeps parks.contract (fun _ _ count held =>
        ⟨phases.offered _ _ count held.1, held.2.same rfl rfl fun _ inside => inside⟩) ⟨removedFormed, removedSound⟩ removedStands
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
