module

public import Kernel.Laws.State.RemovalKeeps
public import Kernel.Laws.State.Attached

/-! # A parked arrival's record stands (DC23)

DC23's record-stands form: every parked arrival's occurrence record stands, the form L1 of settle agreement reads so
that `Step.offerParked` finds the record it offers (its third `parked-without-gateway` arm; the other two are
`WellFormed.parkedGateway`'s). It is stated apart from `WellFormed`, beside its conditional `ParkedArrived`, together
with what the removal of a record needs and no `WellFormed` clause gives: no queued completion or cancellation names a
parked arrival (`ParkedUncompleted`). One law per writer family of the state operations: the frame, parking and
unparking, disarming, clearing and leaving a scope occurrence, removing a record, withdrawing and cancelling an
occurrence, beginning a request (the re-key of DC26 included), reserving, starting a reservation and queueing a signal.
The commit's renaming is `Laws.Step.Parked`'s, which also carries the pair across the closure.
-/

@[expose] public section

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
    ParkedSound { s with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := s.nextCompletion } :=
  sound.same rfl rfl fun _ inside => inside

/-- A start's fresh instance parks nothing. -/
theorem initial_parkedSound (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    ParkedSound (State.initial instanceId variables businessKey) where
  stands w member := by simp [initial_eq, parked_eq] at member
  uncompleted w member := by simp [initial_eq, parked_eq] at member

end Kernel.Laws.State
