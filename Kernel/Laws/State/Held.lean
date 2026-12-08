module

public import Kernel.Laws.State.Bodied

/-! # A held occurrence is begun (K5a's held-record creation law)

`HeldBegun`: every occurrence standing under the key of a held entry (`FeatureSlots.held`) is begun. So a reservation,
whose record is unbegun, is never held, and a begin takes a key no held entry has (`begin_unheld`): a reservation's by
this form, a fresh one because every held key was issued (`WellFormed`'s `RenameCovered.held`). That is the absence fact
under which the one writer of a held entry, `State.hold` in an arrival hook, adds exactly one entry
(`Laws.State.putHeld_size`). It is stated apart from `WellFormed`, whose clause on held entries places them by key and
issue only, never by whether the record is begun.

One law per writer family of the state operations; a held entry's writer runs only in a hook, where the hook contract
of `Laws.Step.Held` asks for it, and the commit's renaming is `Laws.Step.Held`'s.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {program : Program} {le : Issue → Issue → Bool}

/-- **The held-record creation law's invariant**: an occurrence standing under a held entry's key is begun. -/
def HeldBegun (s : State) : Prop :=
  ∀ entry ∈ s.slots.held, ∀ occurrence ∈ s.occurrences, occurrence.id = entry.occurrence → occurrence.begun = true

/-- **The absence fact of a begin**: `State.beginOccurrence` of a request whose reservation, if any, stands unbegun, in a
scope occurrence that stands, begins an occurrence no held entry names: a reservation is unbegun, so unheld under
`HeldBegun`, and a fresh key was never issued, while every held key was. -/
theorem begin_unheld {s : State} (formed : WellFormed program s) (held : HeldBegun s) {request : BeginRequest}
    (role : ActivationRole) (sourceType : String) (stands : request.scope ∈ standingKeys s)
    (unbegun : ∀ id, request.reserved = some id → ∀ occurrence ∈ s.occurrences, occurrence.id = id →
      occurrence.begun = false) :
    (s.beginOccurrence request role sourceType).1.slots.heldMap[(s.beginOccurrence request role sourceType).2.id]? =
      none := by
  have begins := beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
  rw [begins.slots]
  cases found : s.slots.heldMap[(s.beginOccurrence request role sourceType).2.id]? with
  | none => rfl
  | some scope =>
    exfalso
    have issued := (formed.covered.held _ scope found).2.2
    rcases begins.source with ⟨reserved, facts⟩ | ⟨_, rekeyed⟩ | fresh
    · have entry : ({ occurrence := (s.beginOccurrence request role sourceType).2.id, scope } : Held) ∈ s.slots.held :=
        mem_heldList.mpr found
      have begun := held _ entry reserved facts.member facts.id.symm
      rw [unbegun reserved.id facts.named reserved facts.member rfl] at begun
      cases begun
    · exact rekeyed.fresh formed.issuer stands issued
    · exact fresh.fresh formed.issuer stands issued

/-! ## The frame -/

/-- A change that keeps a subset of the held entries keeps the form while each occurrence it leaves is begun, or stood
before under its identity no more begun, or is held under no entry it keeps. -/
theorem HeldBegun.frame {s t : State} (held : HeldBegun s)
    (entries : ∀ entry ∈ t.slots.held, entry ∈ s.slots.held)
    (occurrences : ∀ occurrence ∈ t.occurrences, occurrence.begun = true ∨
      (∃ old ∈ s.occurrences, old.id = occurrence.id ∧ old.begun = occurrence.begun) ∨
        ∀ entry ∈ t.slots.held, entry.occurrence ≠ occurrence.id) : HeldBegun t := by
  intro entry member occurrence present named
  rcases occurrences occurrence present with begun | ⟨old, was, same, begun⟩ | unheld
  · exact begun
  · rw [← begun]
    exact held entry (entries entry member) old was (same.trans named)
  · exact absurd named (unheld entry member).symm

/-- A change that keeps a subset of the held entries and of the occurrences keeps the form. -/
theorem HeldBegun.sub {s t : State} (held : HeldBegun s) (entries : ∀ entry ∈ t.slots.held, entry ∈ s.slots.held)
    (occurrences : ∀ occurrence ∈ t.occurrences, occurrence ∈ s.occurrences) : HeldBegun t :=
  held.frame entries fun occurrence present => .inr (.inl ⟨occurrence, occurrences occurrence present, rfl, rfl⟩)

/-- A change of neither the slots nor the occurrences keeps the form. -/
theorem HeldBegun.same {s t : State} (held : HeldBegun s) (slots : t.slots = s.slots)
    (occurrences : t.occurrenceMap = s.occurrenceMap) : HeldBegun t :=
  held.sub (fun _ member => slots ▸ member) fun _ present => by
    rw [occurrences_congr occurrences] at present; exact present

/-- A held entry of a narrower slot set was held before. -/
theorem SlotsWithin.heldEntries {s t : State} (slots : SlotsWithin s t) : ∀ entry ∈ t.slots.held, entry ∈ s.slots.held :=
  fun _ member => mem_heldList.mpr (slots.held _ _ (mem_heldList.mp member))

/-! ## Clearing, leaving and removing -/

/-- **Removal by range** (`State.clearInside`) drops held entries and occurrences only. -/
theorem clearInside_heldBegun {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    (present : scope ∈ scopeIds s) (keep : List OccurrenceId) (held : HeldBegun s) :
    HeldBegun (s.clearInside le scope keep) :=
  have cleared := clearInside_cleared (le := le) formed present keep
  held.sub cleared.slots.heldEntries fun occurrence inside => ((cleared.occurrences occurrence).mp inside).1

/-- Leaving a scope occurrence (`State.leaveScope`), as clearing it. -/
theorem leaveScope_heldBegun {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    (present : scope ∈ scopeIds s) (held : HeldBegun s) : HeldBegun (s.leaveScope le scope) :=
  have left := leaveScope_left (le := le) formed present
  held.sub left.slots.heldEntries fun occurrence inside => ((left.occurrences occurrence).mp inside).1

/-- An instance end (`Step.endInstance`): the instance root cleared, its status and failure recorded. -/
theorem clearRoot_heldBegun {s : State} (formed : WellFormed program s) (held : HeldBegun s)
    (status : InstanceStatus) (failure : Option InstanceFailure) :
    HeldBegun { s.clearInside le State.root with status, failure } :=
  (clearInside_heldBegun formed formed.rooted.1 [] held).same rfl rfl

/-- **Removing an occurrence** (`State.removeOccurrence`): leaving the scope occurrences it owns, then dropping its
record. -/
theorem removeOccurrence_heldBegun {s : State} (formed : WellFormed program s) (held : HeldBegun s)
    (id : OccurrenceId) : HeldBegun (s.removeOccurrence le id) :=
  removeOccurrence_kept (le := le) (P := HeldBegun) formed
    (fun t entry formed member _ kept => leaveScope_heldBegun formed (List.mem_map.mpr ⟨entry, member, rfl⟩) kept)
    (fun _ _ aligned kept => by
      obtain ⟨_, _, made⟩ := aligned
      subst made
      exact kept.same rfl rfl)
    (fun t _ _ kept => kept.sub (fun _ member => by rw [withoutRecord_eq] at member; exact member)
      fun _ inside => (withoutRecord_occurrences_sublist t id).subset inside)
    held

/-- **Cancelling an occurrence** (`State.cancelOccurrence`): its items withdrawn, then its record removed and its end
journalled. -/
theorem cancelOccurrence_heldBegun {s : State} (formed : WellFormed program s) (held : HeldBegun s)
    (id : OccurrenceId) : HeldBegun (s.cancelOccurrence le id) := by
  cases found : s.occurrence? id with
  | none => rw [cancelOccurrence_absent found]; exact held
  | some occurrence =>
    obtain ⟨ended, cancelled, cancels⟩ := cancelOccurrence_some (le := le) found
    rw [cancels]
    have closed := closeOwnItems_wellFormed formed id
    have withdrawn := (withdrawAll (((s.closeOwnItems id).disarm id).scopes.filter (·.occurrence == some id)) _
      (disarm_wellFormed closed id)).1
    rw [← withdrawOccurrence_eq formed.owners] at withdrawn
    obtain ⟨within, -, slots⟩ := withdrawOccurrence_kept s id
    exact (removeOccurrence_heldBegun withdrawn (held.sub (fun _ member => slots ▸ member) within) id).same rfl rfl

/-! ## Records put -/

/-- **Beginning a request** (`State.beginOccurrence`): the begun occurrence is begun, the others stood before. -/
theorem begin_heldBegun {s : State} (keyed : OccurrencesKeyed s.occurrenceMap) (held : HeldBegun s)
    (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    HeldBegun (s.beginOccurrence request role sourceType).1 := by
  have begins := beginOccurrence_begins (state := s) request (fun _ => keyed) role sourceType
  refine held.frame (fun _ member => begins.slots ▸ member) fun occurrence present => ?_
  rw [occurrences_eq, begins.occurrenceMap] at present
  rcases mem_occurrenceList_insert_sub present with old | begun
  · exact .inr (.inl ⟨occurrence, (mem_occurrenceList_filter_val.mp old).1, rfl, rfl⟩)
  · exact .inl (begun ▸ begins.isBegun)

/-- **A reservation** (`State.reserve`) in a scope occurrence that stands: its key was never issued, while every held
key was. -/
theorem reserve_heldBegun {s : State} (formed : WellFormed program s) (held : HeldBegun s) (element : ElementId)
    {scope : ScopeOccurrenceId} (stands : scope ∈ standingKeys s) : HeldBegun (s.reserve element scope).1 := by
  have reserves := reserve_reserves s element scope
  have slots := reserve_slots s element scope
  refine held.frame (fun _ member => slots ▸ member) fun occurrence present => ?_
  rcases reserves.mem_occurrences present with old | made
  · exact .inr (.inl ⟨occurrence, old, rfl, rfl⟩)
  · refine .inr (.inr fun entry member same => ?_)
    apply reserves.fresh formed.issuer (by rw [reserves.placed]; exact stands)
    rw [made] at same
    rw [← same]
    exact (formed.covered.held _ _ (mem_heldList.mp (slots ▸ member))).2.2

/-- **Starting a reservation** (`State.startReserved`) puts it, begun, under its identity. -/
theorem startReserved_heldBegun {s : State} (held : HeldBegun s) {occurrence : Occurrence}
    (sourceType : String) : HeldBegun (s.startReserved occurrence sourceType).1 := by
  cases unbegun : occurrence.begun
  · have starts := startReserved_starts s sourceType unbegun
    refine held.frame (fun _ inside => starts.slots ▸ inside) fun o present => ?_
    rcases starts.mem_occurrences present with old | made
    · exact .inr (.inl ⟨o, old, rfl, rfl⟩)
    · exact .inl (by rw [made])
  · rw [startReserved_begun s sourceType unbegun]; exact held

/-- Closing an occurrence's own items (`State.closeOwnItems`) touches neither the records nor the slots. -/
theorem closeOwnItems_heldBegun {s : State} (held : HeldBegun s) (id : OccurrenceId) :
    HeldBegun (s.closeOwnItems id) := by
  rw [closeOwnItems_def]; exact held.same rfl rfl

/-- Journalling an end (`State.recordEnd`) touches neither the records nor the slots. -/
theorem recordEnd_heldBegun {s : State} (held : HeldBegun s) (key : OccurrenceKey) (terminal : Terminal) :
    HeldBegun (s.recordEnd key terminal) := by
  rw [recordEnd_eq]; exact held.same rfl rfl

/-- A start's fresh instance holds no occurrence. -/
theorem initial_heldBegun (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    HeldBegun (State.initial instanceId variables businessKey) := by
  intro entry member
  simp [initial_eq, held_eq, mem_heldList] at member

end Kernel.Laws.State
