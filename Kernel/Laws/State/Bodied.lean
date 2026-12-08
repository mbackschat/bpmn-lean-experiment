module

public import Kernel.Laws.State.RemovalKeeps

/-! # A running Multi-Instance record is keyed by a body (T84's premise 2)

`RunsBodied`: every occurrence standing under the key of a running Multi-Instance record (`FeatureSlots.multiInstances`)
is a Multi-Instance body. So an occurrence of the element role, a waiting Task's, keys no record, and
`Step.finishOf?` groups no completion of it under a body's finish: the premise `notBody` of the raise path's shape
(T84), which `Laws.Step.Waiting` reads. It is stated apart from `WellFormed`, whose `SlotsSettled.bodies` places a
record's key only as the owner of the record's scope occurrence, never by role.

It holds by freshness: a record's key was issued (`SlotsSettled.bodies`), so a reservation, whose key was never
issued, and a begin, whose occurrence no running record is keyed by
(`Laws.Step.BodyPhases.unrun`), take no record's key, and every other writer keeps the roles. One law per writer family
of the state operations; a record's writer, `Feature.MultiInstance.setRun`, runs only in a hook, where the hook contract
of `Laws.Step.Bodied` asks for it, and the commit's renaming is `Laws.Step.Bodied`'s.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {program : Program} {le : Issue → Issue → Bool}

/-- **T84's premise 2**: an occurrence standing under a running Multi-Instance record's key is a body. -/
def RunsBodied (s : State) : Prop :=
  ∀ run ∈ s.slots.multiInstances, ∀ occurrence ∈ s.occurrences, occurrence.id = run.occurrence →
    occurrence.role = .multiInstanceBody

/-- An occurrence of the element role keys no running record: its lookup finds none (`Step.finishOf?`'s read). -/
theorem runsBodied_unkeyed {s : State} (bodied : RunsBodied s) {occurrence : Occurrence}
    (present : occurrence ∈ s.occurrences) (role : occurrence.role = .element) :
    s.slots.multiInstanceMap[occurrence.id]? = none := by
  cases found : s.slots.multiInstanceMap[occurrence.id]? with
  | none => rfl
  | some record =>
    have member : record.toRun occurrence.id ∈ s.slots.multiInstances := by
      rw [multiInstances_eq, mem_multiInstanceList]
      simpa only [run_occurrence, record_run] using found
    have body := bodied _ member occurrence present (by rw [run_occurrence])
    rw [role] at body
    cases body

/-! ## The frame -/

/-- A change that keeps a subset of the records keeps the form while each occurrence it leaves either stood before
under its identity with its role, or keys no record it keeps. -/
theorem RunsBodied.frame {s t : State} (bodied : RunsBodied s)
    (runs : ∀ run ∈ t.slots.multiInstances, run ∈ s.slots.multiInstances)
    (occurrences : ∀ occurrence ∈ t.occurrences,
      (∃ old ∈ s.occurrences, old.id = occurrence.id ∧ old.role = occurrence.role) ∨
        ∀ run ∈ t.slots.multiInstances, run.occurrence ≠ occurrence.id) : RunsBodied t := by
  intro run member occurrence present named
  rcases occurrences occurrence present with ⟨old, was, same, role⟩ | unkeyed
  · rw [← role]
    exact bodied run (runs run member) old was (same.trans named)
  · exact absurd named.symm (unkeyed run member)

/-- A change that keeps a subset of the records and of the occurrences keeps the form. -/
theorem RunsBodied.sub {s t : State} (bodied : RunsBodied s)
    (runs : ∀ run ∈ t.slots.multiInstances, run ∈ s.slots.multiInstances)
    (occurrences : ∀ occurrence ∈ t.occurrences, occurrence ∈ s.occurrences) : RunsBodied t :=
  bodied.frame runs fun occurrence present => .inl ⟨occurrence, occurrences occurrence present, rfl, rfl⟩

/-- A change of neither the slots nor the occurrences keeps the form. -/
theorem RunsBodied.same {s t : State} (bodied : RunsBodied s) (slots : t.slots = s.slots)
    (occurrences : t.occurrenceMap = s.occurrenceMap) : RunsBodied t :=
  bodied.sub (fun _ member => slots ▸ member) fun _ present => by rw [occurrences_congr occurrences] at present; exact present

/-! ## Clearing, leaving and removing -/

/-- **Removal by range** (`State.clearInside`) drops records and occurrences only. -/
theorem clearInside_runsBodied {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    (present : scope ∈ scopeIds s) (keep : List OccurrenceId) (bodied : RunsBodied s) :
    RunsBodied (s.clearInside le scope keep) :=
  have cleared := clearInside_cleared (le := le) formed present keep
  bodied.sub cleared.slots.bodies fun occurrence inside => ((cleared.occurrences occurrence).mp inside).1

/-- Leaving a scope occurrence (`State.leaveScope`), as clearing it. -/
theorem leaveScope_runsBodied {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    (present : scope ∈ scopeIds s) (bodied : RunsBodied s) : RunsBodied (s.leaveScope le scope) :=
  have left := leaveScope_left (le := le) formed present
  bodied.sub left.slots.bodies fun occurrence inside => ((left.occurrences occurrence).mp inside).1

/-- An instance end (`Step.endInstance`): the instance root cleared, its status and failure recorded. -/
theorem clearRoot_runsBodied {s : State} (formed : WellFormed program s) (bodied : RunsBodied s)
    (status : InstanceStatus) (failure : Option InstanceFailure) :
    RunsBodied { s.clearInside le State.root with status, failure } :=
  (clearInside_runsBodied formed formed.rooted.1 [] bodied).same rfl rfl

/-- **Removing an occurrence** (`State.removeOccurrence`): leaving the scope occurrences it owns, then dropping its
record. -/
theorem removeOccurrence_runsBodied {s : State} (formed : WellFormed program s) (bodied : RunsBodied s)
    (id : OccurrenceId) : RunsBodied (s.removeOccurrence le id) :=
  removeOccurrence_kept (le := le) (P := RunsBodied) formed
    (fun t entry formed member _ kept => leaveScope_runsBodied formed (List.mem_map.mpr ⟨entry, member, rfl⟩) kept)
    (fun _ _ aligned kept => by
      obtain ⟨_, _, made⟩ := aligned
      subst made
      exact kept.same rfl rfl)
    (fun t _ _ kept => kept.sub (fun _ member => by rw [withoutRecord_eq] at member; exact member)
      fun _ inside => (withoutRecord_occurrences_sublist t id).subset inside)
    bodied

/-- **Cancelling an occurrence** (`State.cancelOccurrence`): its items withdrawn, then its record removed and its end
journalled. -/
theorem cancelOccurrence_runsBodied {s : State} (formed : WellFormed program s) (bodied : RunsBodied s)
    (id : OccurrenceId) : RunsBodied (s.cancelOccurrence le id) := by
  cases found : s.occurrence? id with
  | none => rw [cancelOccurrence_absent found]; exact bodied
  | some occurrence =>
    obtain ⟨ended, cancelled, cancels⟩ := cancelOccurrence_some (le := le) found
    rw [cancels]
    have closed := closeOwnItems_wellFormed formed id
    have withdrawn := (withdrawAll (((s.closeOwnItems id).disarm id).scopes.filter (·.occurrence == some id)) _
      (disarm_wellFormed closed id)).1
    rw [← withdrawOccurrence_eq formed.owners] at withdrawn
    obtain ⟨within, -, slots⟩ := withdrawOccurrence_kept s id
    exact (removeOccurrence_runsBodied withdrawn (bodied.sub (fun _ member => slots ▸ member) within) id).same rfl rfl

/-! ## Records put -/

/-- **Beginning a request** (`State.beginOccurrence`) whose begun occurrence keys no running record
(`Laws.Step.BodyPhases.unrun`): the other occurrences stood before. -/
theorem begin_runsBodied {s : State} (keyed : OccurrencesKeyed s.occurrenceMap) (bodied : RunsBodied s)
    {request : BeginRequest} {role : ActivationRole} {sourceType : String}
    (unrun : ∀ run ∈ (s.beginOccurrence request role sourceType).1.slots.multiInstances,
      run.occurrence ≠ (s.beginOccurrence request role sourceType).2.id) :
    RunsBodied (s.beginOccurrence request role sourceType).1 := by
  have begins := beginOccurrence_begins (state := s) request (fun _ => keyed) role sourceType
  refine bodied.frame (fun _ member => begins.slots ▸ member) fun occurrence present => ?_
  rw [occurrences_eq, begins.occurrenceMap] at present
  rcases mem_occurrenceList_insert_sub present with old | begun
  · exact .inl ⟨occurrence, (mem_occurrenceList_filter_val.mp old).1, rfl, rfl⟩
  · exact .inr (begun ▸ unrun)

/-- **A reservation** (`State.reserve`) in a scope occurrence that stands: its key was never issued, while every
running record's key was. -/
theorem reserve_runsBodied {s : State} (formed : WellFormed program s) (bodied : RunsBodied s) (element : ElementId)
    {scope : ScopeOccurrenceId} (stands : scope ∈ standingKeys s) : RunsBodied (s.reserve element scope).1 := by
  have reserves := reserve_reserves s element scope
  have slots := reserve_slots s element scope
  refine bodied.frame (fun _ member => slots ▸ member) fun occurrence present => ?_
  rcases reserves.mem_occurrences present with old | made
  · exact .inl ⟨occurrence, old, rfl, rfl⟩
  · refine .inr fun run member same => ?_
    apply reserves.fresh formed.issuer (by rw [reserves.placed]; exact stands)
    rw [made] at same
    rw [← same]
    exact (formed.settled.bodies run (slots ▸ member)).1

/-- **Starting a reservation** (`State.startReserved`) puts it, begun, under its identity with its role. -/
theorem startReserved_runsBodied {s : State} (bodied : RunsBodied s) {occurrence : Occurrence}
    (member : occurrence ∈ s.occurrences) (sourceType : String) : RunsBodied (s.startReserved occurrence sourceType).1 := by
  cases unbegun : occurrence.begun
  · have starts := startReserved_starts s sourceType unbegun
    refine bodied.frame (fun _ inside => starts.slots ▸ inside) fun o present => ?_
    rcases starts.mem_occurrences present with old | made
    · exact .inl ⟨o, old, rfl, rfl⟩
    · exact .inl ⟨occurrence, member, by rw [made], by rw [made]⟩
  · rw [startReserved_begun s sourceType unbegun]; exact bodied

/-- Closing an occurrence's own items (`State.closeOwnItems`) touches neither the records nor the slots. -/
theorem closeOwnItems_runsBodied {s : State} (bodied : RunsBodied s) (id : OccurrenceId) :
    RunsBodied (s.closeOwnItems id) := by
  rw [closeOwnItems_def]; exact bodied.same rfl rfl

/-- Journalling an end (`State.recordEnd`) touches neither the records nor the slots. -/
theorem recordEnd_runsBodied {s : State} (bodied : RunsBodied s) (key : OccurrenceKey) (terminal : Terminal) :
    RunsBodied (s.recordEnd key terminal) := by
  rw [recordEnd_eq]; exact bodied.same rfl rfl

/-- A start's fresh instance runs no Multi-Instance body. -/
theorem initial_runsBodied (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    RunsBodied (State.initial instanceId variables businessKey) := by
  intro run member
  simp [initial_eq] at member

end Kernel.Laws.State
