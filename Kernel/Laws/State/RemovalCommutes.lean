module

public import Kernel.Laws.State.RemovalIssuer

/-! # Laws of the kernel state: removing a record commutes with leaving

Leaving a scope occurrence that holds no record `id` and removing the record commute (`leaveScope_withoutRecord`), the
step every walk that removes an occurrence and leaves the scope occurrences it owns rests on, up to the order of the
reach reports: each report adds to them without reading them (`reachReported_cons`), and the record's report is made
whether or not an arrival is parked (`State.withoutRecord`), so the two orders report the same scope occurrences, the
record's first or last. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {le : Issue → Issue → Bool}

open Kernel

/-- A report adds to the reports without reading them, so it keeps a permutation of them, a report `x` made before
it included. -/
theorem reachReported_cons {s t : State} (parked : s.slots.parkedMap = t.slots.parkedMap) {x : ScopeOccurrenceId}
    (reports : s.reporting.Perm (x :: t.reporting)) (scopes : List ScopeOccurrenceId) (ids : List OccurrenceId) :
    (s.reachReported scopes ids).Perm (x :: t.reachReported scopes ids) := by
  simp only [reachReported_def]
  rw [parked]
  split
  · exact reports
  · exact ((List.Perm.refl _).append reports).trans List.perm_middle

/-- A report keeps a permutation of the reports it adds to. -/
theorem reachReported_perm {s t : State} (parked : s.slots.parkedMap = t.slots.parkedMap)
    (reports : s.reporting.Perm t.reporting) (scopes : List ScopeOccurrenceId) (ids : List OccurrenceId) :
    (s.reachReported scopes ids).Perm (t.reachReported scopes ids) := by
  simp only [reachReported_def]
  rw [parked]
  split
  · exact reports
  · exact (List.Perm.refl _).append reports

/-- `v` is `u` with its reach reports in another order: what removing a record and leaving a scope occurrence reach in
either order (`leaveScope_withoutRecord`), alike on everything a reader other than the closure's offer queue reads. -/
def Realign (u v : State) : Prop := ∃ reports, u.reporting.Perm reports ∧ v = { u with reporting := reports }

theorem Realign.refl (u : State) : Realign u u := ⟨u.reporting, .refl _, rfl⟩

theorem Realign.symm {u v : State} (aligned : Realign u v) : Realign v u := by
  obtain ⟨r, perm, rfl⟩ := aligned
  exact ⟨u.reporting, perm.symm, rfl⟩

theorem Realign.trans {u v w : State} (first : Realign u v) (second : Realign v w) : Realign u w := by
  obtain ⟨r, perm, rfl⟩ := first
  obtain ⟨r', perm', rfl⟩ := second
  exact ⟨r', perm.trans perm', rfl⟩

theorem leaveScope_realign {u v : State} (aligned : Realign u v) (scope : ScopeOccurrenceId) :
    Realign (u.leaveScope le scope) (v.leaveScope le scope) := by
  obtain ⟨r, perm, rfl⟩ := aligned
  exact ⟨_, leaveScope_reporting_perm u scope perm, leaveScope_reports u scope r⟩

/-- Removing a record keeps two states realigned. -/
theorem withoutRecord_realign {u v : State} (aligned : Realign u v) (id : OccurrenceId) :
    Realign (State.withoutRecord u id) (State.withoutRecord v id) := by
  obtain ⟨r, perm, rfl⟩ := aligned
  refine ⟨id.scope :: r, by rw [withoutRecord_reporting]; exact perm.cons _, ?_⟩
  rw [withoutRecord_eq, withoutRecord_eq, refsErase_congr (s := u) (t := { u with reporting := r }) rfl rfl rfl]

/-- Leaving scope occurrences one after another keeps two states realigned. -/
theorem leaveAll_realign : ∀ (owned : List ScopeOccurrence) {u v : State}, Realign u v →
    Realign (owned.foldl (fun state entry => state.leaveScope le entry.id) u)
      (owned.foldl (fun state entry => state.leaveScope le entry.id) v)
  | [], _, _, aligned => aligned
  | first :: rest, _, _, aligned => leaveAll_realign rest (leaveScope_realign aligned first.id)

/-- Two reference erasures commute: an erasure removes one key whatever the others. -/
theorem refsErase_comm (s : State) (refs : RefIndex) (a b : OccurrenceId) :
    s.refsErase (s.refsErase refs a) b = s.refsErase (s.refsErase refs b) a := by
  simp only [refsErase_eq, eraseBy]
  split <;> split <;> try rfl
  exact Std.ExtTreeMap.ext_getElem? fun k => by
    simp only [Std.ExtTreeMap.getElem?_erase]
    split <;> split <;> rfl

theorem refsErase_foldl_comm (s : State) (l : List Occurrence) (refs : RefIndex) (id : OccurrenceId) :
    l.foldl (fun refs occurrence => s.refsErase refs occurrence.id) (s.refsErase refs id) =
      s.refsErase (l.foldl (fun refs occurrence => s.refsErase refs occurrence.id) refs) id := by
  induction l generalizing refs with
  | nil => rfl
  | cons first rest ih => simp only [List.foldl_cons, refsErase_comm s refs id first.id, ih]

/-- Leaving a scope occurrence that holds no record `id` erases the same references whether or not the record was
removed first, provided the leaving keeps the record's process instance. -/
theorem leaveScope_withoutRecord_refs (s : State) (id : OccurrenceId) (scope : ScopeOccurrenceId)
    (apart : ∀ occurrence ∈ s.occurrences, occurrence.id = id → occurrence.scope ∉ s.subtree le scope)
    (named : ∀ record, s.occurrenceMap[id]? = some record →
      (s.leaveScope le scope).instanceOf record.scope = s.instanceOf record.scope)
    (ready : RangeKeyed s) :
    ((State.withoutRecord s id).leaveScope le scope).refs = (State.withoutRecord (s.leaveScope le scope) id).refs := by
  have cleared := withoutRecord_clearedOccurrences (le := le) s id scope apart ready
  have others : ∀ occurrence ∈ s.clearedOccurrences le scope [], occurrence.id ≠ id := fun occurrence inside same => by
    obtain ⟨member, within, _⟩ := (mem_clearedOccurrences_iff ready scope [] occurrence).mp inside
    exact apart occurrence member same within
  have kept : (s.clearedOccurrences le scope []).any (·.id == id) = false :=
    List.any_eq_false.mpr fun o inside same => others o inside (by simpa using same)
  obtain ⟨_, clearedEq⟩ := clearInside_eq (le := le) s scope []
  have left : (s.leaveScope le scope).occurrenceMap[id]? = s.occurrenceMap[id]? := by
    rw [(leaveScope_eq (le := le) s scope).1, clearedEq]
    simp only [Std.ExtTreeMap.getElem?_filter', kept, Bool.not_false]
    cases s.occurrenceMap[id]? <;> rfl
  have atId : ∀ refs, (s.leaveScope le scope).refsErase refs id = s.refsErase refs id := fun refs => by
    rw [refsErase_eq, refsErase_eq]
    unfold eraseBy
    rw [left]
    cases found : s.occurrenceMap[id]? with
    | none => rfl
    | some record => simp only [keyOf_eq, key_congr (named record found)]
  have erased : ∀ refs, ∀ occurrence ∈ s.clearedOccurrences le scope [],
      (State.withoutRecord s id).refsErase refs occurrence.id = s.refsErase refs occurrence.id := fun refs occurrence inside => by
    have keys : (State.withoutRecord s id).keyOf = s.keyOf := funext fun o => by
      rw [keyOf_eq, keyOf_eq]
      exact key_congr (instanceOf_congr (by rw [withoutRecord_eq]) (by rw [withoutRecord_eq]) _)
    have map : (State.withoutRecord s id).occurrenceMap = s.occurrenceMap.erase id := by rw [withoutRecord_eq]
    rw [refsErase_eq, refsErase_eq, keys, map]
    unfold eraseBy
    simp only [Std.ExtTreeMap.getElem?_erase, Std.compare_eq_iff_eq, Ne.symm (others occurrence inside), ite_false]
  have folded : ∀ (l : List Occurrence), (∀ o ∈ l, o ∈ s.clearedOccurrences le scope []) → ∀ refs,
      l.foldl (fun refs occurrence => (State.withoutRecord s id).refsErase refs occurrence.id) refs =
        l.foldl (fun refs occurrence => s.refsErase refs occurrence.id) refs := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons first rest ih =>
      intro inside refs
      simp only [List.foldl_cons, erased refs first (inside first (List.mem_cons_self ..))]
      exact ih (fun o member => inside o (List.mem_cons_of_mem _ member)) _
  obtain ⟨_, clearedAfter⟩ := clearInside_eq (le := le) (State.withoutRecord s id) scope []
  rw [(leaveScope_eq (le := le) _ scope).1, withoutRecord_eq (s.leaveScope le scope), atId,
    (leaveScope_eq (le := le) s scope).1, clearedEq, clearedAfter]
  simp only
  rw [cleared, folded _ (fun _ inside => inside), withoutRecord_eq, refsErase_foldl_comm]

/-- Leaving a scope occurrence that holds no record `id` commutes with removing the record, up to the order of the reach
reports: removing the record last ends in the state removing it first ends in, with the same reports in another order. -/
theorem leaveScope_withoutRecord (s : State) (id : OccurrenceId) (scope : ScopeOccurrenceId)
    (apart : ∀ occurrence ∈ s.occurrences, occurrence.id = id → occurrence.scope ∉ s.subtree le scope)
    (named : ∀ record, s.occurrenceMap[id]? = some record →
      (s.leaveScope le scope).instanceOf record.scope = s.instanceOf record.scope)
    (ready : RangeKeyed s) :
    Realign ((State.withoutRecord s id).leaveScope le scope) (State.withoutRecord (s.leaveScope le scope) id) := by
  have keyed := ready.occurrences
  have ready' := withoutRecord_rangeKeyed ready id
  have tree : (State.withoutRecord s id).subtree le scope = s.subtree le scope :=
    subtree_congr (s := s) (t := State.withoutRecord s id) (by rw [withoutRecord_eq]) le scope
  have recorded : (State.withoutRecord s id).occurrences = s.occurrences.filter (·.id != id) :=
    withoutRecord_occurrences keyed id
  have same : ∀ keep : List OccurrenceId, ((s.occurrences.filter (·.id != id)).filter fun occurrence =>
      (s.subtree le scope).contains occurrence.scope && !keep.contains occurrence.id) =
      s.occurrences.filter fun occurrence => (s.subtree le scope).contains occurrence.scope && !keep.contains occurrence.id := by
    intro keep
    rw [List.filter_filter]
    refine List.filter_congr fun occurrence member => ?_
    by_cases named : occurrence.id = id
    · have outside := apart occurrence member named
      simp [named, outside]
    · simp [named]
  have stays : ((s.leaveScope le scope).occurrences.filter fun (other : Occurrence) => other.id == id) =
      s.occurrences.filter fun (other : Occurrence) => other.id == id := by
    rw [leaveScope_occurrences_eq, clearInside_occurrences ready, List.filter_filter]
    refine List.filter_congr fun occurrence member => ?_
    by_cases named : occurrence.id = id
    · have outside := apart occurrence member named
      simp [named, outside]
    · simp [named]
  have busy : ((State.withoutRecord s id).leaveScope le scope).busyCount =
      (State.withoutRecord (s.leaveScope le scope) id).busyCount := by
    have tokens : (State.withoutRecord s id).tokensIn = s.tokensIn ∧ (State.withoutRecord s id).batchTokens = s.batchTokens :=
      by rw [withoutRecord_eq]; exact ⟨rfl, rfl⟩
    have items : (State.withoutRecord s id).openItems = s.openItems := by rw [withoutRecord_eq]
    have slots : (State.withoutRecord s id).slots = s.slots := by rw [withoutRecord_eq]
    have index : (State.withoutRecord s id).busyCount = busyUnmark s.busyCount
        ((s.occurrences.filter fun (other : Occurrence) => other.id == id).flatMap Occurrence.busy) := by
      rw [withoutRecord_eq_filter keyed, occurrences_eq]
    have after : (State.withoutRecord (s.leaveScope le scope) id).busyCount = busyUnmark (s.leaveScope le scope).busyCount
        (((s.leaveScope le scope).occurrences.filter fun (other : Occurrence) => other.id == id).flatMap Occurrence.busy) := by
      rw [withoutRecord_eq_filter (leaveScope_rangeKeyed ready scope).occurrences, occurrences_eq]
    rw [after, stays, leaveScope_busyCount ready'.scopes, clearInside_busyCount ready', clearInside_scopes_keys,
      leaveScope_busyCount ready.scopes, clearInside_busyCount ready, clearInside_scopes_keys, tree, recorded, same, tokens.1,
      tokens.2, items, slots, index, withoutRecord_scopes, withoutRecord_scopeMap]
    simp only [busyUnmark_append]
    apply busyUnmark_perm
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_append]
    omega
  have reported : ((State.withoutRecord s id).leaveScope le scope).idled =
      (State.withoutRecord (s.leaveScope le scope) id).idled := by
    have tokens : (State.withoutRecord s id).tokensIn = s.tokensIn ∧ (State.withoutRecord s id).batchTokens = s.batchTokens :=
      by rw [withoutRecord_eq]; exact ⟨rfl, rfl⟩
    have items : (State.withoutRecord s id).openItems = s.openItems := by rw [withoutRecord_eq]
    have slots : (State.withoutRecord s id).slots = s.slots := by rw [withoutRecord_eq]
    have transitions : (State.withoutRecord s id).issuing = s.issuing := by rw [withoutRecord_eq]
    have index : (State.withoutRecord s id).idled = idleReport s.idled s.issuing
        ((s.occurrences.filter fun (other : Occurrence) => other.id == id).flatMap Occurrence.busy) := by
      rw [withoutRecord_eq_filter keyed, occurrences_eq]
    have after : (State.withoutRecord (s.leaveScope le scope) id).idled = idleReport (s.leaveScope le scope).idled
        s.issuing
        (((s.leaveScope le scope).occurrences.filter fun (other : Occurrence) => other.id == id).flatMap Occurrence.busy) := by
      rw [withoutRecord_eq_filter (leaveScope_rangeKeyed ready scope).occurrences, occurrences_eq, leaveScope_issuing]
    rw [after, stays, leaveScope_idled ready'.scopes, clearInside_idled ready', clearInside_scopes_keys,
      leaveScope_idled ready.scopes, clearInside_idled ready, clearInside_scopes_keys, tree, recorded, same, tokens.1,
      tokens.2, items, slots, index,
      transitions, withoutRecord_scopes, withoutRecord_scopeMap]
    simp only [idleReport_append]
    apply idleReport_perm
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_append]
    omega
  have cleared := withoutRecord_clearedOccurrences (le := le) s id scope apart ready
  have items := clearedItems_congr (s := s) (t := State.withoutRecord s id) (by rw [withoutRecord_eq])
    (by rw [withoutRecord_eq]) scope []
  have reach : ((State.withoutRecord s id).leaveScope le scope).reporting.Perm
      (State.withoutRecord (s.leaveScope le scope) id).reporting := by
    have slots : (State.withoutRecord s id).slots.parkedMap = s.slots.parkedMap := by rw [withoutRecord_eq]
    have own : (State.withoutRecord s id).reporting.Perm (id.scope :: s.reporting) := by rw [withoutRecord_reporting]
    have reachCleared : ∀ items taken, (State.withoutRecord s id).clearedReach scope items taken =
        s.clearedReach scope items taken := fun _ _ => by
      simp only [Laws.State.clearedReach_def, insideHas_def, parkedWithin_def, heldWithin_def, scopesBelow_def, withoutRecord_eq]
    have tokens : (State.withoutRecord s id).tokensIn = s.tokensIn := by rw [withoutRecord_eq]
    have clearedParked : (State.withoutRecord s id |>.clearInside le scope).slots.parkedMap =
        (s.clearInside le scope).slots.parkedMap := by
      rw [clearInside_parkedMap, clearInside_parkedMap, tree, slots]
    have clearedReports : (State.withoutRecord s id |>.clearInside le scope).reporting.Perm
        (id.scope :: (s.clearInside le scope).reporting) := by
      have runs : (State.withoutRecord s id).slots.compensation = s.slots.compensation := by rw [withoutRecord_eq]
      rw [clearInside_reporting, clearInside_reporting, cleared, items, tree, tokens, reachCleared, runs]
      exact reachReported_cons slots own _ _
    have clearedScopes : (State.withoutRecord s id |>.clearInside le scope).scopeMap = (s.clearInside le scope).scopeMap := by
      rw [clearInside_scopeMap_keys, clearInside_scopeMap_keys, withoutRecord_scopeMap]
    rw [leaveScope_reporting, clearedScopes,
      withoutRecord_reporting,
      leaveScope_reporting]
    exact reachReported_cons clearedParked clearedReports _ _
  have stripped := leaveScope_withoutRecord_stripped (le := le) s id scope apart ready
  refine ⟨_, reach, ?_⟩
  have refs := leaveScope_withoutRecord_refs s id scope apart named ready
  exact (show _ = { { State.withoutRecord (s.leaveScope le scope) id with
        busyCount := ∅, idled := ∅, reporting := [], refs := ∅ } with
      busyCount := (State.withoutRecord (s.leaveScope le scope) id).busyCount
      idled := (State.withoutRecord (s.leaveScope le scope) id).idled
      reporting := (State.withoutRecord (s.leaveScope le scope) id).reporting
      refs := (State.withoutRecord (s.leaveScope le scope) id).refs } from rfl).trans
    (by rw [← stripped, ← busy, ← reported, ← refs])

end Kernel.Laws.State
