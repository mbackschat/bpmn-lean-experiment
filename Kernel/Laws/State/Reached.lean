module

public import Kernel.Laws.State.ReachKept

/-! # Laws of the kernel state: the reach reports a body makes (DC21)

What the offer of a parked join slot reads of its scope occurrence beside its arrivals (`ReachAgree`): the reach entries
(`State.reachIn`) and the records of the parked occurrences keyed in it (`State.occurrenceMap`). Every writer of either
reports the scope occurrences it changes while an arrival is parked (`State.reachReported`, `State.reporting`), so a
body and the hooks its conclusion runs leave every scope occurrence where the state they started from parked an arrival
as it was, or report it, or report a parking change there (`ReachReported`). The compensation runs' resumes, which an
Inclusive join reads too, are not reported here: the closure marks the scope occurrences that hold them before or after
each micro-step (`Step.OfferQueue.markReported`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- What a parked join's refusal reads of a state at the scope occurrence of the occurrence it is offered, beside the
arrival: the reach entries and the compensation runs' resumes there (`Laws.Flow.parallel_refused_congr`,
`Laws.Flow.inclusive_refused_congr`). -/
def OfferAgree (s t : State) (scope scope' : ScopeOccurrenceId) : Prop :=
  s.reachIn.getD scope ∅ = t.reachIn.getD scope' ∅ ∧
    s.slots.compensation.resumes.getD scope ∅ = t.slots.compensation.resumes.getD scope' ∅

/-- `s` and `t` agree at the scope occurrence `x` on what a parked join's offer reads there besides the arrivals and
the resumes: the reach entries, and the record of every occurrence keyed in `x` that `s` holds parked. -/
def ReachAgree (s t : State) (x : ScopeOccurrenceId) : Prop :=
  s.reachIn.getD x ∅ = t.reachIn.getD x ∅ ∧ ∀ id : OccurrenceId, id.scope = x → s.slots.parkedMap.contains id = true →
    s.occurrenceMap[id]? = t.occurrenceMap[id]?

/-- Every reach report of `s` is one of `t`. -/
def ReachGrows (s t : State) : Prop := ∀ x ∈ s.reporting, x ∈ t.reporting

/-- What a writer of the reach entries or the occurrence records keeps from `s` to `t`: every report, and every scope
occurrence agrees, or `t` reports it, or `s` parks nothing (`State.reachReported`). -/
def ReachStep (s t : State) : Prop :=
  ReachGrows s t ∧ ∀ x, ReachAgree s t x ∨ x ∈ t.reporting ∨ s.slots.parkedMap.isEmpty = true

theorem ReachStep.same {s t : State} (index : t.reachIn = s.reachIn) (records : t.occurrenceMap = s.occurrenceMap)
    (reports : t.reporting = s.reporting) : ReachStep s t :=
  ⟨fun _ inside => reports ▸ inside, fun _ => .inl ⟨index ▸ rfl, fun _ _ _ => records ▸ rfl⟩⟩

/-- A writer that reports `scopes` and the records `ids` (`State.reachReported`) and agrees at every scope occurrence it
does not report keeps `ReachStep`. -/
theorem ReachStep.report {s t : State} {scopes : List ScopeOccurrenceId} {ids : List OccurrenceId}
    (reports : t.reporting = s.reachReported scopes ids)
    (agree : ∀ x, x ∉ scopes → (∀ id ∈ ids, id.scope = x → s.slots.parkedMap.contains id = false) → ReachAgree s t x) :
    ReachStep s t := by
  unfold State.reachReported at reports
  refine ⟨fun x inside => ?_, fun x => ?_⟩
  · rw [reports]
    split
    · exact inside
    · exact List.mem_append_right _ inside
  · by_cases empty : s.slots.parkedMap.isEmpty = true
    · exact .inr (.inr empty)
    · by_cases listed : x ∈ scopes ∨ ∃ id ∈ ids, id.scope = x ∧ s.slots.parkedMap.contains id = true
      · refine .inr (.inl ?_)
        rw [reports, ite_eq_right empty, List.mem_append, List.mem_append, List.mem_map]
        exact .inl (listed.imp id fun ⟨id, member, scope, _⟩ => ⟨id, member, scope⟩)
      · refine .inl (agree x (fun inside => listed (.inl inside)) fun id member scope => ?_)
        cases parked : s.slots.parkedMap.contains id
        · rfl
        · exact absurd (.inr ⟨id, member, scope, parked⟩) listed

/-- Marking and unmarking entries none of which lies in `x` leaves the reach index at `x`. -/
theorem reachMark_getD_apart (index : ReachIndex) {entries : List (ScopeOccurrenceId × ReachKey)} {x : ScopeOccurrenceId}
    (apart : ∀ entry ∈ entries, entry.1 ≠ x) : (reachMark index entries).getD x ∅ = index.getD x ∅ := by
  induction entries generalizing index with
  | nil => rfl
  | cons entry rest ih =>
    show (reachMark (reachMark index [entry]) rest).getD x ∅ = _
    rw [ih _ fun other member => apart other (.tail _ member)]
    exact reachMark_one_other index entry.2 (apart entry (.head _))

theorem reachUnmark_getD_apart (index : ReachIndex) {entries : List (ScopeOccurrenceId × ReachKey)} {x : ScopeOccurrenceId}
    (apart : ∀ entry ∈ entries, entry.1 ≠ x) : (reachUnmark index entries).getD x ∅ = index.getD x ∅ := by
  induction entries generalizing index with
  | nil => rfl
  | cons entry rest ih =>
    show (reachUnmark (reachUnmark index [entry]) rest).getD x ∅ = _
    rw [ih _ fun other member => apart other (.tail _ member)]
    exact reachUnmark_one_other index entry.2 (apart entry (.head _))

/-- A writer that moves the reach index by `added` and `removed`, writes the occurrence records only under `ids`, and
reports `scopes`, which hold the scope occurrence of every entry it moves, and the records `ids` keeps `ReachStep`. -/
theorem ReachStep.move {s t : State} {scopes : List ScopeOccurrenceId} {ids : List OccurrenceId}
    (added removed : List (ScopeOccurrenceId × ReachKey)) (index : t.reachIn = reachUnmark (reachMark s.reachIn added) removed)
    (records : ∀ id : OccurrenceId, id ∉ ids → t.occurrenceMap[id]? = s.occurrenceMap[id]?)
    (reports : t.reporting = s.reachReported scopes ids)
    (covers : ∀ entry ∈ added ++ removed, entry.1 ∈ scopes) : ReachStep s t :=
  .report reports fun x unlisted unparked => by
    have apart : ∀ entry ∈ added ++ removed, entry.1 ≠ x := fun entry member same => unlisted (same ▸ covers entry member)
    refine ⟨?_, fun id scope parked => (records id fun member => ?_).symm⟩
    · rw [index, reachUnmark_getD_apart _ fun entry member => apart entry (List.mem_append_right _ member),
        reachMark_getD_apart _ fun entry member => apart entry (List.mem_append_left _ member)]
    · rw [unparked id member scope] at parked
      cases parked

/-- A writer that moves the reach index by `added` and `removed`, keeps the records and reports the scope occurrences
of the entries it moves keeps `ReachStep`. -/
theorem ReachStep.shift {s t : State} (added removed : List (ScopeOccurrenceId × ReachKey))
    (index : t.reachIn = reachUnmark (reachMark s.reachIn added) removed) (records : t.occurrenceMap = s.occurrenceMap)
    (reports : t.reporting = s.reachReported ((added ++ removed).map (·.1))) : ReachStep s t :=
  .move added removed index (fun _ _ => by rw [records]) reports fun entry member => List.mem_map.mpr ⟨entry, member, rfl⟩

/-- A writer that keeps the reach index, writes the records only under `ids` and reports them keeps `ReachStep`. -/
theorem ReachStep.records {s t : State} {ids : List OccurrenceId} (index : t.reachIn = s.reachIn)
    (records : ∀ id : OccurrenceId, id ∉ ids → t.occurrenceMap[id]? = s.occurrenceMap[id]?)
    (reports : t.reporting = s.reachReported [] ids) : ReachStep s t :=
  .move [] [] index records reports fun _ member => nomatch member

/-- A writer that keeps the reach index and writes the record `id` alone, reporting its scope occurrence whether or not
an arrival is parked (`State.withoutRecord`), keeps `ReachStep`. -/
theorem ReachStep.record {s t : State} {id : OccurrenceId} (index : t.reachIn = s.reachIn)
    (records : ∀ other : OccurrenceId, other ≠ id → t.occurrenceMap[other]? = s.occurrenceMap[other]?)
    (reports : t.reporting = id.scope :: s.reporting) : ReachStep s t := by
  refine ⟨fun x inside => reports ▸ .tail _ inside, fun x => ?_⟩
  by_cases same : x = id.scope
  · exact .inr (.inl (reports ▸ same ▸ .head _))
  · refine .inl ⟨index ▸ rfl, fun other scope _ => (records other fun named => same (named ▸ scope.symm)).symm⟩

/-- Two states that differ only in the order of their reports agree on `ReachStep`. -/
theorem ReachStep.perm {s t : State} (index : t.reachIn = s.reachIn) (records : t.occurrenceMap = s.occurrenceMap)
    (reports : s.reporting.Perm t.reporting) : ReachStep s t :=
  ⟨fun _ inside => reports.mem_iff.mp inside, fun _ => .inl ⟨index ▸ rfl, fun _ _ _ => records ▸ rfl⟩⟩

/-- Two writers that keep the parked map between them compose: what the first leaves agreeing at a scope occurrence,
the second agrees on, since the records it compares are those of the same parked occurrences. -/
theorem ReachStep.trans {s t u : State} (first : ReachStep s t) (second : ReachStep t u)
    (parked : t.slots.parkedMap = s.slots.parkedMap) : ReachStep s u := by
  refine ⟨fun x inside => second.1 x (first.1 x inside), fun x => ?_⟩
  rcases first.2 x with agree | reported | empty
  · rcases second.2 x with agree' | reported | empty
    · exact .inl ⟨agree.1.trans agree'.1, fun id scope held =>
        (agree.2 id scope held).trans (agree'.2 id scope (parked ▸ held))⟩
    · exact .inr (.inl reported)
    · exact .inr (.inr (parked ▸ empty))
  · exact .inr (.inl (second.1 _ reported))
  · exact .inr (.inr empty)

/-- Erasing the keys `ids` leaves every other key's record. -/
theorem foldl_erase_getElem? {α : Type} (m : TreeMap OccurrenceId α compare) (ids : List OccurrenceId)
    {id : OccurrenceId} (outside : id ∉ ids) : (ids.foldl (·.erase ·) m)[id]? = m[id]? := by
  induction ids generalizing m with
  | nil => rfl
  | cons first rest ih =>
    rw [List.foldl_cons, ih _ fun inside => outside (.tail _ inside), Std.ExtTreeMap.getElem?_erase]
    have apart : compare first id ≠ .eq := fun eq => outside (Std.LawfulEqOrd.eq_of_compare eq ▸ .head _)
    simp [apart]

theorem insert_getElem?_other {α : Type} (m : TreeMap OccurrenceId α compare) {k id : OccurrenceId} (v : α)
    (outside : id ∉ [k]) : (m.insert k v)[id]? = m[id]? := by
  have apart : compare k id ≠ .eq := fun eq => outside (Std.LawfulEqOrd.eq_of_compare eq ▸ .head _)
  simp [Std.ExtTreeMap.getElem?_insert, apart]

theorem insertIfNew_getElem?_other {α : Type} (m : TreeMap OccurrenceId α compare) {k id : OccurrenceId} (v : α)
    (outside : id ∉ [k]) : (m.insertIfNew k v)[id]? = m[id]? := by
  have apart : compare k id ≠ .eq := fun eq => outside (Std.LawfulEqOrd.eq_of_compare eq ▸ .head _)
  simp [Std.ExtTreeMap.getElem?_insertIfNew, apart]

/-- Filtering out the records of `cleared` leaves every other record. -/
theorem filter_cleared_getElem? {α : Type} (m : TreeMap OccurrenceId α compare) (cleared : List Occurrence)
    {id : OccurrenceId} (outside : id ∉ cleared.map (·.id)) :
    (m.filter fun key _ => !cleared.any (·.id == key))[id]? = m[id]? := by
  have kept : cleared.any (·.id == id) = false := List.any_eq_false.mpr fun o member same =>
    outside (List.mem_map.mpr ⟨o, member, by simpa using same⟩)
  rw [Std.ExtTreeMap.getElem?_filter']
  cases m[id]? <;> simp [kept]

/-- The reach reports a body and the hooks its conclusion run keep of the state `b` the body started from (DC21): the
issuer, every report, and at every scope occurrence where `b` parked an arrival, `s` agrees with `b` (`ReachAgree`), or
reports it, or reports a parking change there under the issuer (`ParkedReported`). The closure's offer record re-offers
the join slots of the reported scope occurrences. -/
def ReachReported (b s : State) : Prop :=
  s.issuing = b.issuing ∧ ReachGrows b s ∧ ∀ x, (∃ w ∈ b.slots.parked, w.occurrence.scope = x) →
    ReachAgree b s x ∨ x ∈ s.reporting ∨ ∃ w ∈ s.slots.parkedBy.getD b.issuing [], w.occurrence.scope = x

theorem ReachReported.refl (b : State) : ReachReported b b :=
  ⟨rfl, fun _ inside => inside, fun _ _ => .inl ⟨rfl, fun _ _ _ => rfl⟩⟩

theorem parked_of_isEmpty {s : State} (empty : s.slots.parkedMap.isEmpty = true) (w : Parked) : w ∉ s.slots.parked := by
  intro member
  rw [FeatureSlots.parked, parkedList, Std.ExtTreeMap.isEmpty_iff.mp empty] at member
  simp at member

/-- An occurrence the parked map holds is the occurrence of a parked arrival. -/
theorem parked_of_contains {s : State} {id : OccurrenceId} (held : s.slots.parkedMap.contains id = true) :
    ∃ w ∈ s.slots.parked, w.occurrence = id := by
  rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at held
  obtain ⟨flow, found⟩ := held
  refine ⟨{ occurrence := id, flow }, ?_, rfl⟩
  rw [FeatureSlots.parked, parkedList, List.mem_map]
  exact ⟨(id, flow), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩

theorem contains_of_parked {s : State} {w : Parked} (member : w ∈ s.slots.parked) :
    s.slots.parkedMap.contains w.occurrence = true := by
  rw [FeatureSlots.parked, parkedList, List.mem_map] at member
  obtain ⟨⟨id, flow⟩, listed, rfl⟩ := member
  rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp listed]
  rfl

/-- A writer that keeps the issuer, `ReachStep` and the parked reports keeps `ReachReported`, beside `ParkedReported`:
an arrival of `b` that `s` no longer holds parked is reported (`ParkedReported`), and otherwise `s` holds parked what `b`
did at that scope occurrence, so the records `ReachAgree` compares are the same. -/
theorem ReachReported.kept {b s t : State} (held : ReachReported b s) (parked : ParkedReported b s)
    (issuing : t.issuing = s.issuing) (step : ReachStep s t)
    (grows : ∀ u w, w ∈ s.slots.parkedBy.getD u [] → w ∈ t.slots.parkedBy.getD u []) : ReachReported b t := by
  obtain ⟨issuer, reports, local_⟩ := held
  have toB : t.issuing = b.issuing := issuing.trans issuer
  refine ⟨toB, fun x inside => step.1 x (reports x inside), fun x ⟨w, member, scope⟩ => ?_⟩
  by_cases lost : ∃ v ∈ b.slots.parked, v.occurrence.scope = x ∧ v ∉ s.slots.parked
  · obtain ⟨v, inB, scopeV, gone⟩ := lost
    refine .inr (.inr ⟨v, grows _ _ ?_, scopeV⟩)
    rcases parked.2.2 v with same | reportedV
    · exact absurd (same.mpr inB) gone
    · exact reportedV
  have kept : ∀ v ∈ b.slots.parked, v.occurrence.scope = x → v ∈ s.slots.parked := fun v inB scopeV =>
    Classical.byContradiction fun gone => lost ⟨v, inB, scopeV, gone⟩
  rcases local_ x ⟨w, member, scope⟩ with agree | reported | ⟨v, reportedV, scopeV⟩
  · rcases step.2 x with agree' | reported | empty
    · refine .inl ⟨agree.1.trans agree'.1, fun id scopeId parkedB => ?_⟩
      obtain ⟨v, inB, rfl⟩ := parked_of_contains parkedB
      exact (agree.2 _ scopeId parkedB).trans (agree'.2 _ scopeId (contains_of_parked (kept v inB scopeId)))
    · exact .inr (.inl reported)
    · exact absurd (kept w member scope) (parked_of_isEmpty empty w)
  · exact .inr (.inl (step.1 _ reported))
  · exact .inr (.inr ⟨v, grows _ _ reportedV, scopeV⟩)

/-- `ReachReported` composes beside `ParkedReported`: an arrival of `b` that `s` no longer holds parked is reported, and
otherwise what `s` reports, or agrees with `b` on, `t` reports or agrees with `s` on. -/
theorem ReachReported.trans {b s t : State} (first : ReachReported b s) (parked : ParkedReported b s)
    (second : ReachReported s t) (parkedSecond : ParkedReported s t) : ReachReported b t := by
  obtain ⟨issuer, reports, local_⟩ := first
  refine ⟨second.1.trans issuer, fun x inside => second.2.1 x (reports x inside), fun x ⟨w, member, scope⟩ => ?_⟩
  by_cases lost : ∃ v ∈ b.slots.parked, v.occurrence.scope = x ∧ v ∉ s.slots.parked
  · obtain ⟨v, inB, scopeV, gone⟩ := lost
    refine .inr (.inr ⟨v, parkedSecond.2.1 _ _ ?_, scopeV⟩)
    rcases parked.2.2 v with same | reportedV
    · exact absurd (same.mpr inB) gone
    · exact reportedV
  have kept : ∀ v ∈ b.slots.parked, v.occurrence.scope = x → v ∈ s.slots.parked := fun v inB scopeV =>
    Classical.byContradiction fun gone => lost ⟨v, inB, scopeV, gone⟩
  rcases local_ x ⟨w, member, scope⟩ with agree | reported | ⟨v, reportedV, scopeV⟩
  · rcases second.2.2 x ⟨w, kept w member scope, scope⟩ with agree' | reported | ⟨v, reportedV, scopeV⟩
    · refine .inl ⟨agree.1.trans agree'.1, fun id scopeId parkedB => ?_⟩
      obtain ⟨v, inB, rfl⟩ := parked_of_contains parkedB
      exact (agree.2 _ scopeId parkedB).trans (agree'.2 _ scopeId (contains_of_parked (kept v inB scopeId)))
    · exact .inr (.inl reported)
    · exact .inr (.inr ⟨v, issuer ▸ reportedV, scopeV⟩)
  · exact .inr (.inl (second.2.1 _ reported))
  · exact .inr (.inr ⟨v, parkedSecond.2.1 _ _ reportedV, scopeV⟩)

/-- What a body and the hooks its conclusion run report of the state `b` the body started from, for the parked join
slots the closure offers again (DC21): the arrivals whose parking they change (`ParkedReported`) and the scope
occurrences whose reach entries or parked records they change (`ReachReported`). -/
def Reported (b s : State) : Prop := ParkedReported b s ∧ ReachReported b s

theorem Reported.refl (b : State) : Reported b b := ⟨.refl b, .refl b⟩

/-- A writer that keeps the issuer, `ParkedStep` and `ReachStep` keeps `Reported`. -/
theorem Reported.kept {b s t : State} (held : Reported b s) (issuing : t.issuing = s.issuing) (parked : ParkedStep s t)
    (reach : ReachStep s t) : Reported b t :=
  ⟨held.1.kept issuing parked, held.2.kept held.1 issuing reach parked.1⟩

end Kernel.Laws.State
