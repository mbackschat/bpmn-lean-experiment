module

public import Kernel.Laws.Step.OfferSlots

/-! # Laws of the step function: a join slot's reads stay where its scope occurrence stays (DC21)

A join slot's candidates, the arrival it is offered and its order position read, of the state and the context, only the
places and arrivals parked in its scope occurrence, their records, the settle record's places there and the order of
their positions (`SlotsAgree`). Two states and contexts that agree there read them alike (`slotCandidates_congr`,
`slotPick_congr`, `slotPosition_congr`), and so do the scope occurrence's join slots (`scopeSlots_congr`), so a slot a
closure found refused stays refused until a micro-step reports its scope occurrence. Nothing executable imports this
module.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

/-- What two contexts and states agree on at the scope occurrence `scope` for the arrival a join slot there is offered:
its places, arrivals, settle record and order, not the arrivals' records. -/
structure PickAgree (ctx ctx' : Ctx) (s t : State) (scope : ScopeOccurrenceId) : Prop where
  program : ctx'.program = ctx.program
  tagged : Tagged s.slots.parkedIndex
  tagged' : Tagged t.slots.parkedIndex
  index : ∀ p : ParkedPlace, p.scope = scope →
    ((s.slots.parkedIndex[p]?).isSome = true ↔ (t.slots.parkedIndex[p]?).isSome = true)
  runs : ∀ p : ParkedPlace, p.scope = scope → ((ctx.parkedRuns[p]?).isSome = true ↔ (ctx'.parkedRuns[p]?).isSome = true)
  parked : ∀ id : OccurrenceId, id.scope = scope → s.slots.parkedMap[id]? = t.slots.parkedMap[id]?
  order : ∀ a ∈ s.slots.parked, ∀ b ∈ s.slots.parked, a.occurrence.scope = scope → b.occurrence.scope = scope →
    ctx'.positionLe a.occurrence.ordinal b.occurrence.ordinal = ctx.positionLe a.occurrence.ordinal b.occurrence.ordinal

/-- What two contexts and states agree on at the scope occurrence `scope` for a join slot's reads there: besides the
offered arrival (`PickAgree`), the records of the arrivals parked there, which its order position reads. -/
structure SlotsAgree (ctx ctx' : Ctx) (s t : State) (scope : ScopeOccurrenceId) : Prop extends PickAgree ctx ctx' s t scope where
  records : ∀ id : OccurrenceId, id.scope = scope → s.slots.parkedMap.contains id = true →
    s.occurrenceMap[id]? = t.occurrenceMap[id]?

/-- `Parked.leastBy` reads its order only between the arrivals it is given. -/
theorem leastBy_congr {le le' : Issue → Issue → Bool} {entries : List Parked}
    (agree : ∀ a ∈ entries, ∀ b ∈ entries,
      le' a.occurrence.ordinal b.occurrence.ordinal = le a.occurrence.ordinal b.occurrence.ordinal) :
    Parked.leastBy le' entries = Parked.leastBy le entries := by
  simp only [Laws.State.leastBy_def]
  suffices ∀ (acc : Option Parked), (∀ best, acc = some best → best ∈ entries) → ∀ rest : List Parked, rest ⊆ entries →
      rest.foldl (fun found waiting => match found with
        | some best => if le' best.occurrence.ordinal waiting.occurrence.ordinal then found else some waiting
        | none => some waiting) acc = rest.foldl (fun found waiting => match found with
        | some best => if le best.occurrence.ordinal waiting.occurrence.ordinal then found else some waiting
        | none => some waiting) acc from
    this none (by simp) entries (List.Subset.refl _)
  intro acc kept rest
  induction rest generalizing acc with
  | nil => intro _; rfl
  | cons w rest ih =>
    intro sub
    have wIn : w ∈ entries := sub List.mem_cons_self
    have restSub : rest ⊆ entries := fun x member => sub (List.mem_cons_of_mem _ member)
    simp only [List.foldl_cons]
    cases acc with
    | none => exact ih _ (fun b found => by cases found; exact wIn) restSub
    | some best =>
      have bIn := kept best rfl
      simp only
      rw [agree best bIn w wIn]
      refine ih _ (fun b found => ?_) restSub
      by_cases c : le best.occurrence.ordinal w.occurrence.ordinal = true
      · rw [ite_eq_left c] at found; cases found; exact bIn
      · rw [ite_eq_right c] at found; cases found; exact wIn

theorem flatMap_congr {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: rest, same => by
    rw [List.flatMap_cons, List.flatMap_cons, same a (.head _), flatMap_congr fun b member => same b (.tail _ member)]

theorem filterMap_congr {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: rest, same => by
    rw [List.filterMap_cons, List.filterMap_cons, same a (.head _),
      filterMap_congr fun b member => same b (.tail _ member)]

/-- A place of the scope occurrence names the same arrival in both states. -/
theorem placeArrival_congr {ctx ctx' : Ctx} {s t : State} {scope : ScopeOccurrenceId} (agree : PickAgree ctx ctx' s t scope)
    {p : ParkedPlace} (inScope : p.scope = scope) : t.placeArrival? p = s.placeArrival? p := by
  rw [Laws.State.placeArrival?_def, Laws.State.placeArrival?_def, Laws.State.live_def, Laws.State.live_def]
  by_cases here : p.occurrence.scope = scope
  · rw [agree.parked _ here]
  · have apart : (p.occurrence.scope == p.scope) = false := by simp [inScope, here]
    simp [apart]

theorem first?_congr {m m' : ParkedIndex} {scope : ScopeOccurrenceId}
    (agree : ∀ p : ParkedPlace, p.scope = scope → ((m[p]?).isSome = true ↔ (m'[p]?).isSome = true))
    (element : ElementId) (flow : FlowId) : m'.first? scope element flow = m.first? scope element flow := by
  simp only [Laws.State.first?_def]
  refine (getKeyGT?_filter_congr (fun k admitted => (agree k (inBucket_iff.mp admitted).1)) fun k k' ck kk' admitted =>
    inBucket_iff.mpr (sandwich (a := ParkedPlace.bucketEdge 0 scope element flow) (Laws.State.bucketEdge_inBucket ..)
      (inBucket_iff.mp admitted) (by simp [ck]) kk')).symm

theorem last?_congr {m m' : ParkedIndex} {scope : ScopeOccurrenceId}
    (agree : ∀ p : ParkedPlace, p.scope = scope → ((m[p]?).isSome = true ↔ (m'[p]?).isSome = true))
    (element : ElementId) (flow : FlowId) : m'.last? scope element flow = m.last? scope element flow := by
  simp only [Laws.State.last?_def]
  refine (getKeyLT?_filter_congr (fun k admitted => (agree k (inBucket_iff.mp admitted).1)) fun k k' ck k'k admitted =>
    inBucket_iff.mpr (sandwich (q := ParkedPlace.bucketEdge 3 scope element flow) (inBucket_iff.mp admitted)
      (Laws.State.bucketEdge_inBucket ..) k'k ?_)).symm
  rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := k), ck]
  simp [Ordering.swap]

theorem lastCommitted?_congr {m m' : ParkedIndex} {scope : ScopeOccurrenceId}
    (agree : ∀ p : ParkedPlace, p.scope = scope → ((m[p]?).isSome = true ↔ (m'[p]?).isSome = true))
    (element : ElementId) (flow : FlowId) : m'.lastCommitted? scope element flow = m.lastCommitted? scope element flow := by
  simp only [Laws.State.lastCommitted?_def]
  refine (getKeyLT?_filter_congr (fun k admitted => (agree k (inBucket_iff.mp admitted).1)) fun k k' ck k'k admitted =>
    inBucket_iff.mpr (sandwich (q := ParkedPlace.freshEdge scope element flow) (inBucket_iff.mp admitted)
      (Laws.State.freshEdge_inBucket ..) k'k ?_)).symm
  rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := k), ck]
  simp [Ordering.swap]

/-- A place an index lookup of a bucket of the scope occurrence finds lies in the scope occurrence. -/
theorem mem_toList_filter {o : Option ParkedPlace} {scope : ScopeOccurrenceId} {element : ElementId} {flow : FlowId}
    {p : ParkedPlace} (member : p ∈ (o.filter (·.inBucket scope element flow)).toList) : p.scope = scope := by
  cases o with
  | none => simp at member
  | some q =>
    simp only [Option.filter] at member
    split at member
    · rename_i inside
      simp only [Option.toList_some, List.mem_singleton] at member
      subst member
      exact (inBucket_iff.mp inside).1
    · simp at member

/-- A bucket's candidates read only the scope occurrence's places. -/
theorem bucketCandidates_congr {ctx ctx' : Ctx} {s t : State} {scope : ScopeOccurrenceId}
    (agree : PickAgree ctx ctx' s t scope) {b : ParkedPlace} (inScope : b.scope = scope) :
    bucketCandidates ctx' t b = bucketCandidates ctx s b := by
  rw [bucketCandidates_def, bucketCandidates_def, agree.program]
  rw [← inScope] at agree
  cases ctx.program.options.branchSchedule with
  | orderInvariant =>
    simp only
    rw [last?_congr agree.index]
    refine filterMap_congr fun p member => placeArrival_congr agree ?_
    rw [Laws.State.last?_def] at member
    exact mem_toList_filter member
  | declarationDepthFirst =>
    simp only
    rw [lastCommitted?_congr agree.index, first?_congr (fun p sc => (agree.runs p sc).symm),
      last?_congr (fun p sc => (agree.runs p sc).symm)]
    refine filterMap_congr fun p member => placeArrival_congr agree ?_
    simp only [List.mem_cons, List.mem_append] at member
    rcases member with ((rfl | committed) | first) | last
    · rfl
    · rw [Laws.State.lastCommitted?_def] at committed; exact mem_toList_filter committed
    · rw [Laws.State.first?_def] at first; exact mem_toList_filter first
    · rw [Laws.State.last?_def] at last; exact mem_toList_filter last

/-- **A join slot's candidates read only its scope occurrence.** -/
theorem slotCandidates_congr {ctx ctx' : Ctx} {s t : State} {slot : SlotKey}
    (agree : PickAgree ctx ctx' s t slot.scope) : slotCandidates ctx' t slot = slotCandidates ctx s slot := by
  rw [slotCandidates_def, slotCandidates_def,
    scopeBuckets_congr agree.tagged' agree.tagged fun k sc => (agree.index k sc).symm]
  exact flatMap_congr fun b member => bucketCandidates_congr agree
    ((scopeBuckets_sorted agree.tagged slot.scope).2 b (List.mem_filter.mp member).1).2

/-- A join slot's candidates are arrivals parked in its scope occurrence. -/
theorem mem_slotCandidates_scope {ctx : Ctx} {s : State} {slot : SlotKey} {w : Parked} (tagged : Tagged s.slots.parkedIndex)
    (member : w ∈ slotCandidates ctx s slot) : w ∈ s.slots.parked ∧ w.occurrence.scope = slot.scope := by
  refine ⟨mem_slotCandidates member, ?_⟩
  rw [slotCandidates_def] at member
  obtain ⟨b, kept, candidate⟩ := List.mem_flatMap.mp member
  have bScope := ((scopeBuckets_sorted tagged slot.scope).2 b (List.mem_filter.mp kept).1).2
  rw [bucketCandidates_def] at candidate
  obtain ⟨p, inside, found⟩ := List.mem_filterMap.mp candidate
  have pScope : p.scope = slot.scope := by
    rw [← bScope]
    split at inside
    · rw [Laws.State.last?_def] at inside; exact mem_toList_filter inside
    · simp only [List.mem_cons, List.mem_append] at inside
      rcases inside with ((rfl | committed) | first) | last
      · rfl
      · rw [Laws.State.lastCommitted?_def] at committed; exact mem_toList_filter committed
      · rw [Laws.State.first?_def] at first; exact mem_toList_filter first
      · rw [Laws.State.last?_def] at last; exact mem_toList_filter last
  rw [Laws.State.placeArrival?_def] at found
  split at found
  · rename_i live
    cases found
    simp only [Laws.State.live_def, Bool.and_eq_true, beq_iff_eq] at live
    exact live.2.trans pScope
  · cases found

/-- **The arrival a join slot is offered reads only its scope occurrence.** -/
theorem slotPick_congr {ctx ctx' : Ctx} {s t : State} {slot : SlotKey} (agree : PickAgree ctx ctx' s t slot.scope) :
    slotPick ctx' t slot = slotPick ctx s slot := by
  rw [slotPick_def, slotPick_def, slotOffer_def, slotOffer_def, slotCandidates_congr agree]
  refine leastBy_congr fun a aIn b bIn => ?_
  obtain ⟨aParked, aScope⟩ := mem_slotCandidates_scope agree.tagged aIn
  obtain ⟨bParked, bScope⟩ := mem_slotCandidates_scope agree.tagged bIn
  exact agree.order b bParked a aParked bScope aScope

/-- **A join slot's order position reads only its scope occurrence.** -/
theorem slotPosition_congr {ctx ctx' : Ctx} {s t : State} {slot : SlotKey} (agree : SlotsAgree ctx ctx' s t slot.scope) :
    slotPosition ctx' t slot = slotPosition ctx s slot := by
  rw [slotPosition_def, slotPosition_def, slotCandidates_congr agree.toPickAgree]
  have least : Parked.leastBy ctx'.positionLe (slotCandidates ctx s slot) =
      Parked.leastBy ctx.positionLe (slotCandidates ctx s slot) := leastBy_congr fun a aIn b bIn => by
    obtain ⟨aParked, aScope⟩ := mem_slotCandidates_scope agree.tagged aIn
    obtain ⟨bParked, bScope⟩ := mem_slotCandidates_scope agree.tagged bIn
    exact agree.order a aParked b bParked aScope bScope
  rw [least]
  cases found : Parked.leastBy ctx.positionLe (slotCandidates ctx s slot) with
  | none => rfl
  | some w =>
    obtain ⟨parked, inScope⟩ := mem_slotCandidates_scope agree.tagged (leastBy_mem found)
    simp only [Option.map_some, Option.getD_some, parkedPosition_def, Laws.State.occurrence?_def]
    rw [agree.records _ inScope (by
      rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, mem_parkedList.mp parked]; rfl)]

/-- **A scope occurrence's join slots read only its places.** -/
theorem scopeSlots_congr {s t : State} {scope : ScopeOccurrenceId} (tagged : Tagged s.slots.parkedIndex)
    (tagged' : Tagged t.slots.parkedIndex)
    (index : ∀ p : ParkedPlace, p.scope = scope →
      ((s.slots.parkedIndex[p]?).isSome = true ↔ (t.slots.parkedIndex[p]?).isSome = true)) :
    scopeSlots t scope = scopeSlots s scope := by
  rw [scopeSlots_def, scopeSlots_def, scopeBuckets_congr tagged' tagged fun k sc => (index k sc).symm]

end Kernel.Laws.Step
