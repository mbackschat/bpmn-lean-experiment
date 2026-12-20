module

public import Kernel.State.ParkedOrder
import all Kernel.State.ParkedOrder
public import Kernel.Laws.State.RangeScopes

/-! # Laws of the parking order's key (DC14, DC21)

What `Kernel.State.ParkedOrder`'s order is: lawful (`LawfulEqOrd ParkedPlace`), its ties at rank 0 the order of
`Issue.notAfter` under breadth-first units (`tie_le`, `tie_eq`), a bucket's places one interval between its bounds
(`bound_lt`, `lt_top`, `sandwich`), and a scope occurrence's places one interval with its anchor (`placeAt_interval`), so
the State layer's range writers are the filters they replace (`index_eraseScopes`).
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-! ## The parking order's definitions as equations -/

theorem compareTies_def (a b : ParkedTie) : ParkedTie.compareTies a b =
    compareLex (compareOn (·.tag)) (compareLex (compareOn (·.rank))
      (compareLex (fun a b : ParkedTie => UnitKey.breadth.val a.unit b.unit) (compareOn (·.number)))) a b := by
  unfold ParkedTie.compareTies; rfl

theorem parkedTie_committed (rank ordinal : Nat) : (Issue.committed ordinal).parkedTie rank = ⟨1, 0, .ofRoot .seed, ordinal⟩ := by
  unfold Issue.parkedTie; rfl

theorem parkedTie_fresh (rank : Nat) (unit : UnitKey) (index : Nat) : (Issue.fresh unit index).parkedTie rank = ⟨2, rank, unit, index⟩ := by
  unfold Issue.parkedTie; rfl

theorem ofArrival_def (rank : Nat) (occurrence : OccurrenceId) (flow : FlowId) :
    ParkedPlace.ofArrival rank occurrence flow =
      ⟨occurrence.scope, occurrence.element, flow, occurrence.ordinal.parkedTie rank, occurrence⟩ := by
  unfold ParkedPlace.ofArrival; rfl

@[simp] theorem ofArrival_scope (rank : Nat) (occurrence : OccurrenceId) (flow : FlowId) :
    (ParkedPlace.ofArrival rank occurrence flow).scope = occurrence.scope := by
  rw [ofArrival_def]

@[simp] theorem ofArrival_element (rank : Nat) (occurrence : OccurrenceId) (flow : FlowId) :
    (ParkedPlace.ofArrival rank occurrence flow).element = occurrence.element := by
  rw [ofArrival_def]

@[simp] theorem ofArrival_flow (rank : Nat) (occurrence : OccurrenceId) (flow : FlowId) :
    (ParkedPlace.ofArrival rank occurrence flow).flow = flow := by
  rw [ofArrival_def]

@[simp] theorem ofArrival_tie (rank : Nat) (occurrence : OccurrenceId) (flow : FlowId) :
    (ParkedPlace.ofArrival rank occurrence flow).tie = occurrence.ordinal.parkedTie rank := by
  rw [ofArrival_def]

@[simp] theorem ofArrival_occurrence (rank : Nat) (occurrence : OccurrenceId) (flow : FlowId) :
    (ParkedPlace.ofArrival rank occurrence flow).occurrence = occurrence := by
  rw [ofArrival_def]

theorem bucketEdge_def (tag : Nat) (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) :
    ParkedPlace.bucketEdge tag scope element flow = ⟨scope, element, flow, ⟨tag, 0, .ofRoot .seed, 0⟩, OccurrenceId.anchor scope⟩ := by
  unfold ParkedPlace.bucketEdge; rfl

theorem live_def (parked : TreeMap OccurrenceId FlowId compare) (place : ParkedPlace) :
    place.live parked = (parked[place.occurrence]? == some place.flow && place.occurrence.scope == place.scope) := by
  unfold ParkedPlace.live; rfl

theorem bucketsAbove_zero (index : ParkedIndex) (inside : ParkedPlace → Bool) (cursor : ParkedPlace) :
    index.bucketsAbove inside 0 cursor = [] := by
  unfold ParkedIndex.bucketsAbove; rfl

theorem bucketsAbove_succ (index : ParkedIndex) (inside : ParkedPlace → Bool) (fuel : Nat) (cursor : ParkedPlace) :
    index.bucketsAbove inside (fuel + 1) cursor = match index.getKeyGT? cursor with
      | some place =>
        if inside place then
          place :: ParkedIndex.bucketsAbove index inside fuel (.bucketEdge 3 place.scope place.element place.flow)
        else []
      | none => [] := by
  rw [ParkedIndex.bucketsAbove]; cases index.getKeyGT? cursor <;> rfl

theorem buckets_def (index : ParkedIndex) : index.buckets = match index.minKey? with
    | none => []
    | some first =>
      first :: index.bucketsAbove (fun _ => true) index.size (.bucketEdge 3 first.scope first.element first.flow) := by
  unfold ParkedIndex.buckets; rfl

theorem scopeBuckets_def (index : ParkedIndex) (scope : ScopeOccurrenceId) :
    index.scopeBuckets scope = index.bucketsAbove (·.scope == scope) index.size (.bucketEdge 0 scope ⟨""⟩ ⟨""⟩) := by
  unfold ParkedIndex.scopeBuckets; rfl

theorem slot_def (place : ParkedPlace) : place.slot = ⟨place.scope, place.element⟩ := by
  unfold ParkedPlace.slot; rfl

@[simp] theorem slot_scope (place : ParkedPlace) : place.slot.scope = place.scope := by
  rw [slot_def]

@[simp] theorem slot_element (place : ParkedPlace) : place.slot.element = place.element := by
  rw [slot_def]

@[simp] theorem bucketEdge_scope (tag : Nat) (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) :
    (ParkedPlace.bucketEdge tag scope element flow).scope = scope := by
  rw [bucketEdge_def]

@[simp] theorem bucketEdge_element (tag : Nat) (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) :
    (ParkedPlace.bucketEdge tag scope element flow).element = element := by
  rw [bucketEdge_def]

@[simp] theorem bucketEdge_flow (tag : Nat) (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) :
    (ParkedPlace.bucketEdge tag scope element flow).flow = flow := by
  rw [bucketEdge_def]

theorem freshEdge_def (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) :
    ParkedPlace.freshEdge scope element flow = ⟨scope, element, flow, ⟨1, 1, .ofRoot .seed, 0⟩, OccurrenceId.anchor scope⟩ := by
  unfold ParkedPlace.freshEdge; rfl

/-- A bucket's lower bound lies in it. -/
theorem bucketEdge_inBucket (tag : Nat) (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) :
    (ParkedPlace.bucketEdge tag scope element flow).scope = scope ∧ (ParkedPlace.bucketEdge tag scope element flow).element = element ∧
      (ParkedPlace.bucketEdge tag scope element flow).flow = flow := by
  rw [bucketEdge_def]; exact ⟨rfl, rfl, rfl⟩

/-- A bucket's fresh edge lies in it. -/
theorem freshEdge_inBucket (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) :
    (ParkedPlace.freshEdge scope element flow).scope = scope ∧ (ParkedPlace.freshEdge scope element flow).element = element ∧
      (ParkedPlace.freshEdge scope element flow).flow = flow := by
  rw [freshEdge_def]; exact ⟨rfl, rfl, rfl⟩

theorem first?_def (index : ParkedIndex) (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) :
    index.first? scope element flow = (index.getKeyGT? (.bucketEdge 0 scope element flow)).filter (·.inBucket scope element flow) := by
  unfold ParkedIndex.first?; rfl

theorem last?_def (index : ParkedIndex) (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) :
    index.last? scope element flow = (index.getKeyLT? (.bucketEdge 3 scope element flow)).filter (·.inBucket scope element flow) := by
  unfold ParkedIndex.last?; rfl

theorem lastCommitted?_def (index : ParkedIndex) (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) :
    index.lastCommitted? scope element flow =
      (index.getKeyLT? (.freshEdge scope element flow)).filter (·.inBucket scope element flow) := by
  unfold ParkedIndex.lastCommitted?; rfl

/-- Join slots compare by scope occurrence, then element (`slotOrder`). -/
theorem compare_slotKey (x y : SlotKey) :
    compare x y = compareLex (compareOn (·.scope)) (compareOn (·.element.value)) x y := by
  show slotOrder x y = _
  unfold slotOrder; rfl

theorem keepRuns_nil {α : Type} [BEq α] : keepRuns ([] : List α) = [] := by
  unfold keepRuns; rfl

theorem keepRuns_single {α : Type} [BEq α] (a : α) : keepRuns [a] = [a] := by
  unfold keepRuns; rfl

theorem keepRuns_cons_cons {α : Type} [BEq α] (a b : α) (rest : List α) :
    keepRuns (a :: b :: rest) = if a == b then keepRuns (b :: rest) else a :: keepRuns (b :: rest) := by
  rw [keepRuns]

instance : Std.LawfulEqOrd ParkedPlace where
  eq_of_compare {a b} h := by
    have h : parkedOrder a b = .eq := h
    simp only [parkedOrder, ParkedTie.compareTies, compareLex_eq_eq] at h
    obtain ⟨scopes, elements, flows, tied⟩ := h
    obtain ⟨⟨tags, ranks, units, numbers⟩, occurrences⟩ := tied
    simp only [compareOn] at scopes elements flows tags ranks units numbers occurrences
    -- a place is the constructor of its fields, by structure eta, so equal fields make equal places
    have eta : ∀ place : ParkedPlace, place = ParkedPlace.mk (scope := place.scope)
        (element := ElementId.mk (value := place.element.value)) (flow := FlowId.mk (value := place.flow.value))
        (tie := ParkedTie.mk (tag := place.tie.tag) (rank := place.tie.rank) (unit := place.tie.unit) (number := place.tie.number))
        (occurrence := place.occurrence) :=
      fun _ => rfl
    rw [eta a, eta b, Std.LawfulEqOrd.eq_of_compare scopes, Std.LawfulEqOrd.eq_of_compare elements,
      Std.LawfulEqOrd.eq_of_compare flows, Std.LawfulEqOrd.eq_of_compare tags, Std.LawfulEqOrd.eq_of_compare ranks,
      breadth_tied units, Std.LawfulEqOrd.eq_of_compare numbers, Std.LawfulEqOrd.eq_of_compare occurrences]

/-- The rank-0 tie order of two issues is `Issue.notAfter` under breadth-first units. -/
theorem tie_le (p q : Issue) :
    ParkedTie.compareTies (p.parkedTie 0) (q.parkedTie 0) ≠ .gt ↔ Issue.notAfter UnitKey.breadth.val p q = true := by
  cases p with
  | committed a =>
    cases q with
    | committed b =>
      simp only [Issue.parkedTie, ParkedTie.compareTies, compareLex, compareOn, Std.ReflCmp.compare_self, Ordering.eq_then,
        notAfter_committed, decide_eq_true_eq, Ne, Nat.compare_eq_gt]
      omega
    | fresh v j => simp [Issue.parkedTie, ParkedTie.compareTies, compareLex, compareOn, Ordering.then, Nat.compare_eq_gt]
  | fresh u i =>
    cases q with
    | committed b => simp [Issue.parkedTie, ParkedTie.compareTies, compareLex, compareOn, Ordering.then, Nat.compare_eq_gt]
    | fresh v j =>
      simp only [Issue.parkedTie, ParkedTie.compareTies, compareLex, compareOn, Std.ReflCmp.compare_self, Ordering.eq_then,
        notAfter_fresh]
      cases UnitKey.breadth.val u v <;> simp [Ordering.then, Nat.compare_eq_gt]

/-- Two issues of one tie at one rank are one. -/
theorem tie_eq {p q : Issue} {r : Nat} (tied : ParkedTie.compareTies (p.parkedTie r) (q.parkedTie r) = .eq) : p = q := by
  simp only [ParkedTie.compareTies, compareLex_eq_eq, compareOn] at tied
  obtain ⟨tags, _, units, numbers⟩ := tied
  cases p with
  | committed a =>
    cases q with
    | committed b => simp only [Issue.parkedTie, Nat.compare_eq_eq] at numbers; rw [numbers]
    | fresh => simp [Issue.parkedTie] at tags
  | fresh u i =>
    cases q with
    | committed => simp [Issue.parkedTie] at tags
    | fresh v j =>
      simp only [Issue.parkedTie, Nat.compare_eq_eq] at units numbers
      rw [breadth_tied units, numbers]

/-- Whether a place lies in the bucket (`scope`, `element`, `flow`), as a proposition. -/
def InBucket (place : ParkedPlace) (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) : Prop :=
  place.scope = scope ∧ place.element = element ∧ place.flow = flow

theorem inBucket_iff {place : ParkedPlace} {scope : ScopeOccurrenceId} {element : ElementId} {flow : FlowId} :
    place.inBucket scope element flow = true ↔ InBucket place scope element flow := by
  simp [ParkedPlace.inBucket, InBucket, and_assoc]

/-- Two places of one bucket compare by their ties, then by their occurrence keys. -/
theorem compare_bucket {a b : ParkedPlace} (scopes : a.scope = b.scope) (elements : a.element = b.element)
    (flows : a.flow = b.flow) : compare a b = (ParkedTie.compareTies a.tie b.tie).then (compare a.occurrence b.occurrence) := by
  show parkedOrder _ _ = _
  simp only [parkedOrder, compareLex, compareOn, scopes, elements, flows, Std.ReflCmp.compare_self, Ordering.eq_then]

/-- A bucket's lower bound lies below every place of the bucket that is no bound. -/
theorem bound_lt {scope : ScopeOccurrenceId} {element : ElementId} {flow : FlowId} {p : ParkedPlace}
    (bucket : InBucket p scope element flow) (tag : p.tie.tag ≠ 0) : compare (ParkedPlace.bucketEdge 0 scope element flow) p = .lt := by
  obtain ⟨rfl, rfl, rfl⟩ := bucket
  rw [compare_bucket (a := ParkedPlace.bucketEdge 0 p.scope p.element p.flow) (b := p) rfl rfl rfl]
  simp only [ParkedPlace.bucketEdge, ParkedTie.compareTies, compareLex, compareOn]
  rw [Nat.compare_eq_lt.mpr (Nat.pos_of_ne_zero tag)]
  rfl

/-- A bucket's upper bound lies above every place of the bucket below tag 3. -/
theorem lt_top {scope : ScopeOccurrenceId} {element : ElementId} {flow : FlowId} {p : ParkedPlace}
    (bucket : InBucket p scope element flow) (tag : p.tie.tag < 3) : compare p (ParkedPlace.bucketEdge 3 scope element flow) = .lt := by
  obtain ⟨rfl, rfl, rfl⟩ := bucket
  rw [compare_bucket (a := p) (b := ParkedPlace.bucketEdge 3 p.scope p.element p.flow) rfl rfl rfl]
  simp only [ParkedPlace.bucketEdge, ParkedTie.compareTies, compareLex, compareOn]
  rw [Nat.compare_eq_lt.mpr tag]
  rfl

/-- An arrival's place lies in its own bucket, with a tie of tag 1 or 2. -/
theorem ofArrival_bucket (rank : Nat) (occurrence : OccurrenceId) (flow : FlowId) :
    InBucket (ParkedPlace.ofArrival rank occurrence flow) occurrence.scope occurrence.element flow ∧
      (ParkedPlace.ofArrival rank occurrence flow).tie.tag ≠ 0 ∧ (ParkedPlace.ofArrival rank occurrence flow).tie.tag < 3 := by
  refine ⟨⟨rfl, rfl, rfl⟩, ?_, ?_⟩ <;> cases h : occurrence.ordinal <;> simp [ParkedPlace.ofArrival, Issue.parkedTie, h]

/-- The leading three components of two places in order: the scope occurrences, then elements, then flows, in order. -/
private theorem lead_le {a b : ParkedPlace} (le : compare a b ≠ .gt) :
    compare a.scope b.scope ≠ .gt ∧ (a.scope = b.scope → compare a.element.value b.element.value ≠ .gt ∧
      (a.element = b.element → compare a.flow.value b.flow.value ≠ .gt)) := by
  have le : parkedOrder a b ≠ .gt := le
  simp only [parkedOrder, compareLex, compareOn] at le
  refine ⟨RangeScopes.then_ne_gt le, fun scopes => ?_⟩
  simp only [scopes, Std.ReflCmp.compare_self, Ordering.eq_then] at le
  refine ⟨RangeScopes.then_ne_gt le, fun elements => ?_⟩
  simp only [elements, Std.ReflCmp.compare_self, Ordering.eq_then] at le
  exact RangeScopes.then_ne_gt le

/-- A place between two places of one bucket, bounds included, lies in the bucket: the order leads with the bucket. -/
theorem sandwich {scope : ScopeOccurrenceId} {element : ElementId} {flow : FlowId} {a p q : ParkedPlace}
    (low : InBucket a scope element flow) (high : InBucket q scope element flow) (ap : compare a p ≠ .gt)
    (pq : compare p q ≠ .gt) : InBucket p scope element flow := by
  obtain ⟨as, ae, af⟩ := low
  obtain ⟨qs, qe, qf⟩ := high
  obtain ⟨s1, rest1⟩ := lead_le ap
  obtain ⟨s2, rest2⟩ := lead_le pq
  rw [as] at s1 rest1
  rw [qs] at s2 rest2
  have ps : p.scope = scope := (RangeScopes.eq_of_le_le s1 s2).symm
  obtain ⟨e1, rest1⟩ := rest1 ps.symm
  obtain ⟨e2, rest2⟩ := rest2 ps
  rw [ae] at e1 rest1
  rw [qe] at e2 rest2
  have pe : p.element = element := by
    have := RangeScopes.eq_of_le_le e1 e2
    cases hp : p.element; cases element; simp_all
  have f1 := rest1 pe.symm
  have f2 := rest2 pe
  rw [af] at f1
  rw [qf] at f2
  have pf : p.flow = flow := by
    have := RangeScopes.eq_of_le_le f1 f2
    cases hp : p.flow; cases flow; simp_all
  exact ⟨ps, pe, pf⟩

/-- A place between two places of one scope occurrence, bounds included, lies in it. -/
theorem scope_between {scope : ScopeOccurrenceId} {a p q : ParkedPlace} (low : a.scope = scope) (high : q.scope = scope)
    (ap : compare a p ≠ .gt) (pq : compare p q ≠ .gt) : p.scope = scope := by
  have s1 := (lead_le ap).1
  have s2 := (lead_le pq).1
  rw [low] at s1
  rw [high] at s2
  exact (RangeScopes.eq_of_le_le s1 s2).symm

/-- Places in order have their scope occurrences in order: the order leads with the scope occurrence. -/
theorem scope_le {a b : ParkedPlace} (le : compare a b ≠ .gt) : compare a.scope b.scope ≠ .gt :=
  (lead_le le).1

/-- Places in order have their join slots in order: the order leads with the slot. -/
theorem slot_le {a b : ParkedPlace} (le : compare a b ≠ .gt) : compare a.slot b.slot ≠ .gt := by
  obtain ⟨scopes, rest⟩ := lead_le le
  show compareLex (compareOn (·.scope)) (compareOn (·.element.value)) a.slot b.slot ≠ .gt
  simp only [compareLex, compareOn, ParkedPlace.slot]
  cases h : compare a.scope b.scope with
  | lt => simp [Ordering.then]
  | gt => exact absurd h scopes
  | eq =>
    have := (rest (Std.LawfulEqOrd.eq_of_compare h)).1
    simpa [Ordering.then] using this

/-- A place above another outside its bucket lies above the other's bucket's upper bound. -/
theorem edge_lt_of_apart {a b : ParkedPlace} (lt : compare a b = .lt) (apart : ¬ InBucket b a.scope a.element a.flow) :
    compare (ParkedPlace.bucketEdge 3 a.scope a.element a.flow) b = .lt := by
  have lt : parkedOrder a b = .lt := lt
  show parkedOrder _ b = .lt
  simp only [parkedOrder, compareLex, compareOn, ParkedPlace.bucketEdge] at lt ⊢
  cases h1 : compare a.scope b.scope with
  | lt => rfl
  | gt => rw [h1] at lt; cases lt
  | eq =>
    rw [h1] at lt
    simp only [Ordering.eq_then] at lt ⊢
    cases h2 : compare a.element.value b.element.value with
    | lt => rfl
    | gt => rw [h2] at lt; cases lt
    | eq =>
      rw [h2] at lt
      simp only [Ordering.eq_then] at lt ⊢
      cases h3 : compare a.flow.value b.flow.value with
      | lt => rfl
      | gt => rw [h3] at lt; cases lt
      | eq =>
        exfalso
        apply apart
        have e2 : a.element.value = b.element.value := Std.LawfulEqOrd.eq_of_compare h2
        have e3 : a.flow.value = b.flow.value := Std.LawfulEqOrd.eq_of_compare h3
        refine ⟨(Std.LawfulEqOrd.eq_of_compare h1).symm, ?_, ?_⟩
        · cases ha : a.element; cases hb : b.element; simp_all
        · cases ha : a.flow; cases hb : b.flow; simp_all

/-- The places of one scope occurrence are one interval with its anchor. -/
theorem placeAt_interval (scope : ScopeOccurrenceId) :
    Range.Interval (ParkedPlace.bucketEdge 0 scope ⟨""⟩ ⟨""⟩) (·.scope == scope) := by
  intro a b c ha hc hab hbc
  have pa : a.scope = scope := by rcases ha with rfl | named <;> simp_all [ParkedPlace.bucketEdge]
  have pc : c.scope = scope := by rcases hc with rfl | named <;> simp_all [ParkedPlace.bucketEdge]
  have hab := (lead_le hab).1
  have hbc := (lead_le hbc).1
  rw [pa] at hab
  rw [pc] at hbc
  exact .inr (by simp [← RangeScopes.eq_of_le_le hab hbc])

/-- Cutting the places of each scope occurrence of `inside` as its key range is the filter by scope occurrence. -/
theorem index_eraseScopes (inside : List ScopeOccurrenceId) : ∀ index : ParkedIndex,
    inside.foldl ParkedIndex.clearScope index = index.filter fun place _ => !inside.contains place.scope := by
  induction inside with
  | nil => intro index; exact (Std.ExtTreeMap.filter_eq_self_iff.mpr fun _ _ => rfl).symm
  | cons scope rest ih =>
    intro index
    rw [List.foldl_cons, ih, ParkedIndex.clearScope, Range.eraseRange_eq_filter _ (placeAt_interval scope)]
    refine Std.ExtTreeMap.ext_getElem? fun k => ?_
    simp only [Std.ExtTreeMap.getElem?_filter']
    cases index[k]? with
    | none => rfl
    | some u => by_cases here : k.scope = scope <;> by_cases later : k.scope ∈ rest <;> simp [Option.filter, here, later]

/-- A walk for a live place finds one of the bucket whose arrival the map holds. -/
theorem firstLive_some {index : ParkedIndex} {parked : TreeMap OccurrenceId FlowId compare} {scope : ScopeOccurrenceId}
    {element : ElementId} {flow : FlowId} :
    ∀ (fuel : Nat) (cursor : ParkedPlace) {p : ParkedPlace},
      index.firstLive parked scope element flow fuel cursor = some p → p.live parked = true ∧ InBucket p scope element flow
  | 0, _, _, found => by cases found
  | fuel + 1, cursor, p, found => by
    unfold ParkedIndex.firstLive at found
    split at found
    · cases found
    · split at found
      · rename_i bucket
        split at found
        · cases found; exact ⟨by assumption, inBucket_iff.mp bucket⟩
        · exact firstLive_some fuel _ found
      · cases found

/-- The least place of a bucket: in the index, in the bucket, and no later than every place of the index above the
bucket's lower bound. -/
theorem first?_some {index : ParkedIndex} {scope : ScopeOccurrenceId} {element : ElementId} {flow : FlowId}
    {p : ParkedPlace} (found : index.first? scope element flow = some p) :
    (index[p]?).isSome = true ∧ InBucket p scope element flow ∧
      ∀ q, (index[q]?).isSome = true → compare (ParkedPlace.bucketEdge 0 scope element flow) q = .lt → compare p q ≠ .gt := by
  unfold ParkedIndex.first? at found
  obtain ⟨got, bucket⟩ := Option.filter_eq_some_iff.mp found
  obtain ⟨member, _, nearest⟩ := Range.getKeyGT?_some got
  exact ⟨member, inBucket_iff.mp bucket, nearest⟩

/-- An index holding a place of a bucket finds the bucket's least place. -/
theorem first?_isSome {index : ParkedIndex} {scope : ScopeOccurrenceId} {element : ElementId} {flow : FlowId}
    {q : ParkedPlace} (member : (index[q]?).isSome = true) (bucket : InBucket q scope element flow) (tag : q.tie.tag ≠ 0) :
    (index.first? scope element flow).isSome := by
  have above := bound_lt bucket tag
  unfold ParkedIndex.first?
  cases got : index.getKeyGT? (ParkedPlace.bucketEdge 0 scope element flow) with
  | none => exact absurd (Range.getKeyGT?_none got q member) (by simp [above])
  | some p =>
    obtain ⟨_, ap, nearest⟩ := Range.getKeyGT?_some got
    have inside := sandwich (a := ParkedPlace.bucketEdge 0 scope element flow) ⟨rfl, rfl, rfl⟩ bucket (by simp [ap])
      (nearest q member above)
    have inside : p.inBucket scope element flow = true := inBucket_iff.mpr inside
    simp [Option.filter, inside]

/-- The places of an index built from a parked map are its arrivals' at rank 0. -/
theorem parkedIndexOf_mem (parked : TreeMap OccurrenceId FlowId compare) (place : ParkedPlace) :
    ((parkedIndexOf parked)[place]?).isSome = true ↔
      ∃ occurrence flow, parked[occurrence]? = some flow ∧ place = ParkedPlace.ofArrival 0 occurrence flow := by
  unfold parkedIndexOf
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  suffices walk : ∀ (l : List (OccurrenceId × FlowId)) (index : ParkedIndex),
      ((l.foldl (fun index entry => index.insert (ParkedPlace.ofArrival 0 entry.1 entry.2) ()) index)[place]?).isSome = true ↔
        ((index[place]?).isSome = true ∨ ∃ entry ∈ l, place = ParkedPlace.ofArrival 0 entry.1 entry.2) by
    rw [walk]
    simp only [Std.ExtTreeMap.getElem?_empty, Option.isSome_none, Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨⟨occurrence, flow⟩, inside, rfl⟩
      exact ⟨occurrence, flow, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside, rfl⟩
    · rintro ⟨occurrence, flow, found, rfl⟩
      exact ⟨(occurrence, flow), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩
  intro l
  induction l with
  | nil => intro index; simp
  | cons entry rest ih =>
    intro index
    rw [List.foldl_cons, ih, Std.ExtTreeMap.getElem?_insert]
    constructor
    · rintro (held | ⟨other, inside, rfl⟩)
      · split at held
        · rename_i same
          exact .inr ⟨entry, List.mem_cons_self .., (Std.LawfulEqOrd.eq_of_compare same).symm⟩
        · exact .inl held
      · exact .inr ⟨other, List.mem_cons_of_mem _ inside, rfl⟩
    · rintro (held | ⟨other, inside, rfl⟩)
      · left; split <;> simp_all
      · rcases List.mem_cons.mp inside with rfl | later
        · left; simp [Std.ReflCmp.compare_self]
        · exact .inr ⟨other, later, rfl⟩

end Kernel.Laws.State
