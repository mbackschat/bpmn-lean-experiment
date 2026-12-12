module

public import Kernel.Laws.State.ReachKept

/-! # Laws of the parking order index (DC14, DC21)

`FeatureSlots.parkedIndex` holds exactly the rank-0 places of the parked arrivals (`ParkedIndexed`, a `WellFormed`
clause): every writer keeps it (`park_indexed`, `unpark_indexed`, `clear_indexed`, `renameParkedIndex_covers` for the
commit's renaming), the host's decode rebuilds it (`parkedIndexOf_restores`), and its bucket reads are the
filter-and-`leastBy` reads they replace: `leastParked_eq` under `orderInvariant`, `committedParked_or` for the committed
part under any unit order.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- An arrival's place names it. -/
theorem place_inj {v w : Parked} {r : Nat} (same : v.placeAt r = w.placeAt r) : v = w := by
  have occurrences : v.occurrence = w.occurrence := by
    simpa only [Laws.State.ofArrival_occurrence] using congrArg ParkedPlace.occurrence same
  have flows : v.flow = w.flow := by simpa only [Laws.State.ofArrival_flow] using congrArg ParkedPlace.flow same
  cases v; cases w; simp_all

/-- Two indexes covering one map are one. -/
theorem Covers.unique {i j : ParkedIndex} {m : ParkedMap} (a : Covers i m) (b : Covers j m) : i = j := by
  refine Std.ExtTreeMap.ext_getElem? fun p => ?_
  have same : (i[p]?).isSome = (j[p]?).isSome := Bool.eq_iff_iff.mpr ((a p).trans (b p).symm)
  cases hi : i[p]? <;> cases hj : j[p]? <;> simp_all

/-- The index built from a parked map covers it. -/
theorem parkedIndexOf_covers (m : ParkedMap) : Covers (parkedIndexOf m) m := by
  intro p
  rw [parkedIndexOf_mem]
  constructor
  · rintro ⟨o, f, found, rfl⟩; exact ⟨⟨o, f⟩, mem_parkedList.mpr found, rfl⟩
  · rintro ⟨w, inside, rfl⟩; exact ⟨w.occurrence, w.flow, mem_parkedList.mp inside, rfl⟩

/-- **The rebuild restores the index**: a state's parking order index rebuilt from its parked arrivals, as the host's
decode rebuilds it (`restoreIndexes`), is the index the state held wherever that index indexed them. -/
theorem parkedIndexOf_restores {s : State} (indexed : ParkedIndexed s) : parkedIndexOf s.slots.parkedMap = s.slots.parkedIndex :=
  (parkedIndexOf_covers _).unique indexed

/-- Parking keeps the index covering the map. -/
theorem park_covers {index : ParkedIndex} {parked : ParkedMap} (covers : Covers index parked) (w : Parked) :
    Covers (((parked[w.occurrence]?).elim index fun flow => index.erase (Parked.placeAt 0 ⟨w.occurrence, flow⟩)).insert
      (w.placeAt 0) ()) (parked.insert w.occurrence w.flow) := by
  intro p
  rw [Std.ExtTreeMap.getElem?_insert]
  constructor
  · intro member
    split at member
    · rename_i same
      exact ⟨w, mem_parkedList_insert.mpr (.inl rfl), (Std.LawfulEqOrd.eq_of_compare same).symm⟩
    · cases old : parked[w.occurrence]? with
      | none =>
        rw [old] at member
        obtain ⟨x, xIn, rfl⟩ := (covers p).mp member
        refine ⟨x, mem_parkedList_insert.mpr (.inr ⟨xIn, fun same => ?_⟩), rfl⟩
        have := mem_parkedList.mp xIn
        rw [same, old] at this; cases this
      | some f =>
        rw [old] at member
        simp only [Option.elim, Std.ExtTreeMap.getElem?_erase] at member
        split at member
        · cases member
        · rename_i notOld
          obtain ⟨x, xIn, rfl⟩ := (covers p).mp member
          refine ⟨x, mem_parkedList_insert.mpr (.inr ⟨xIn, fun same => notOld ?_⟩), rfl⟩
          have xf := mem_parkedList.mp xIn
          rw [same, old] at xf
          obtain ⟨xo, xfl⟩ := x
          simp only at same xf
          subst same
          cases xf
          exact Std.ReflCmp.compare_self
  · rintro ⟨x, xIn, rfl⟩
    rcases mem_parkedList_insert.mp xIn with rfl | ⟨old, ne⟩
    · simp [Std.ReflCmp.compare_self]
    · have ne' : compare (w.placeAt 0) (x.placeAt 0) ≠ .eq := fun eq =>
        ne (by simpa only [Laws.State.ofArrival_occurrence] using
          (congrArg ParkedPlace.occurrence (Std.LawfulEqOrd.eq_of_compare eq)).symm)
      simp only [ne', ite_false]
      cases o : parked[w.occurrence]? with
      | none => exact (covers _).mpr ⟨x, old, rfl⟩
      | some f =>
        simp only [Option.elim, Std.ExtTreeMap.getElem?_erase]
        have ne'' : compare (Parked.placeAt 0 ⟨w.occurrence, f⟩) (x.placeAt 0) ≠ .eq := fun eq =>
          ne (by simpa only [Laws.State.ofArrival_occurrence] using
          (congrArg ParkedPlace.occurrence (Std.LawfulEqOrd.eq_of_compare eq)).symm)
        simp only [ne'', ite_false]
        exact (covers _).mpr ⟨x, old, rfl⟩

theorem park_indexed {s : State} (indexed : ParkedIndexed s) (w : Parked) : ParkedIndexed (s.park w) := by
  rw [ParkedIndexed, park_eq]
  exact park_covers indexed w

theorem unpark_indexed {s : State} (indexed : ParkedIndexed s) (consumed : List Parked) : ParkedIndexed (s.unpark consumed) := by
  rw [ParkedIndexed, unpark_eq]
  simp only
  have erased := Range.foldl_erase_eq_filter ((State.unparkedOf s.slots.parkedMap consumed).map (·.placeAt 0)) s.slots.parkedIndex
  rw [List.foldl_map] at erased
  rw [erased]
  intro p
  rw [Std.ExtTreeMap.getElem?_filter']
  constructor
  · intro member
    cases v : s.slots.parkedIndex[p]? with
    | none => rw [v] at member; cases member
    | some u =>
      rw [v] at member
      simp only [Option.filter] at member
      split at member
      · rename_i kept
        obtain ⟨x, xIn, rfl⟩ := (indexed p).mp (by simp [v])
        refine ⟨x, mem_parkedList.mpr ?_, rfl⟩
        rw [Std.ExtTreeMap.getElem?_filter', mem_parkedList.mp xIn]
        simp only [Option.filter]
        split
        · rfl
        · rename_i taken
          exfalso
          simp only [Bool.not_eq_true', Bool.not_eq_false] at taken kept
          have gone : x ∈ State.unparkedOf s.slots.parkedMap consumed := mem_unparkedOf.mpr ⟨xIn, by simpa using taken⟩
          have : ((State.unparkedOf s.slots.parkedMap consumed).map (·.placeAt 0)).contains (x.placeAt 0) = true :=
            List.contains_iff_mem.mpr (List.mem_map_of_mem gone)
          rw [this] at kept; cases kept
      · cases member
  · rintro ⟨x, xIn, rfl⟩
    have xf := mem_parkedList.mp xIn
    rw [Std.ExtTreeMap.getElem?_filter'] at xf
    cases v : s.slots.parkedMap[x.occurrence]? with
    | none => rw [v] at xf; cases xf
    | some f =>
      rw [v] at xf
      simp only [Option.filter] at xf
      split at xf
      · rename_i keep
        cases xf
        obtain ⟨u, got⟩ := Option.isSome_iff_exists.mp ((indexed _).mpr ⟨x, mem_parkedList.mpr v, rfl⟩)
        rw [got]
        simp only [Option.filter]
        split
        · rfl
        · rename_i taken
          exfalso
          simp only [Bool.not_eq_true', Bool.not_eq_false, List.contains_iff_mem, List.mem_map] at taken
          obtain ⟨y, yGone, same⟩ := taken
          obtain rfl := place_inj same
          have := (mem_unparkedOf.mp yGone).2
          simp_all
      · cases xf

/-! ## The bucket reads -/

/-- **A scope occurrence's reach entries hold a flow's parked key exactly when an arrival waits on it there**
(`Feature.Flow.filled`): `Parked.reach` is the one producer of a parked key. -/
theorem parkedReach_iff {s : State} (counted : ReachCounted s) (scope : ScopeOccurrenceId) (flow : FlowId) :
    (s.reachIn.getD scope ∅).contains (.parked flow) = true ↔ ∃ w ∈ s.slots.parked, w.flow = flow ∧ w.occurrence.scope = scope := by
  rw [Std.ExtTreeMap.contains_iff_mem, counted.mem_iff, reachEntries_eq]
  simp only [List.mem_append, List.mem_flatMap]
  constructor
  · rintro ((((⟨t, _, ht⟩ | ⟨i, _, hi⟩) | ⟨c, _, hc⟩) | ⟨w, hw, hr⟩) | ⟨h, _, hh⟩)
    · cases t <;> simp [Laws.State.flowReach_flow, Laws.State.flowReach_begin] at ht
    · simp only [Laws.State.openItem_elementReach_def, Laws.State.openItem_reachKey_def] at hi
      split at hi <;> (try split at hi) <;> simp at hi
    · simp only [Laws.State.scopeOccurrence_elementReach_def] at hc; split at hc <;> simp at hc
    · simp only [Laws.State.parkedReach_def, List.mem_singleton, Prod.mk.injEq, ReachKey.parked.injEq] at hr
      exact ⟨w, hw, hr.2.symm, hr.1.symm⟩
    · simp [Laws.State.heldReach_def] at hh
  · rintro ⟨w, hw, rfl, rfl⟩
    exact .inl (.inr ⟨w, hw, by simp [Laws.State.parkedReach_def]⟩)

/-- A live place of a bucket names an arrival parked in the bucket's scope occurrence. -/
private theorem place_parked {s : State} {p : ParkedPlace} {scope : ScopeOccurrenceId} {element : ElementId}
    {flow : FlowId} (bucket : InBucket p scope element flow) (live : p.live s.slots.parkedMap = true) :
    { occurrence := p.occurrence, flow := p.flow : Parked } ∈ s.slots.parked ∧ p.occurrence.scope = scope := by
  simp only [Laws.State.live_def, Bool.and_eq_true, beq_iff_eq] at live
  exact ⟨mem_parkedList.mpr live.1, live.2.trans bucket.1⟩

/-- `State.leastParked` reads a parked arrival of the scope occurrence, whatever the index holds. -/
theorem leastParked_mem {s : State} {scope : ScopeOccurrenceId} {element : ElementId} {flow : FlowId} {w : Parked}
    (found : s.leastParked scope element flow = some w) : w ∈ s.slots.parked ∧ w.occurrence.scope = scope := by
  rw [leastParked_def] at found
  cases first : s.slots.parkedIndex.first? scope element flow with
  | none => rw [first] at found; cases found
  | some p =>
    rw [first] at found
    simp only [Option.filter] at found
    split at found
    · rename_i live
      simp only [Option.map_some, Option.some.injEq] at found
      subst found
      exact place_parked (first?_some first).2.1 live
    · cases found

/-- `State.freshParked` reads a parked arrival of the scope occurrence, whatever the record holds. -/
theorem freshParked_mem {s : State} {runs : ParkedIndex} {le : Issue → Issue → Bool} {scope : ScopeOccurrenceId}
    {element : ElementId} {flow : FlowId} {w : Parked} (found : s.freshParked runs le scope element flow = some w) :
    w ∈ s.slots.parked ∧ w.occurrence.scope = scope := by
  rw [freshParked_def] at found
  rcases pickStep_mem _ _ found with recorded | own
  · obtain ⟨p, walked, rfl⟩ := Option.map_eq_some_iff.mp recorded
    obtain ⟨live, bucket⟩ := firstLive_some _ _ walked
    exact place_parked bucket live
  · obtain ⟨_, kept⟩ := List.mem_filter.mp own
    simp only [Bool.and_eq_true, beq_iff_eq] at kept
    exact ⟨mem_parkedList.mpr (by rw [kept.1.1]; exact kept.2), kept.1.2⟩

/-- `State.committedParked` reads a parked arrival of the scope occurrence, whatever the index holds. -/
theorem committedParked_mem {s : State} {scope : ScopeOccurrenceId} {element : ElementId} {flow : FlowId} {w : Parked}
    (found : s.committedParked scope element flow = some w) : w ∈ s.slots.parked ∧ w.occurrence.scope = scope := by
  rw [committedParked_def] at found
  cases first : s.slots.parkedIndex.first? scope element flow with
  | none => rw [first] at found; cases found
  | some p =>
    rw [first] at found
    simp only [Option.filter] at found
    split at found
    · rename_i kept
      simp only [Option.map_some, Option.some.injEq] at found
      subst found
      simp only [Bool.and_eq_true] at kept
      exact place_parked (first?_some first).2.1 kept.2
    · cases found

/-- An arrival parked in a state's map whose place is `p`. -/
private theorem live_of {s : State} (indexed : ParkedIndexed s) {p : ParkedPlace} (member : (s.slots.parkedIndex[p]?).isSome = true) :
    ∃ w ∈ s.slots.parked, p = w.placeAt 0 ∧ p.live s.slots.parkedMap = true := by
  obtain ⟨w, inside, rfl⟩ := (indexed p).mp member
  refine ⟨w, inside, rfl, ?_⟩
  simp [Laws.State.live_def, mem_parkedList.mp inside, Parked.placeAt, Laws.State.ofArrival_def]

/-- The arrivals of one flow and scope occurrence are one bucket of the index, the flow's target the element. -/
private theorem filter_bucket {program : Program} {s : State} (targets : ParkedTargets program s.slots.parkedMap)
    {scope : ScopeOccurrenceId} {element : ElementId} {flow : FlowId} (target : program.target? flow = some element)
    {y : Parked} (inside : y ∈ s.slots.parked.filter fun w => w.flow == flow && w.occurrence.scope == scope) :
    y ∈ s.slots.parked ∧ InBucket (y.placeAt 0) scope element flow := by
  obtain ⟨listed, test⟩ := List.mem_filter.mp inside
  simp only [Bool.and_eq_true, beq_iff_eq] at test
  have aimed := (targets y listed).target
  rw [test.1, target] at aimed
  exact ⟨listed, by simpa only [Laws.State.ofArrival_scope] using test.2,
    by simpa only [Laws.State.ofArrival_element] using (Option.some.inj aimed).symm, by simpa only [Laws.State.ofArrival_flow] using test.1⟩

/-- Two arrivals of one bucket with one issue are one. -/
private theorem same_of_ordinal {s : State} {x y : Parked} (xIn : x ∈ s.slots.parked) (yIn : y ∈ s.slots.parked)
    (bucket : InBucket (x.placeAt 0) (y.placeAt 0).scope (y.placeAt 0).element (y.placeAt 0).flow)
    (ordinals : x.occurrence.ordinal = y.occurrence.ordinal) : x = y := by
  obtain ⟨scopes, elements, _⟩ := bucket
  have xf := mem_parkedList.mp xIn
  have yf := mem_parkedList.mp yIn
  rcases x with ⟨⟨xs, xe, xo⟩, xfl⟩
  rcases y with ⟨⟨ys, ye, yo⟩, yfl⟩
  simp only [Parked.placeAt, Laws.State.ofArrival_def] at scopes elements ordinals xf yf
  subst scopes elements ordinals
  rw [xf] at yf
  cases yf
  rfl

/-- **`State.leastParked` is the read it replaces**: over an index of the parked arrivals, each on its flow's target,
the least place of a flow's bucket is the arrival `Parked.leastBy` takes under breadth-first units, the
`orderInvariant` reading of `Feature.Flow.consumed`. -/
theorem leastParked_eq {program : Program} {s : State} (indexed : ParkedIndexed s)
    (targets : ParkedTargets program s.slots.parkedMap) {scope : ScopeOccurrenceId} {element : ElementId} {flow : FlowId}
    (target : program.target? flow = some element) :
    s.leastParked scope element flow = Parked.leastBy (Issue.notAfter UnitKey.breadth.val)
      (s.slots.parked.filter fun w => w.flow == flow && w.occurrence.scope == scope) := by
  generalize listed : s.slots.parked.filter (fun w => w.flow == flow && w.occurrence.scope == scope) = L
  have inL : ∀ y, y ∈ L ↔ y ∈ s.slots.parked ∧ y.flow = flow ∧ y.occurrence.scope = scope := fun y => by
    rw [← listed, List.mem_filter]; simp
  rw [leastParked_def]
  cases first : s.slots.parkedIndex.first? scope element flow with
  | none =>
    cases L with
    | nil => simp [leastBy_nil]
    | cons y rest =>
      have yIn : y ∈ y :: rest := List.mem_cons_self ..
      obtain ⟨yListed, yBucket⟩ := filter_bucket targets target (listed ▸ yIn)
      have yMember := (indexed _).mpr ⟨y, yListed, rfl⟩
      have := first?_isSome yMember yBucket (ofArrival_bucket 0 y.occurrence y.flow).2.1
      rw [first] at this; cases this
  | some p =>
    obtain ⟨member, pBucket, pLeast⟩ := first?_some first
    obtain ⟨w, wIn, rfl, live⟩ := live_of indexed member
    obtain ⟨scopes, elements, flows⟩ := pBucket
    have wL : w ∈ L := (inL w).mpr ⟨wIn, by simpa only [Laws.State.ofArrival_flow] using flows,
      by simpa only [Laws.State.ofArrival_scope] using scopes⟩
    simp only [Option.filter, live, ite_true, Option.map_some]
    have before : ∀ y ∈ L, compare (w.placeAt 0) (y.placeAt 0) ≠ .gt := fun y yL => by
      obtain ⟨yListed, yBucket⟩ := filter_bucket targets target (listed ▸ yL)
      exact pLeast _ ((indexed _).mpr ⟨y, yListed, rfl⟩) (bound_lt yBucket (ofArrival_bucket 0 y.occurrence y.flow).2.1)
    simp only [Laws.State.ofArrival_occurrence, Laws.State.ofArrival_flow]
    refine (leastBy_eq_of_strict wL (fun y yL => ?_) (fun y yL ne => ?_)).symm
    · have le := before y yL
      obtain ⟨_, yBucket⟩ := filter_bucket targets target (listed ▸ yL)
      rw [compare_bucket (scopes.trans yBucket.1.symm) (elements.trans yBucket.2.1.symm) (flows.trans yBucket.2.2.symm)] at le
      refine (tie_le _ _).mp fun gt => le ?_
      simp only [Parked.placeAt, Laws.State.ofArrival_def] at gt ⊢
      rw [gt]; rfl
    · cases h : Issue.notAfter UnitKey.breadth.val y.occurrence.ordinal w.occurrence.ordinal with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨yListed, yBucket⟩ := filter_bucket targets target (listed ▸ yL)
        have le := before y yL
        rw [compare_bucket (scopes.trans yBucket.1.symm) (elements.trans yBucket.2.1.symm) (flows.trans yBucket.2.2.symm)] at le
        have back := (tie_le _ _).mpr h
        have tied : ParkedTie.compareTies (w.occurrence.ordinal.parkedTie 0) (y.occurrence.ordinal.parkedTie 0) = .eq := by
          simp only [Parked.placeAt, Laws.State.ofArrival_def] at le
          cases t : ParkedTie.compareTies (w.occurrence.ordinal.parkedTie 0) (y.occurrence.ordinal.parkedTie 0)
          · rw [Std.OrientedCmp.eq_swap (cmp := ParkedTie.compareTies), t] at back; exact absurd rfl back
          · rfl
          · rw [t] at le; exact absurd rfl le
        exact ne (same_of_ordinal yListed wIn ⟨yBucket.1.trans scopes.symm, yBucket.2.1.trans elements.symm,
          yBucket.2.2.trans flows.symm⟩ (tie_eq tied).symm)

/-- **The committed read is the least under every unit order**: a committed least place of a flow's bucket is the arrival
`Parked.leastBy` takes under `Issue.notAfter units`, whatever `units`, since a committed position comes before every
fresh one; so `Feature.Flow.consumed`'s `declarationDepthFirst` read takes it before reading fresh positions. -/
theorem committedParked_or {program : Program} {s : State} (indexed : ParkedIndexed s)
    (targets : ParkedTargets program s.slots.parkedMap) {scope : ScopeOccurrenceId} {element : ElementId} {flow : FlowId}
    (target : program.target? flow = some element) (units : UnitKey → UnitKey → Ordering) :
    (s.committedParked scope element flow).or (Parked.leastBy (Issue.notAfter units)
      (s.slots.parked.filter fun w => w.flow == flow && w.occurrence.scope == scope)) =
      Parked.leastBy (Issue.notAfter units) (s.slots.parked.filter fun w => w.flow == flow && w.occurrence.scope == scope) := by
  generalize listed : s.slots.parked.filter (fun w => w.flow == flow && w.occurrence.scope == scope) = L
  have inL : ∀ y, y ∈ L ↔ y ∈ s.slots.parked ∧ y.flow = flow ∧ y.occurrence.scope = scope := fun y => by
    rw [← listed, List.mem_filter]; simp
  rw [committedParked_def]
  cases first : s.slots.parkedIndex.first? scope element flow with
  | none => rfl
  | some p =>
    simp only [Option.filter]
    split
    · rename_i kept
      simp only [Bool.and_eq_true, beq_iff_eq] at kept
      obtain ⟨tag, _⟩ := kept
      obtain ⟨member, pBucket, pLeast⟩ := first?_some first
      obtain ⟨w, wIn, rfl, _⟩ := live_of indexed member
      obtain ⟨scopes, elements, flows⟩ := pBucket
      have wL : w ∈ L := (inL w).mpr ⟨wIn, by simpa only [Laws.State.ofArrival_flow] using flows,
      by simpa only [Laws.State.ofArrival_scope] using scopes⟩
      obtain ⟨n, committed⟩ : ∃ n, w.occurrence.ordinal = .committed n := by
        cases h : w.occurrence.ordinal with
        | committed n => exact ⟨n, rfl⟩
        | fresh u i => simp [Parked.placeAt, Laws.State.ofArrival_def, Laws.State.parkedTie_fresh, h] at tag
      simp only [Option.map_some]
      have before : ∀ y ∈ L, (∃ m, y.occurrence.ordinal = .committed m ∧ n ≤ m) ∨ ∃ u i, y.occurrence.ordinal = .fresh u i :=
        fun y yL => by
          obtain ⟨yListed, yBucket⟩ := filter_bucket targets target (listed ▸ yL)
          have le := pLeast _ ((indexed _).mpr ⟨y, yListed, rfl⟩) (bound_lt yBucket (ofArrival_bucket 0 y.occurrence y.flow).2.1)
          rw [compare_bucket (scopes.trans yBucket.1.symm) (elements.trans yBucket.2.1.symm) (flows.trans yBucket.2.2.symm)] at le
          cases h : y.occurrence.ordinal with
          | fresh u i => exact .inr ⟨u, i, rfl⟩
          | committed m =>
            refine .inl ⟨m, rfl, ?_⟩
            simp only [Parked.placeAt, Laws.State.ofArrival_def, committed, h, Laws.State.parkedTie_committed, Laws.State.compareTies_def, compareLex,
              compareOn, Std.ReflCmp.compare_self, Ordering.eq_then] at le
            refine Nat.le_of_not_lt fun gt => le ?_
            rw [Nat.compare_eq_gt.mpr gt]
            rfl
      simp only [Laws.State.ofArrival_occurrence, Laws.State.ofArrival_flow]
      refine (leastBy_eq_of_strict wL (fun y yL => ?_) (fun y yL ne => ?_)).symm
      · rcases before y yL with ⟨m, ym, nm⟩ | ⟨u, i, yf⟩
        · simp [committed, ym, nm]
        · simp [committed, yf]
      · rcases before y yL with ⟨m, ym, nm⟩ | ⟨u, i, yf⟩
        · rw [committed, ym, notAfter_committed]
          simp only [decide_eq_false_iff_not, Nat.not_le]
          refine Nat.lt_of_le_of_ne nm fun same => ne ?_
          subst same
          obtain ⟨yListed, yBucket⟩ := filter_bucket targets target (listed ▸ yL)
          exact same_of_ordinal yListed wIn ⟨yBucket.1.trans scopes.symm, yBucket.2.1.trans elements.symm,
            yBucket.2.2.trans flows.symm⟩ (ym.trans committed.symm)
        · simp [committed, yf]
    · rfl

end Kernel.Laws.State
