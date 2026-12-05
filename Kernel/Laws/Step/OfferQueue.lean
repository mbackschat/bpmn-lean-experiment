module

public import Kernel.Step.OfferQueue
public import Kernel.Laws.Step.OfferSlots
public import Kernel.Laws.Step.OfferSkip
import all Kernel.Step.OfferQueue
import Kernel.Laws.Hooks

/-! # Laws of the step function: the offer queue (DC21)

`Step.reofferIndexed` reads `Step.reoffer?`'s offer off the offer queue the settle record carries
(`reofferIndexed_eq`) while the queue covers the closure's state (`Covered`): every join slot it neither holds nor has
pending is refused, and each slot it holds sits at its place unless it is pending. The read first marks the pending slots
(`markPending_covered`), so every join slot it does not hold is refused. The walk
offers the queue's live places in order (`sweep_spec`), which is the order `Step.offerKeys` sorts the slots in
(`offerKeys_sorted`), and skips only refused slots, which `reoffer?` would skip too (`firstOf_filter`). This is the
one module that sees `Kernel.Step.OfferQueue`'s bodies. Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

instance : Std.LawfulEqOrd OfferPlace where
  eq_of_compare {a b} h := by
    change offerOrder a b = .eq at h
    unfold offerOrder at h
    rw [compareLex_eq_eq, compareLex_eq_eq, compareLex_eq_eq, compareLex_eq_eq] at h
    obtain ⟨tags, ranks, rest⟩ := h
    obtain ⟨units, numbers, slots⟩ := rest
    have tags : a.tag = b.tag := Std.LawfulEqOrd.eq_of_compare tags
    have ranks : a.rank = b.rank := Std.LawfulEqOrd.eq_of_compare ranks
    have units : a.unit = b.unit := Std.LawfulEqOrd.eq_of_compare units
    have numbers : a.number = b.number := Std.LawfulEqOrd.eq_of_compare numbers
    have slots : a.slot = b.slot := Std.LawfulEqOrd.eq_of_compare slots
    cases a; cases b
    simp_all

/-- Offering the join slot `slot`: nothing when it holds no arrival, else `offerParked` of the arrival it is offered. -/
abbrev slotTry (hooks : Hooks) (ctx : Ctx) (state : State) (slot : SlotKey) :
    Except Failure (Option (ElementId × ScopeOccurrenceId × OccurrenceId × State)) :=
  (slotPick ctx state slot).elim (.ok none) fun w => offerParked hooks ctx state w [w]

/-- The queue's live places, in order: each the place its slot holds. -/
def live (queue : OfferQueue) : List OfferPlace :=
  queue.places.keys.filter fun p => decide (queue.dirty[p.slot]? = some p)

/-- What the offer queue `queue` keeps of `state` under the run log `log`: every join slot whose scope occurrence is
not pending and that it does not hold is refused, and each slot it holds sits at a place it keeps, its place when the
slot is a join slot whose scope occurrence is not pending. -/
structure Covered (hooks : Hooks) (ctx : Ctx) (log : RunLog) (state : State) (queue : OfferQueue) : Prop where
  refused : ∀ slot ∈ joinSlots state, slot.scope ∉ queue.pending → queue.dirty[slot]? = none →
    slotTry hooks ctx state slot = .ok none
  placed : ∀ slot p, queue.dirty[slot]? = some p → p.slot = slot ∧ queue.places.contains p = true ∧
    (slot ∈ joinSlots state → slot.scope ∉ queue.pending → p = offerPlace ctx log state slot)

theorem mem_live {queue : OfferQueue} {p : OfferPlace} :
    p ∈ live queue ↔ queue.places.contains p = true ∧ queue.dirty[p.slot]? = some p := by
  unfold live
  rw [List.mem_filter, Std.ExtTreeMap.mem_keys, Std.ExtTreeMap.mem_iff_contains, decide_eq_true_eq]

theorem live_sorted (queue : OfferQueue) : (live queue).Pairwise (fun a b => compare a b = .lt) :=
  Std.ExtTreeMap.ordered_keys.filter _

theorem lt_irrefl' {α : Type} [Ord α] [Std.ReflOrd α] (a : α) : ¬ compare a a = .lt := by
  have self : compare a a = .eq := Std.ReflCmp.compare_self
  rw [self]; simp

theorem lt_asymm' {α : Type} [Ord α] [Std.OrientedOrd α] (a b : α) : compare a b = .lt → ¬ compare b a = .lt := by
  intro ab ba
  have swap : compare b a = (compare a b).swap := Std.OrientedCmp.eq_swap
  rw [swap, ab] at ba
  cases ba

/-- Dropping a stale place leaves the live places. -/
theorem live_stale {queue : OfferQueue} {p : OfferPlace} (stale : ¬ queue.dirty[p.slot]? = some p) :
    live { queue with places := queue.places.erase p } = live queue := by
  refine eq_of_sorted (r := fun a b => compare a b = .lt) lt_irrefl' lt_asymm' (live_sorted _) (live_sorted _) fun x => ?_
  rw [mem_live, mem_live, Std.ExtTreeMap.contains_erase]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  constructor
  · exact fun ⟨⟨_, inside⟩, liveX⟩ => ⟨inside, liveX⟩
  · refine fun ⟨inside, liveX⟩ => ⟨⟨fun same => ?_, inside⟩, liveX⟩
    obtain rfl := Std.LawfulEqOrd.eq_of_compare same
    exact stale liveX

/-- The least place, when live, heads the live places, before those of the queue without it and its slot. -/
theorem live_cons {queue : OfferQueue} {p : OfferPlace} (least : queue.places.minKey? = some p)
    (liveP : queue.dirty[p.slot]? = some p) :
    live queue = p :: live { queue with places := queue.places.erase p, dirty := queue.dirty.erase p.slot } := by
  obtain ⟨pMem, below⟩ := Std.ExtTreeMap.minKey?_eq_some_iff_mem_and_forall.mp least
  have member : ∀ x, x ∈ live { queue with places := queue.places.erase p, dirty := queue.dirty.erase p.slot } ↔
      x ∈ live queue ∧ x ≠ p := fun x => by
    rw [mem_live, mem_live, Std.ExtTreeMap.contains_erase, Std.ExtTreeMap.getElem?_erase]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨⟨apart, inside⟩, liveX⟩
      by_cases slot : compare p.slot x.slot = .eq
      · rw [ite_eq_left slot] at liveX; cases liveX
      · rw [ite_eq_right slot] at liveX
        exact ⟨⟨inside, liveX⟩, fun same => apart (by rw [same]; exact Std.ReflCmp.compare_self)⟩
    · rintro ⟨⟨inside, liveX⟩, apart⟩
      have slot : ¬ compare p.slot x.slot = .eq := fun same => by
        have := Std.LawfulEqOrd.eq_of_compare same
        rw [← this, liveP] at liveX
        exact apart (Option.some.inj liveX).symm
      refine ⟨⟨fun same => apart (Std.LawfulEqOrd.eq_of_compare same).symm, inside⟩, ?_⟩
      rw [ite_eq_right slot]; exact liveX
  refine eq_of_sorted (r := fun a b => compare a b = .lt) lt_irrefl' lt_asymm' (live_sorted _)
    (List.pairwise_cons.mpr ⟨fun x inside => ?_, live_sorted _⟩) fun x => ?_
  · obtain ⟨liveX, apart⟩ := (member x).mp inside
    have le := below x (Std.ExtTreeMap.mem_iff_contains.mpr (mem_live.mp liveX).1)
    cases h : compare p x with
    | lt => rfl
    | eq => exact absurd (Std.LawfulEqOrd.eq_of_compare h).symm apart
    | gt => rw [h] at le; cases le
  · rw [List.mem_cons, member]
    constructor
    · intro liveX
      by_cases same : x = p
      · exact .inl same
      · exact .inr ⟨liveX, same⟩
    · rintro (rfl | ⟨liveX, _⟩)
      · exact mem_live.mpr ⟨Std.ExtTreeMap.contains_minKey? least, liveP⟩
      · exact liveX

theorem covered_stale {hooks : Hooks} {ctx : Ctx} {log : RunLog} {state : State} {queue : OfferQueue} {p : OfferPlace}
    (covered : Covered hooks ctx log state queue) (stale : ¬ queue.dirty[p.slot]? = some p) :
    Covered hooks ctx log state { queue with places := queue.places.erase p } := by
  refine ⟨covered.refused, fun slot q dirty => ?_⟩
  obtain ⟨named, inside, placed⟩ := covered.placed slot q dirty
  refine ⟨named, ?_, placed⟩
  rw [Std.ExtTreeMap.contains_erase, inside, Bool.and_true, bne_iff_ne, ne_eq]
  intro same
  obtain rfl := Std.LawfulEqOrd.eq_of_compare same
  rw [named] at stale
  exact stale dirty

theorem covered_drop {hooks : Hooks} {ctx : Ctx} {log : RunLog} {state : State} {queue : OfferQueue} {p : OfferPlace}
    (covered : Covered hooks ctx log state queue) (refused : slotTry hooks ctx state p.slot = .ok none) :
    Covered hooks ctx log state { queue with places := queue.places.erase p, dirty := queue.dirty.erase p.slot } := by
  refine ⟨fun slot inside unpending dirty => ?_, fun slot q dirty => ?_⟩
  · simp only [Std.ExtTreeMap.getElem?_erase] at dirty
    by_cases same : compare p.slot slot = .eq
    · rw [← Std.LawfulEqOrd.eq_of_compare same]; exact refused
    · rw [ite_eq_right same] at dirty; exact covered.refused slot inside unpending dirty
  · simp only [Std.ExtTreeMap.getElem?_erase] at dirty
    by_cases same : compare p.slot slot = .eq
    · rw [ite_eq_left same] at dirty; cases dirty
    · rw [ite_eq_right same] at dirty
      obtain ⟨named, inside, placed⟩ := covered.placed slot q dirty
      refine ⟨named, ?_, placed⟩
      rw [Std.ExtTreeMap.contains_erase, inside, Bool.and_true, bne_iff_ne, ne_eq]
      intro eq
      obtain rfl := Std.LawfulEqOrd.eq_of_compare eq
      rw [named] at same
      exact same Std.ReflCmp.compare_self

/-- **The walk offers the queue's live places in order**, the first that fires or fails ending it, and leaves a queue
that covers the state as the one it started from. -/
theorem sweep_spec {hooks : Hooks} {ctx : Ctx} {log : RunLog} {state : State} :
    ∀ (fuel : Nat) (queue : OfferQueue), queue.places.size ≤ fuel → Covered hooks ctx log state queue →
      (OfferQueue.sweep hooks ctx state fuel queue).1 = firstOf (fun p => slotTry hooks ctx state p.slot) (live queue) ∧
        Covered hooks ctx log state (OfferQueue.sweep hooks ctx state fuel queue).2
  | 0, queue, size, covered => by
    have empty : queue.places = ∅ :=
      Std.ExtTreeMap.isEmpty_iff.mp (by rw [Std.ExtTreeMap.isEmpty_eq_size_beq_zero]; simp; omega)
    refine ⟨?_, covered⟩
    simp [OfferQueue.sweep, live, empty, Std.ExtTreeMap.keys_eq_nil_iff.mpr rfl, firstOf_nil]
  | fuel + 1, queue, size, covered => by
    unfold OfferQueue.sweep
    cases least : queue.places.minKey? with
    | none =>
      have empty : queue.places = ∅ := Std.ExtTreeMap.minKey?_eq_none_iff.mp least
      exact ⟨by simp [live, empty, Std.ExtTreeMap.keys_eq_nil_iff.mpr rfl, firstOf_nil], covered⟩
    | some p =>
      have pIn := Std.ExtTreeMap.contains_minKey? least
      have smaller : (queue.places.erase p).size ≤ fuel := by
        rw [Std.ExtTreeMap.size_erase, pIn]; simp only [ite_true]; omega
      dsimp only
      by_cases liveP : queue.dirty[p.slot]? = some p
      · have keep : ¬ (queue.dirty[p.slot]? != some p) = true := by simp [liveP]
        rw [ite_eq_right keep, live_cons least liveP]
        have walkOn := fun (refused : slotTry hooks ctx state p.slot = .ok none) =>
          sweep_spec fuel { queue with places := queue.places.erase p, dirty := queue.dirty.erase p.slot } smaller
            (covered_drop covered refused)
        cases picked : slotPick ctx state p.slot with
        | none =>
          have refused : slotTry hooks ctx state p.slot = .ok none := by simp [slotTry, picked]
          dsimp only
          rw [firstOf_cons_none (f := fun p : OfferPlace => slotTry hooks ctx state p.slot) _ refused]
          exact walkOn refused
        | some w =>
          dsimp only
          cases offered : offerParked hooks ctx state w [w] with
          | error e =>
            have tried : slotTry hooks ctx state p.slot = .error e := by simp [slotTry, picked, offered]
            refine ⟨?_, covered⟩
            exact ((firstOf_cons_found (f := fun p : OfferPlace => slotTry hooks ctx state p.slot) _
              (fun h => by have h' : slotTry hooks ctx state p.slot = .ok none := h; rw [tried] at h'; cases h')).trans
              tried).symm
          | ok o =>
            cases o with
            | none =>
              have refused : slotTry hooks ctx state p.slot = .ok none := by simp [slotTry, picked, offered]
              dsimp only
              rw [firstOf_cons_none (f := fun p : OfferPlace => slotTry hooks ctx state p.slot) _ refused]
              exact walkOn refused
            | some b =>
              have tried : slotTry hooks ctx state p.slot = .ok (some b) := by simp [slotTry, picked, offered]
              refine ⟨?_, covered⟩
              exact ((firstOf_cons_found (f := fun p : OfferPlace => slotTry hooks ctx state p.slot) _
                (fun h => by have h' : slotTry hooks ctx state p.slot = .ok none := h; rw [tried] at h'; cases h')).trans
                tried).symm
      · have drop : (queue.dirty[p.slot]? != some p) = true := by simp [liveP]
        rw [ite_eq_left drop, ← live_stale liveP]
        exact sweep_spec fuel { queue with places := queue.places.erase p } smaller (covered_stale covered liveP)

/-! ## The order of the places -/

theorem offerOrder_slot {t r n : Nat} {u : UnitKey} {k k' : SlotKey} :
    compare (OfferPlace.mk t r u n k) (OfferPlace.mk t r u n k') = compare k k' := by
  change offerOrder _ _ = _
  simp only [offerOrder, compareLex, compareOn, Std.ReflCmp.compare_self]
  rfl

theorem then_lt {o o' : Ordering} (first : o = .lt ∨ (o = .eq ∧ o' = .lt)) : o.then o' = .lt := by
  rcases first with rfl | ⟨rfl, rfl⟩ <;> rfl

theorem nat_then_lt {a b : Nat} {o : Ordering} (le : a ≤ b) (tie : b ≤ a → o = .lt) : (compare a b).then o = .lt := by
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · exact then_lt (.inl (Nat.compare_eq_lt.mpr lt))
  · exact then_lt (.inr ⟨Std.ReflCmp.compare_self, tie (Nat.le_refl _)⟩)

/-- The place `offerPlace` gives under `declarationDepthFirst` a slot whose order position is `issue`. -/
@[expose] def placeOf (log : RunLog) (issue : Issue) (slot : SlotKey) : OfferPlace :=
  match issue with
  | .committed ordinal => ⟨1, 0, .ofRoot .seed, ordinal, slot⟩
  | .fresh unit index => ⟨2, (orderKey log unit 0).1, unit, index, slot⟩

theorem offerPlace_ddf {ctx : Ctx} {log : RunLog} {state : State} {slot : SlotKey}
    (schedule : ctx.program.options.branchSchedule = .declarationDepthFirst) :
    offerPlace ctx log state slot = placeOf log (slotPosition ctx state slot) slot := by
  unfold offerPlace placeOf
  rw [schedule]
  rfl

theorem offerPlace_oi {ctx : Ctx} {log : RunLog} {state : State} {slot : SlotKey}
    (schedule : ctx.program.options.branchSchedule = .orderInvariant) :
    offerPlace ctx log state slot = ⟨0, 0, .ofRoot .seed, 0, slot⟩ := by
  unfold offerPlace
  rw [schedule]

/-- Under `declarationDepthFirst` two slots' places come in the order of their positions, and of the slots where the
positions tie (`Issue.notAfter` under `issuerOrder`). -/
theorem place_lt_ddf {log : RunLog} {p q : Issue} {k k' : SlotKey}
    (le : Issue.notAfter (issuerOrder .declarationDepthFirst log) p q = true)
    (tie : Issue.notAfter (issuerOrder .declarationDepthFirst log) q p = true → compare k k' = .lt) :
    compare (placeOf log p k) (placeOf log q k') = .lt := by
  change offerOrder _ _ = _
  unfold placeOf
  simp only [orderKey_fst]
  cases p with
  | committed a =>
    cases q with
    | committed b =>
      simp only [Laws.State.notAfter_committed, Laws.State.notAfter_committed_fresh, Laws.State.notAfter_fresh_committed, Laws.State.notAfter_fresh_fresh, decide_eq_true_eq] at le tie
      simp only [offerOrder, compareLex, compareOn, Std.ReflCmp.compare_self]
      exact nat_then_lt le tie
    | fresh v j => rfl
  | fresh u i =>
    cases q with
    | committed b => simp [Laws.State.notAfter_committed, Laws.State.notAfter_committed_fresh, Laws.State.notAfter_fresh_committed, Laws.State.notAfter_fresh_fresh] at le
    | fresh v j =>
      simp only [Laws.State.notAfter_committed, Laws.State.notAfter_committed_fresh, Laws.State.notAfter_fresh_committed, Laws.State.notAfter_fresh_fresh, Laws.Step.issuerOrder_orderInvariant, Laws.Step.issuerOrder_declarationDepthFirst, compareLex, compareOn, orderKey_fst] at le tie
      simp only [offerOrder, compareLex, compareOn, Std.ReflCmp.compare_self]
      cases ranks : compare (log.runPosition u) (log.runPosition v) with
      | lt => rfl
      | gt => simp [ranks, Ordering.then] at le
      | eq =>
        simp only [ranks] at le ⊢
        cases units : compare u v with
        | lt => rfl
        | gt => simp [units] at le
        | eq =>
          obtain rfl := Std.LawfulEqOrd.eq_of_compare units
          have le : i ≤ j := by simpa [units, Ordering.then] using le
          simp only [Std.ReflCmp.compare_self, Ordering.then, decide_eq_true_eq] at tie
          exact nat_then_lt le tie

/-- `Step.offerKeys` lists the join slots. -/
theorem mem_offerKeys {ctx : Ctx} {state : State} {slot : SlotKey} : slot ∈ offerKeys ctx state ↔ slot ∈ joinSlots state := by
  rw [offerKeys_def]
  split
  · constructor
    · intro inside
      obtain ⟨pair, member, rfl⟩ := List.mem_map.mp inside
      obtain ⟨k, kIn, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp member)
      exact kIn
    · intro member
      exact List.mem_map.mpr ⟨(slot, slotPosition ctx state slot),
        List.mem_mergeSort.mpr (List.mem_map.mpr ⟨slot, member, rfl⟩), rfl⟩
  · exact Iff.rfl

/-- **`Step.offerKeys` lists the join slots in the order of their places.** -/
theorem offerKeys_sorted {ctx : Ctx} {log : RunLog} {state : State} (tagged : Tagged state.slots.parkedIndex)
    (issuers : ctx.issuerOrder = issuerOrder ctx.program.options.branchSchedule log) :
    (offerKeys ctx state).Pairwise
      (fun a b => compare (offerPlace ctx log state a) (offerPlace ctx log state b) = .lt) := by
  rw [offerKeys_def]
  cases schedule : ctx.program.options.branchSchedule with
  | orderInvariant =>
    simp only
    exact (joinSlots_sorted tagged).imp fun lt => by
      rw [offerPlace_oi schedule, offerPlace_oi schedule, offerOrder_slot]; exact lt
  | declarationDepthFirst =>
    rw [schedule] at issuers
    simp only
    have le_eq : ∀ p q, ctx.positionLe p q = Issue.notAfter (issuerOrder .declarationDepthFirst log) p q := fun p q => by
      simp only [Laws.Hooks.positionLe_eq, issuers]
    have sorted := mergeSort_lex (le := fun a b : SlotKey × Issue => ctx.positionLe a.2 b.2)
      (l := (joinSlots state).map fun slot => (slot, slotPosition ctx state slot))
      (r := fun a b => compare a.1 b.1 = .lt)
      (fun a b c ab bc => by
        simp only [le_eq] at ab bc ⊢
        exact notAfter_trans ab bc)
      (fun a b => by
        simp only [le_eq]
        rcases notAfter_total (units := issuerOrder .declarationDepthFirst log) a.2 b.2 with h | h <;> simp [h])
      (fun a => lt_irrefl' a.1)
      (List.pairwise_map.mpr (joinSlots_sorted tagged))
    refine List.pairwise_map.mpr (sorted.imp_of_mem fun {a b} aIn bIn ⟨ab, ba⟩ => ?_)
    obtain ⟨ka, _, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp aIn)
    obtain ⟨kb, _, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp bIn)
    simp only [le_eq] at ab ba
    rw [offerPlace_ddf schedule, offerPlace_ddf schedule]
    exact place_lt_ddf ab ba

/-! ## The read off the queue -/

/-- **The walk's offer is `Step.reoffer?`'s** from a queue that covers the state. -/
theorem firstOf_live_eq {hooks : Hooks} {ctx : Ctx} {log : RunLog} {state : State} {queue : OfferQueue}
    (tagged : Tagged state.slots.parkedIndex) (issuers : ctx.issuerOrder = issuerOrder ctx.program.options.branchSchedule log)
    (covered : Covered hooks ctx log state queue) (clear : queue.pending = []) :
    firstOf (fun p => slotTry hooks ctx state p.slot) (live queue) = reoffer? hooks ctx state := by
  rw [reoffer?_def, offerSlots_def, firstOf_filterMap (slotPick ctx state)]
  change firstOf (fun p : OfferPlace => slotTry hooks ctx state p.slot) (live queue) =
    firstOf (slotTry hooks ctx state) (offerKeys ctx state)
  rw [show firstOf (fun p : OfferPlace => slotTry hooks ctx state p.slot) (live queue) =
      firstOf (slotTry hooks ctx state) ((live queue).map (·.slot)) from (firstOf_map _ _ _).symm]
  rw [firstOf_filter (slotTry hooks ctx state) (fun k => decide (k ∈ joinSlots state)) _ (fun k _ outside => by
      have : slotPick ctx state k = none := by
        cases picked : slotPick ctx state k with
        | none => rfl
        | some _ => exact absurd (slotPick_joinSlots tagged picked) (by simpa using outside)
      simp [slotTry, this]),
    firstOf_filter (slotTry hooks ctx state)
      (fun k => (queue.dirty[k]?).isSome) (offerKeys ctx state) (fun k inside unmarked =>
        covered.refused k (mem_offerKeys.mp inside) (by rw [clear]; exact List.not_mem_nil) (by
          cases h : queue.dirty[k]? with
          | none => rfl
          | some _ => simp [h] at unmarked))]
  congr 1
  refine (eq_of_sorted (r := fun a b => compare (offerPlace ctx log state a) (offerPlace ctx log state b) = .lt)
    (fun a => lt_irrefl' _) (fun a b => lt_asymm' _ _) ((offerKeys_sorted tagged issuers).filter _) ?_ fun k => ?_).symm
  · rw [List.filter_map]
    refine List.pairwise_map.mpr (((live_sorted queue).filter _).imp_of_mem fun {a b} aIn bIn lt => ?_)
    obtain ⟨aLive, aJoin⟩ := List.mem_filter.mp aIn
    obtain ⟨bLive, bJoin⟩ := List.mem_filter.mp bIn
    have aPlace := (covered.placed a.slot a (mem_live.mp aLive).2).2.2 (by simpa using aJoin) (by rw [clear]; exact List.not_mem_nil)
    have bPlace := (covered.placed b.slot b (mem_live.mp bLive).2).2.2 (by simpa using bJoin) (by rw [clear]; exact List.not_mem_nil)
    rw [← aPlace, ← bPlace]
    exact lt
  · simp only [List.mem_filter, List.mem_map, mem_offerKeys, decide_eq_true_eq, Option.isSome_iff_exists]
    constructor
    · rintro ⟨join, p, dirty⟩
      obtain ⟨named, inside, _⟩ := covered.placed k p dirty
      exact ⟨⟨p, mem_live.mpr ⟨inside, named ▸ dirty⟩, named⟩, join⟩
    · rintro ⟨⟨p, liveP, rfl⟩, join⟩
      exact ⟨join, p, (mem_live.mp liveP).2⟩

/-- Marking slots puts each at its place and keeps every other slot and place. -/
theorem marks_spec (ctx : Ctx) (log : RunLog) (state : State) :
    ∀ (slots : List SlotKey) (queue : OfferQueue),
      (slots.foldl (OfferQueue.mark ctx log state) queue).pending = queue.pending ∧
      (∀ k ∈ slots, (slots.foldl (OfferQueue.mark ctx log state) queue).dirty[k]? = some (offerPlace ctx log state k)) ∧
      (∀ k, k ∉ slots → (slots.foldl (OfferQueue.mark ctx log state) queue).dirty[k]? = queue.dirty[k]?) ∧
      ∀ x, queue.places.contains x = true ∨ (∃ k ∈ slots, x = offerPlace ctx log state k) →
        (slots.foldl (OfferQueue.mark ctx log state) queue).places.contains x = true
  | [], queue => by simp
  | a :: rest, queue => by
    obtain ⟨pending, marked, kept, places⟩ := marks_spec ctx log state rest (OfferQueue.mark ctx log state queue a)
    simp only [List.foldl_cons]
    refine ⟨pending, fun k inside => ?_, fun k outside => ?_, fun x held => places x ?_⟩
    · by_cases later : k ∈ rest
      · exact marked k later
      · rw [kept k later]
        obtain rfl := (List.mem_cons.mp inside).resolve_right later
        simp [OfferQueue.mark, Std.ReflCmp.compare_self]
    · rw [kept k fun later => outside (.tail _ later)]
      simp only [OfferQueue.mark, Std.ExtTreeMap.getElem?_insert]
      have apart : ¬ compare a k = .eq := fun same => outside (Std.LawfulEqOrd.eq_of_compare same ▸ .head _)
      rw [ite_eq_right apart]
    · simp only [OfferQueue.mark, Std.ExtTreeMap.contains_insert]
      rcases held with old | ⟨k, inside, rfl⟩
      · exact .inl (by simp [old])
      · rcases List.mem_cons.mp inside with rfl | later
        · exact .inl (by simp [Std.ReflCmp.compare_self])
        · exact .inr ⟨k, later, rfl⟩

/-- Marking slots keeps no place it did not hold or mark. -/
theorem marks_places (ctx : Ctx) (log : RunLog) (state : State) :
    ∀ (slots : List SlotKey) (queue : OfferQueue) (x : OfferPlace),
      (slots.foldl (OfferQueue.mark ctx log state) queue).places.contains x = true →
        queue.places.contains x = true ∨ ∃ k ∈ slots, x = offerPlace ctx log state k
  | [], _, _, held => .inl held
  | a :: rest, queue, x, held => by
    rcases marks_places ctx log state rest _ x held with old | ⟨k, inside, rfl⟩
    · simp only [OfferQueue.mark, Std.ExtTreeMap.contains_insert, Bool.or_eq_true, beq_iff_eq] at old
      rcases old with same | old
      · exact .inr ⟨a, .head _, (Std.LawfulEqOrd.eq_of_compare same).symm⟩
      · exact .inl old
    · exact .inr ⟨k, .tail _ inside, rfl⟩

/-- A slot's place names it. -/
theorem offerPlace_slot (ctx : Ctx) (log : RunLog) (state : State) (slot : SlotKey) :
    (offerPlace ctx log state slot).slot = slot := by
  unfold offerPlace
  split <;> (try split) <;> rfl

/-- The first-visit fold of `OfferQueue.markPending` marks, from a queue that marked the slots `marked` of the scope
occurrences `seen` holds, the slots of a list that holds exactly the join slots of those and of `pending`. -/
theorem markFirst_spec (ctx : Ctx) (log : RunLog) (state : State) (queue : OfferQueue) :
    ∀ (pending : List ScopeOccurrenceId) (seen : TreeMap ScopeOccurrenceId Unit compare) (marked : List SlotKey),
      (∀ k, k ∈ marked ↔ ∃ x, seen.contains x = true ∧ k ∈ scopeSlots state x) →
      ∃ slots : List SlotKey, (pending.foldl (fun (acc : OfferQueue × TreeMap ScopeOccurrenceId Unit compare) scope =>
          if acc.2.contains scope then acc
          else ((scopeSlots state scope).foldl (OfferQueue.mark ctx log state) acc.1, acc.2.insert scope ()))
          (marked.foldl (OfferQueue.mark ctx log state) queue, seen)).1 = slots.foldl (OfferQueue.mark ctx log state) queue ∧
        ∀ k, k ∈ slots ↔ ∃ x, (seen.contains x = true ∨ x ∈ pending) ∧ k ∈ scopeSlots state x
  | [], _, marked, holds => ⟨marked, rfl, fun k => by simp [holds k]⟩
  | scope :: rest, seen, marked, holds => by
    simp only [List.foldl_cons]
    split
    · next held =>
      obtain ⟨slots, folded, inside⟩ := markFirst_spec ctx log state queue rest seen marked holds
      refine ⟨slots, folded, fun k => (inside k).trans ?_⟩
      constructor
      · rintro ⟨x, here, slot⟩; exact ⟨x, here.imp_right (.tail _), slot⟩
      · rintro ⟨x, here | here, slot⟩
        · exact ⟨x, .inl here, slot⟩
        · rcases List.mem_cons.mp here with rfl | later
          · exact ⟨x, .inl held, slot⟩
          · exact ⟨x, .inr later, slot⟩
    · rw [← List.foldl_append]
      obtain ⟨slots, folded, inside⟩ := markFirst_spec ctx log state queue rest (seen.insert scope ())
        (marked ++ scopeSlots state scope) fun k => by
          rw [List.mem_append, holds k]
          constructor
          · rintro (⟨x, here, slot⟩ | slot)
            · exact ⟨x, by simp [here], slot⟩
            · exact ⟨scope, by simp, slot⟩
          · rintro ⟨x, here, slot⟩
            rw [Std.ExtTreeMap.contains_insert, Bool.or_eq_true, beq_iff_eq] at here
            rcases here with same | here
            · exact .inr (Std.LawfulEqOrd.eq_of_compare same ▸ slot)
            · exact .inl ⟨x, here, slot⟩
      refine ⟨slots, folded, fun k => (inside k).trans ?_⟩
      constructor
      · rintro ⟨x, here | here, slot⟩
        · rw [Std.ExtTreeMap.contains_insert, Bool.or_eq_true, beq_iff_eq] at here
          rcases here with same | here
          · exact ⟨x, .inr (Std.LawfulEqOrd.eq_of_compare same ▸ .head _), slot⟩
          · exact ⟨x, .inl here, slot⟩
        · exact ⟨x, .inr (.tail _ here), slot⟩
      · rintro ⟨x, here | here, slot⟩
        · exact ⟨x, .inl (by simp [here]), slot⟩
        · rcases List.mem_cons.mp here with rfl | later
          · exact ⟨x, .inl (by simp), slot⟩
          · exact ⟨x, .inr later, slot⟩

/-- `OfferQueue.markPending` restated: the join slots of the pending scope occurrences, each scope occurrence's once,
marked at their places in turn, with none pending. -/
theorem markPending_eq (ctx : Ctx) (log : RunLog) (state : State) (queue : OfferQueue) :
    ∃ slots : List SlotKey, OfferQueue.markPending ctx log state queue =
      { slots.foldl (OfferQueue.mark ctx log state) queue with pending := [] } ∧
      ∀ k, k ∈ slots ↔ k ∈ queue.pending.flatMap (scopeSlots state) := by
  obtain ⟨slots, folded, inside⟩ := markFirst_spec ctx log state queue queue.pending ∅ [] fun k => by simp
  refine ⟨slots, by unfold OfferQueue.markPending; rw [← folded]; rfl, fun k => (inside k).trans ?_⟩
  rw [List.mem_flatMap]
  simp

/-- Marking the pending scope occurrences' join slots leaves a queue that covers the state with none pending. -/
theorem markPending_covered {hooks : Hooks} {ctx : Ctx} {log : RunLog} {state : State} {queue : OfferQueue}
    (tagged : Tagged state.slots.parkedIndex) (covered : Covered hooks ctx log state queue) :
    Covered hooks ctx log state (OfferQueue.markPending ctx log state queue) ∧
      (OfferQueue.markPending ctx log state queue).pending = [] := by
  obtain ⟨slots, eq, same⟩ := markPending_eq ctx log state queue
  rw [eq]
  obtain ⟨-, marked, kept, places⟩ := marks_spec ctx log state slots queue
  have pendingSlot : ∀ slot ∈ joinSlots state, slot.scope ∈ queue.pending → slot ∈ slots := fun slot inside pending =>
    (same slot).mpr (List.mem_flatMap.mpr ⟨_, pending, (mem_joinSlots_iff tagged).mp inside⟩)
  refine ⟨⟨fun slot inside _ unmarked => ?_, fun slot p dirty => ?_⟩, rfl⟩
  · by_cases inM : slot ∈ slots
    · change (List.foldl _ queue _).dirty[slot]? = none at unmarked
      rw [marked slot inM] at unmarked; cases unmarked
    · change (List.foldl _ queue _).dirty[slot]? = none at unmarked
      rw [kept slot inM] at unmarked
      exact covered.refused slot inside (fun pending => inM (pendingSlot slot inside pending)) unmarked
  · change (List.foldl _ queue _).dirty[slot]? = some p at dirty
    by_cases inM : slot ∈ slots
    · rw [marked slot inM] at dirty
      cases dirty
      exact ⟨offerPlace_slot ctx log state slot, places _ (.inr ⟨slot, inM, rfl⟩), fun _ _ => rfl⟩
    · rw [kept slot inM] at dirty
      obtain ⟨named, inside, placed⟩ := covered.placed slot p dirty
      exact ⟨named, places _ (.inl inside), fun join _ =>
        placed join (fun pending => inM (pendingSlot slot join pending))⟩

/-- **`Step.reofferIndexed` reads `Step.reoffer?`'s offer** off a queue that covers the state, and leaves one that
covers it with none pending. -/
theorem reofferIndexed_eq {hooks : Hooks} {ctx : Ctx} {log : RunLog} {state : State} {queue : OfferQueue}
    (tagged : Tagged state.slots.parkedIndex) (issuers : ctx.issuerOrder = issuerOrder ctx.program.options.branchSchedule log)
    (cover : Covered hooks ctx log state queue) :
    (reofferIndexed hooks ctx log state queue).1 = reoffer? hooks ctx state ∧
      Covered hooks ctx log state (reofferIndexed hooks ctx log state queue).2 := by
  unfold reofferIndexed
  obtain ⟨covered, clear⟩ := markPending_covered tagged cover
  have spec := sweep_spec _ _ (Nat.le_refl _) covered
  exact ⟨spec.1.trans (firstOf_live_eq tagged issuers covered clear), spec.2⟩

/-- `OfferQueue.markReported` restated: unchanged when the state it left parks nothing, and otherwise with pending each
scope occurrence the unit's micro-step to `state` reported or parked under the unit. -/
theorem markReported_eq (unit : UnitKey) (state : State) (queue : OfferQueue) :
    OfferQueue.markReported unit state queue =
      if state.slots.parkedMap.isEmpty then queue
      else { queue with pending := state.reporting ++ (state.slots.parkedBy.getD unit []).map (·.occurrence.scope) ++
        queue.pending } := by
  unfold OfferQueue.markReported; rfl

end Kernel.Laws.Step
