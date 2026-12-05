module

public import Kernel.Laws.Step.Offer
public import Kernel.Laws.Step.OfferOrder

/-! # Laws of the step function: the join slots a quiescent closure offers (DC21)

What `Step.joinSlots` lists: the join slots of the scope occurrences holding a parked arrival
(`mem_joinScopes`, `mem_joinSlots`), each once and in key order (`joinSlots_sorted`), and every slot a join could be offered
at (`slotPick_joinSlots`). A scope occurrence's buckets, and so its slots, read only its own places
(`scopeBuckets_congr`). Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

theorem mem_keepRuns {α : Type} [BEq α] [LawfulBEq α] : ∀ {l : List α} {x : α}, x ∈ keepRuns l ↔ x ∈ l
  | [], _ => by simp [Laws.State.keepRuns_nil, Laws.State.keepRuns_single, Laws.State.keepRuns_cons_cons]
  | [_], _ => by simp [Laws.State.keepRuns_nil, Laws.State.keepRuns_single, Laws.State.keepRuns_cons_cons]
  | a :: b :: rest, x => by
    rw [Laws.State.keepRuns_cons_cons]
    split
    · rename_i same
      obtain rfl := beq_iff_eq.mp same
      rw [mem_keepRuns]
      simp
    · rw [List.mem_cons, mem_keepRuns, ← List.mem_cons]

/-- Keeping each run once of a list in order leaves it in strict order. -/
theorem keepRuns_sorted {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, l.Pairwise (fun a b => compare a b ≠ .gt) → (keepRuns l).Pairwise (fun a b => compare a b = .lt)
  | [], _ => by simp [Laws.State.keepRuns_nil, Laws.State.keepRuns_single, Laws.State.keepRuns_cons_cons]
  | [_], _ => by simp [Laws.State.keepRuns_nil, Laws.State.keepRuns_single, Laws.State.keepRuns_cons_cons]
  | a :: b :: rest, sorted => by
    have tail := sorted.of_cons
    rw [Laws.State.keepRuns_cons_cons]
    split
    · exact keepRuns_sorted tail
    · rename_i apart
      refine List.pairwise_cons.mpr ⟨fun y inside => ?_, keepRuns_sorted tail⟩
      have later := mem_keepRuns.mp inside
      have ay : compare a y ≠ .gt := List.rel_of_pairwise_cons sorted later
      cases h : compare a y with
      | lt => rfl
      | gt => exact absurd h ay
      | eq =>
        exfalso
        obtain rfl := Std.LawfulEqOrd.eq_of_compare h
        have ab : compare a b ≠ .gt := List.rel_of_pairwise_cons sorted (.head _)
        have ba : compare b a ≠ .gt := by
          rcases List.mem_cons.mp later with same | rest'
          · rw [same]; simp [Std.ReflCmp.compare_self]
          · exact List.rel_of_pairwise_cons tail rest'
        exact apart (beq_iff_eq.mpr (RangeScopes.eq_of_le_le ab ba))

/-- A parking order index of a well-formed state holds no bound. -/
theorem tagged_of_covers {index : ParkedIndex} {parked : ParkedMap} (covers : Laws.State.Covers index parked) : Tagged index :=
  fun k member => by
    obtain ⟨w, _, rfl⟩ := (covers k).mp member
    exact (ofArrival_bucket 0 w.occurrence w.flow).2

theorem placesAbove_le_size (m : ParkedIndex) (c : ParkedPlace) : placesAbove m c ≤ m.size := by
  unfold placesAbove
  rw [← Range.length_keys m]
  exact List.length_filter_le _ _

/-- The buckets of an index lie in it, in strictly increasing order. -/
theorem buckets_sorted {m : ParkedIndex} (tagged : Tagged m) :
    m.buckets.Pairwise (fun a b => compare a b = .lt) ∧ ∀ p ∈ m.buckets, (m[p]?).isSome = true := by
  simp only [Laws.State.buckets_def]
  cases first : m.minKey? with
  | none => simp
  | some k =>
    have member : (m[k]?).isSome = true := by
      rw [← Std.ExtTreeMap.contains_eq_isSome_getElem?]
      exact Std.ExtTreeMap.mem_iff_contains.mp (Std.ExtTreeMap.minKey?_mem first)
    obtain ⟨sorted, later⟩ := bucketsAbove_sorted (inside := fun _ => true) tagged m.size
      (ParkedPlace.bucketEdge 3 k.scope k.element k.flow)
    have top := lt_top (p := k) ⟨rfl, rfl, rfl⟩ (tagged k member).2
    simp only
    refine ⟨List.pairwise_cons.mpr ⟨fun p inside => Std.TransCmp.lt_trans top (later p inside).2.1, sorted⟩, ?_⟩
    intro p inside
    rcases List.mem_cons.mp inside with rfl | rest
    · exact member
    · exact (later p rest).1

/-- Every place of an index lies in the bucket of one of its buckets. -/
theorem buckets_complete {m : ParkedIndex} (tagged : Tagged m) {k : ParkedPlace} (member : (m[k]?).isSome = true) :
    ∃ p ∈ m.buckets, InBucket k p.scope p.element p.flow := by
  simp only [Laws.State.buckets_def]
  have contains : m.contains k = true := by rw [Std.ExtTreeMap.contains_eq_isSome_getElem?]; exact member
  cases first : m.minKey? with
  | none =>
    have := Std.ExtTreeMap.isSome_minKey?_of_contains contains
    rw [first] at this; cases this
  | some f =>
    obtain ⟨fMem, least⟩ := Std.ExtTreeMap.minKey?_eq_some_iff_mem_and_forall.mp first
    have fMember : (m[f]?).isSome = true := by
      rw [← Std.ExtTreeMap.contains_eq_isSome_getElem?]; exact Std.ExtTreeMap.mem_iff_contains.mp fMem
    have fk : compare f k ≠ .gt := by
      have := least k (Std.ExtTreeMap.mem_iff_contains.mpr contains)
      cases h : compare f k <;> simp_all
    simp only
    by_cases same : InBucket k f.scope f.element f.flow
    · exact ⟨f, .head _, same⟩
    · have fk : compare f k = .lt := by
        cases h : compare f k with
        | lt => rfl
        | gt => exact absurd h fk
        | eq => exact absurd (by rw [Std.LawfulEqOrd.eq_of_compare h]; exact ⟨rfl, rfl, rfl⟩) same
      obtain ⟨p, found, bucket⟩ := bucketsAbove_complete (inside := fun _ => true) tagged m.size _
        (placesAbove_le_size m _) k member (edge_lt_of_apart fk same) fun _ _ _ _ => rfl
      exact ⟨p, .tail _ found, bucket⟩

/-- A scope occurrence's buckets are its places, in the index, in strictly increasing order. -/
theorem scopeBuckets_sorted {m : ParkedIndex} (tagged : Tagged m) (scope : ScopeOccurrenceId) :
    (m.scopeBuckets scope).Pairwise (fun a b => compare a b = .lt) ∧
      ∀ p ∈ m.scopeBuckets scope, (m[p]?).isSome = true ∧ p.scope = scope := by
  rw [Laws.State.scopeBuckets_def]
  obtain ⟨sorted, later⟩ := bucketsAbove_sorted (inside := (·.scope == scope)) tagged m.size
    (ParkedPlace.bucketEdge 0 scope ⟨""⟩ ⟨""⟩)
  exact ⟨sorted, fun p inside => ⟨(later p inside).1, by simpa using (later p inside).2.2⟩⟩

/-- **A scope occurrence's buckets read only its places.** -/
theorem scopeBuckets_congr {m m' : ParkedIndex} (tagged : Tagged m) (tagged' : Tagged m') {scope : ScopeOccurrenceId}
    (agree : ∀ k : ParkedPlace, k.scope = scope → ((m[k]?).isSome = true ↔ (m'[k]?).isSome = true)) :
    m.scopeBuckets scope = m'.scopeBuckets scope := by
  simp only [Laws.State.scopeBuckets_def]
  rw [bucketsAbove_fuel tagged m.size (max m.size m'.size) _ (placesAbove_le_size m _)
      (Nat.le_trans (placesAbove_le_size m _) (Nat.le_max_left _ _)),
    bucketsAbove_fuel tagged' m'.size (max m.size m'.size) _ (placesAbove_le_size m' _)
      (Nat.le_trans (placesAbove_le_size m' _) (Nat.le_max_right _ _))]
  exact bucketsAbove_congr agree _ _ (Laws.State.bucketEdge_scope ..)

/-- The scope occurrences `joinSlots` reads are those holding a place. -/
theorem mem_joinScopes {m : ParkedIndex} (tagged : Tagged m) {scope : ScopeOccurrenceId} :
    scope ∈ keepRuns (m.buckets.map (·.scope)) ↔ ∃ p : ParkedPlace, (m[p]?).isSome = true ∧ p.scope = scope := by
  rw [mem_keepRuns, List.mem_map]
  constructor
  · rintro ⟨p, inside, rfl⟩
    exact ⟨p, (buckets_sorted tagged).2 p inside, rfl⟩
  · rintro ⟨k, member, rfl⟩
    obtain ⟨p, inside, bucket⟩ := buckets_complete tagged member
    exact ⟨p, inside, bucket.1.symm⟩

/-- A join slot of `joinSlots` is one of its scope occurrence's. -/
theorem mem_joinSlots {s : State} {slot : SlotKey} :
    slot ∈ joinSlots s ↔ slot.scope ∈ keepRuns (s.slots.parkedIndex.buckets.map (·.scope)) ∧ slot ∈ scopeSlots s slot.scope
      := by
  rw [joinSlots_def, List.mem_flatMap]
  constructor
  · rintro ⟨scope, inside, found⟩
    have : slot.scope = scope := by
      rw [scopeSlots_def] at found
      obtain ⟨p, member, rfl⟩ := List.mem_map.mp (mem_keepRuns.mp found)
      exact (scopeBuckets_scope member)
    subst this
    exact ⟨inside, found⟩
  · rintro ⟨inside, found⟩
    exact ⟨_, inside, found⟩
where
  scopeBuckets_scope {m : ParkedIndex} {scope : ScopeOccurrenceId} {p : ParkedPlace}
      (member : p ∈ m.scopeBuckets scope) : (ParkedPlace.slot p).scope = scope := by
    simp only [Laws.State.scopeBuckets_def] at member
    have := bucketsAbove_inside member
    simpa [Laws.State.slot_def] using this
  bucketsAbove_inside {m : ParkedIndex} {inside : ParkedPlace → Bool} :
      ∀ {n : Nat} {c p : ParkedPlace}, p ∈ m.bucketsAbove inside n c → inside p = true
    | 0, _, _, member => by rw [Laws.State.bucketsAbove_zero] at member; cases member
    | n + 1, c, p, member => by
      simp only [Laws.State.bucketsAbove_zero, Laws.State.bucketsAbove_succ] at member
      split at member
      · split at member
        · rcases List.mem_cons.mp member with rfl | rest
          · assumption
          · exact bucketsAbove_inside rest
        · cases member
      · cases member

/-- A join slot of `joinSlots` is one of its scope occurrence's join slots. -/
theorem mem_joinSlots_iff {s : State} (tagged : Tagged s.slots.parkedIndex) {slot : SlotKey} :
    slot ∈ joinSlots s ↔ slot ∈ scopeSlots s slot.scope := by
  rw [mem_joinSlots]
  refine ⟨fun ⟨_, member⟩ => member, fun member => ⟨?_, member⟩⟩
  rw [scopeSlots_def] at member
  obtain ⟨b, inside, named⟩ := List.mem_map.mp (mem_keepRuns.mp member)
  obtain ⟨bMember, bScope⟩ := (scopeBuckets_sorted tagged slot.scope).2 b inside
  exact (mem_joinScopes tagged).mpr ⟨b, bMember, bScope⟩

/-- The join slots of a scope occurrence are its own, in strict key order. -/
theorem scopeSlots_sorted {s : State} (tagged : Tagged s.slots.parkedIndex) (scope : ScopeOccurrenceId) :
    (scopeSlots s scope).Pairwise (fun a b => compare a b = .lt) ∧ ∀ slot ∈ scopeSlots s scope, slot.scope = scope := by
  obtain ⟨sorted, members⟩ := scopeBuckets_sorted tagged scope
  rw [scopeSlots_def]
  refine ⟨keepRuns_sorted (List.pairwise_map.mpr (sorted.imp fun lt => slot_le (by simp [lt]))), fun slot inside => ?_⟩
  obtain ⟨p, member, rfl⟩ := List.mem_map.mp (mem_keepRuns.mp inside)
  rw [Laws.State.slot_scope]; exact (members p member).2

/-- **`joinSlots` lists each join slot once, in key order.** -/
theorem joinSlots_sorted {s : State} (tagged : Tagged s.slots.parkedIndex) :
    (joinSlots s).Pairwise (fun a b => compare a b = .lt) := by
  rw [joinSlots_def]
  have scopes : (keepRuns (s.slots.parkedIndex.buckets.map (·.scope))).Pairwise (fun a b => compare a b = .lt) :=
    keepRuns_sorted (List.pairwise_map.mpr ((buckets_sorted tagged).1.imp fun lt => scope_le (by simp [lt])))
  refine List.pairwise_flatMap.mpr ⟨fun scope _ => (scopeSlots_sorted tagged scope).1, scopes.imp fun lt x xin y yin => ?_⟩
  rw [← (scopeSlots_sorted tagged _).2 x xin, ← (scopeSlots_sorted tagged _).2 y yin] at lt
  rw [Laws.State.compare_slotKey]
  simp only [compareLex, compareOn]
  rw [lt]; rfl

/-- A join slot an arrival is offered at is one of `joinSlots`. -/
theorem slotPick_joinSlots {ctx : Ctx} {s : State} (tagged : Tagged s.slots.parkedIndex) {slot : SlotKey} {w : Parked}
    (picked : slotPick ctx s slot = some w) : slot ∈ joinSlots s := by
  rw [slotPick_def] at picked
  have member := slotOffer_mem picked
  rw [slotCandidates_def] at member
  obtain ⟨b, kept, _⟩ := List.mem_flatMap.mp member
  obtain ⟨inside, element⟩ := List.mem_filter.mp kept
  obtain ⟨bMember, bScope⟩ := (scopeBuckets_sorted tagged slot.scope).2 b inside
  have named : b.slot = slot := by
    cases slot
    simp only [Laws.State.slot_def, SlotKey.mk.injEq]
    exact ⟨bScope, beq_iff_eq.mp element⟩
  refine mem_joinSlots.mpr ⟨(mem_joinScopes tagged).mpr ⟨b, bMember, bScope⟩, ?_⟩
  rw [scopeSlots_def]
  exact mem_keepRuns.mpr (List.mem_map.mpr ⟨b, inside, named⟩)

end Kernel.Laws.Step
