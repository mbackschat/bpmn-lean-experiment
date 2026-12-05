module

public import Kernel.State.Slots
public import Kernel.Laws.State.ParkedOrder

/-! # Laws of the kernel state: the parked arrivals

What the parked map's list view (`parkedList`, exposed) holds, read without `Kernel.State.Slots`' bodies: its arrivals,
each on its flow's target (`ParkedTargets`), and the parking order index that indexes them (`Covers`).
Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-! ## The parked map -/

theorem parked_eq (slots : FeatureSlots) : slots.parked = parkedList slots.parkedMap := rfl

theorem mem_parkedList {m : ParkedMap} {w : Parked} : w ∈ parkedList m ↔ m[w.occurrence]? = some w.flow := by
  simp only [parkedList, List.mem_map]
  constructor
  · rintro ⟨⟨k, v⟩, inside, rfl⟩; exact Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside
  · intro found; exact ⟨(w.occurrence, w.flow), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩

/-- The parked arrivals' scope occurrences are their keys'. -/
theorem parkedList_scopes (m : ParkedMap) : (parkedList m).map (·.occurrence.scope) = m.toList.map (·.1.scope) := by
  simp only [parkedList, List.map_map]
  rfl

@[simp] theorem parkedList_empty : parkedList (∅ : ParkedMap) = [] := by simp [parkedList]

/-- A filter of the map filters the list view, in key order. -/
theorem parkedList_filter (m : ParkedMap) (p : Parked → Bool) :
    parkedList (m.filter fun occurrence flow => p { occurrence, flow }) = (parkedList m).filter p := by
  simp only [parkedList, Std.ExtTreeMap.toList_filter, List.filter_map]; rfl

/-- Clearing scope occurrences filters the list view by the arrivals' scope occurrences. -/
theorem parkedList_filter_scope (m : ParkedMap) (p : ScopeOccurrenceId → Bool) :
    parkedList (m.filter fun occurrence _ => p occurrence.scope) = (parkedList m).filter fun w => p w.occurrence.scope :=
  parkedList_filter m fun w => p w.occurrence.scope

/-- Clearing the scope occurrences `inside` filters the list view by the arrivals' scope occurrences. -/
@[simp] theorem parkedList_filter_outside (m : ParkedMap) (inside : List ScopeOccurrenceId) :
    parkedList (m.filter fun occurrence _ => !inside.contains occurrence.scope) =
      (parkedList m).filter (!inside.contains ·.occurrence.scope) :=
  parkedList_filter m fun w => !inside.contains w.occurrence.scope

/-- Taking the arrivals `consumed` off filters the list view. -/
@[simp] theorem parkedList_filter_consumed (m : ParkedMap) (consumed : List Parked) :
    parkedList (m.filter fun occurrence flow => !consumed.contains { occurrence, flow }) =
      (parkedList m).filter (!consumed.contains ·) :=
  parkedList_filter m fun w => !consumed.contains w

/-- An arrival `unpark` leaves parked was parked before. -/
theorem mem_parkedList_unconsumed {m : ParkedMap} {consumed : List Parked} {waiting : Parked}
    (kept : waiting ∈ parkedList (m.filter fun occurrence flow => !consumed.contains { occurrence, flow })) :
    waiting ∈ parkedList m := by
  rw [parkedList_filter_consumed] at kept
  exact (List.mem_filter.mp kept).1

/-- Parking puts its entry in place of the one under its key. -/
theorem mem_parkedList_insert {m : ParkedMap} {k : OccurrenceId} {flow : FlowId} {w : Parked} :
    w ∈ parkedList (m.insert k flow) ↔ w = { occurrence := k, flow } ∨ (w ∈ parkedList m ∧ w.occurrence ≠ k) := by
  rw [mem_parkedList, mem_parkedList, Std.ExtTreeMap.getElem?_insert]
  constructor
  · intro found
    split at found
    · rename_i same
      obtain ⟨occurrence, flow'⟩ := w
      cases Std.LawfulEqCmp.eq_of_compare same
      cases Option.some.inj found
      exact .inl rfl
    · rename_i apart
      exact .inr ⟨found, fun eq => apart (by rw [eq]; exact Std.ReflCmp.compare_self)⟩
  · rintro (rfl | ⟨found, apart⟩)
    · simp
    · rw [ite_eq_right fun same => apart (Std.LawfulEqCmp.eq_of_compare same).symm]; exact found

/-- The list view of one arrival's map is that arrival. -/
@[simp] theorem mem_parkedList_single {k : OccurrenceId} {flow : FlowId} {w : Parked} :
    w ∈ parkedList ((∅ : ParkedMap).insert k flow) ↔ w = { occurrence := k, flow } := by
  rw [mem_parkedList_insert]
  simp

/-- An occurrence is parked exactly when an arrival of it is listed. -/
theorem parkedMap_contains {m : ParkedMap} {k : OccurrenceId} :
    m.contains k = true ↔ ∃ w ∈ parkedList m, w.occurrence = k := by
  rw [Std.ExtTreeMap.contains_iff_mem, Std.ExtTreeMap.mem_iff_isSome_getElem?]
  constructor
  · intro some
    obtain ⟨flow, found⟩ := Option.isSome_iff_exists.mp some
    exact ⟨{ occurrence := k, flow }, mem_parkedList.mpr found, rfl⟩
  · rintro ⟨w, member, rfl⟩
    rw [mem_parkedList.mp member]; rfl

/-- Parking an occurrence parked nowhere yet adds its arrival and keeps the others. -/
theorem mem_parkedList_insert_fresh {m : ParkedMap} {k : OccurrenceId} {flow : FlowId} (fresh : m.contains k = false)
    {w : Parked} : w ∈ parkedList (m.insert k flow) ↔ w = { occurrence := k, flow } ∨ w ∈ parkedList m := by
  rw [mem_parkedList_insert]
  refine or_congr_right ⟨fun held => held.1, fun held => ⟨held, fun same => ?_⟩⟩
  have : m.contains k = true := parkedMap_contains.mpr ⟨w, held, same⟩
  simp_all

/-- The parked map's arrivals in strictly increasing occurrence key order. -/
theorem parkedList_sorted (m : ParkedMap) :
    (parkedList m).Pairwise fun a b => compare a.occurrence b.occurrence = .lt := by
  simp only [parkedList, List.pairwise_map]
  exact Std.ExtTreeMap.ordered_keys_toList (t := m) |>.imp fun lt => lt

/-- The parked map lists each arrival once. -/
theorem parkedList_nodup (m : ParkedMap) : (parkedList m).Nodup :=
  (parkedList_sorted m).imp fun {a b} lt same => by
    subst same; rw [Std.ReflCmp.compare_self (cmp := compare) (a := a.occurrence)] at lt; cases lt

/-- Every arrival of `m` waits on the join its flow leads to, the element its occurrence's key names
(`Feature.Flow.join` checks it before parking), so a join slot is one key range of the parked arrivals. -/
def ParkedTargets (program : Program) (m : ParkedMap) : Prop :=
  ∀ waiting ∈ parkedList m, program.target? waiting.flow = some waiting.occurrence.element

/-- A map whose arrivals were all parked in `m` keeps its arrivals' targets. -/
theorem ParkedTargets.sub {program : Program} {m m' : ParkedMap} (targets : ParkedTargets program m)
    (sub : ∀ waiting ∈ parkedList m', waiting ∈ parkedList m) : ParkedTargets program m' :=
  fun waiting member => targets waiting (sub waiting member)

/-- Parking an arrival on its flow's target keeps the targets. -/
theorem ParkedTargets.insert {program : Program} {m : ParkedMap} (targets : ParkedTargets program m) {k : OccurrenceId}
    {flow : FlowId} (target : program.target? flow = some k.element) : ParkedTargets program (m.insert k flow) :=
  fun waiting member => by
    rcases mem_parkedList_insert.mp member with rfl | ⟨old, _⟩
    · exact target
    · exact targets waiting old

/-- `index` holds exactly the rank-0 places of the arrivals of `parked` (`Kernel.State.ParkedOrder`). -/
def Covers (index : ParkedIndex) (parked : ParkedMap) : Prop :=
  ∀ place, (index[place]?).isSome = true ↔ ∃ w ∈ parkedList parked, place = w.placeAt 0


/-- Clearing scope occurrences' arrivals keeps the index covering the map cleared alike. -/
theorem clear_covers {index : ParkedIndex} {parked : ParkedMap} (covers : Covers index parked) (inside : List ScopeOccurrenceId) :
    Covers (index.filter fun place _ => !inside.contains place.scope)
      (parked.filter fun occurrence _ => !inside.contains occurrence.scope) := by
  intro p
  rw [Std.ExtTreeMap.getElem?_filter']
  constructor
  · intro member
    cases v : index[p]? with
    | none => rw [v] at member; cases member
    | some u =>
      rw [v] at member
      simp only [Option.filter] at member
      split at member
      · rename_i keep
        obtain ⟨x, xIn, rfl⟩ := (covers p).mp (by simp [v])
        refine ⟨x, mem_parkedList.mpr ?_, rfl⟩
        rw [Std.ExtTreeMap.getElem?_filter', mem_parkedList.mp xIn]
        simp_all [Option.filter, Parked.placeAt, Laws.State.ofArrival_def]
      · cases member
  · rintro ⟨x, xIn, rfl⟩
    have xf := mem_parkedList.mp xIn
    rw [Std.ExtTreeMap.getElem?_filter'] at xf
    cases v : parked[x.occurrence]? with
    | none => rw [v] at xf; cases xf
    | some f =>
      rw [v] at xf
      simp only [Option.filter] at xf
      split at xf
      · rename_i keep
        cases xf
        obtain ⟨u, got⟩ := Option.isSome_iff_exists.mp ((covers _).mpr ⟨x, mem_parkedList.mpr v, rfl⟩)
        rw [got]
        simp_all [Option.filter, Parked.placeAt, Laws.State.ofArrival_def]
      · cases xf

end Kernel.Laws.State
