module

public import Kernel.Laws.State.Slots
public import Kernel.Laws.State.ParkedOrder

/-! # Laws of the kernel state: the parked arrivals

What the parked map's list view (`parkedList`) holds, read through `Kernel.Laws.State.Slots`' equations: its arrivals,
each on its flow's target (`ParkedTargets`), the parking order index that indexes them (`Covers`), and the arrivals a body
reports (`ParkedStep`).
Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-! ## The parked map -/

theorem parked_eq (slots : FeatureSlots) : slots.parked = parkedList slots.parkedMap := rfl

theorem mem_parkedList {m : ParkedMap} {w : Parked} : w ∈ parkedList m ↔ m[w.occurrence]? = some w.flow := by
  simp only [parkedList_def, List.mem_map]
  constructor
  · rintro ⟨⟨k, v⟩, inside, rfl⟩; exact Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside
  · intro found; exact ⟨(w.occurrence, w.flow), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩

/-- The parked arrivals' scope occurrences are their keys'. -/
theorem parkedList_scopes (m : ParkedMap) : (parkedList m).map (·.occurrence.scope) = m.toList.map (·.1.scope) := by
  simp only [parkedList_def, List.map_map]
  rfl

@[simp] theorem parkedList_empty : parkedList (∅ : ParkedMap) = [] := by simp [parkedList_def]

/-- A filter of the map filters the list view, in key order. -/
theorem parkedList_filter (m : ParkedMap) (p : Parked → Bool) :
    parkedList (m.filter fun occurrence flow => p { occurrence, flow }) = (parkedList m).filter p := by
  simp only [parkedList_def, Std.ExtTreeMap.toList_filter, List.filter_map]; rfl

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
  simp only [parkedList_def, List.pairwise_map]
  exact Std.ExtTreeMap.ordered_keys_toList (t := m) |>.imp fun lt => lt

/-- The parked map lists each arrival once. -/
theorem parkedList_nodup (m : ParkedMap) : (parkedList m).Nodup :=
  (parkedList_sorted m).imp fun {a b} lt same => by
    subst same; rw [Std.ReflCmp.compare_self (cmp := compare) (a := a.occurrence)] at lt; cases lt

/-- Where `Feature.Flow.join` parks an arrival (DC23's `joins`): on the join its flow leads to, the element its
occurrence's key names, which `join` checks before parking, and a gateway of at least two incoming flows, since `join`
passes a gateway of one on (`Hooks.arriveGateway` hands it the gateway's own incoming flows). -/
structure ParkedAt (program : Program) (waiting : Parked) : Prop where
  target : program.target? waiting.flow = some waiting.occurrence.element
  join : ∃ element header payload, program.element? waiting.occurrence.element = some element ∧
    element.gateway? = some (header, payload) ∧ 2 ≤ payload.incoming.length

/-- Every arrival of `m` waits on the join its flow leads to (`ParkedAt`), so a join slot is one key range of the
parked arrivals. -/
def ParkedTargets (program : Program) (m : ParkedMap) : Prop :=
  ∀ waiting ∈ parkedList m, ParkedAt program waiting

/-- A map whose arrivals were all parked in `m` keeps its arrivals' targets. -/
theorem ParkedTargets.sub {program : Program} {m m' : ParkedMap} (targets : ParkedTargets program m)
    (sub : ∀ waiting ∈ parkedList m', waiting ∈ parkedList m) : ParkedTargets program m' :=
  fun waiting member => targets waiting (sub waiting member)

/-- Parking an arrival at a join on its flow's target keeps the targets. -/
theorem ParkedTargets.insert {program : Program} {m : ParkedMap} (targets : ParkedTargets program m) {k : OccurrenceId}
    {flow : FlowId} (target : ParkedAt program { occurrence := k, flow }) : ParkedTargets program (m.insert k flow) :=
  fun waiting member => by
    rcases mem_parkedList_insert.mp member with rfl | ⟨old, _⟩
    · exact target
    · exact targets waiting old

/-- Every parked arrival's occurrence record, while one stands, arrived by the arrival's flow (DC23's `record`):
`Feature.Flow.join` parks only the arriving occurrence, on the flow it arrived by, and a writer that replaces a record
replaces a reservation or a fresh key, which nothing parks. It claims nothing of an arrival whose record has left, which
`Step.parkedPosition` reads by its key's issue. -/
def ParkedArrived (s : State) : Prop :=
  ∀ waiting ∈ s.slots.parked, ∀ occurrence ∈ s.occurrences, occurrence.id = waiting.occurrence →
    occurrence.incoming = some waiting.flow

/-- A state whose arrivals and records were all `s`'s keeps the records' flows. -/
theorem ParkedArrived.sub {s t : State} (arrived : ParkedArrived s) (parked : ∀ w ∈ t.slots.parked, w ∈ s.slots.parked)
    (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences) : ParkedArrived t :=
  fun waiting member occurrence present named => arrived waiting (parked waiting member) occurrence (occurrences _ present) named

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

/-- Clearing scope occurrences keeps the parking order index indexing the arrivals (`clear_covers`). -/
theorem clear_indexed {slots : FeatureSlots} (covers : Covers slots.parkedIndex slots.parkedMap)
    (owner : ScopeOccurrenceId → Option OccurrenceId) (inside nested : List ScopeOccurrenceId) :
    Covers (slots.clear owner inside nested).parkedIndex (slots.clear owner inside nested).parkedMap := by
  rw [featureSlotsClear_eq]; exact clear_covers covers inside

/-! ## The parked arrivals a body reports (DC21) -/

theorem mem_parkedReport {reports : ParkedReports} {issuer u : UnitKey} {arrivals : List Parked} {w : Parked} :
    w ∈ (parkedReport reports issuer arrivals).getD u [] ↔ w ∈ reports.getD u [] ∨ u = issuer ∧ w ∈ arrivals := by
  rw [parkedReport_def]
  split
  · rename_i empty
    simp [List.isEmpty_iff.mp empty]
  · rw [Std.ExtTreeMap.getD_insert]
    by_cases same : u = issuer
    · subst same
      simp [Std.ReflCmp.compare_self, or_comm]
    · have apart : compare issuer u ≠ .eq := fun eq => same (Std.LawfulEqOrd.eq_of_compare eq).symm
      simp [apart, same]

/-- What a writer of the parked map keeps of the parked arrivals from `s` to `t`: every report of `s`, and every
arrival `t` holds parked as `s` did, or `t` reports it under its issuer. -/
def ParkedStep (s t : State) : Prop :=
  (∀ issuer w, w ∈ s.slots.parkedBy.getD issuer [] → w ∈ t.slots.parkedBy.getD issuer []) ∧
    ∀ w : Parked, (w ∈ t.slots.parked ↔ w ∈ s.slots.parked) ∨ w ∈ t.slots.parkedBy.getD t.issuing []

theorem ParkedStep.same {s t : State} (map : t.slots.parkedMap = s.slots.parkedMap)
    (reports : t.slots.parkedBy = s.slots.parkedBy) : ParkedStep s t :=
  ⟨fun _ _ inside => reports ▸ inside, fun _ => .inl (by simp only [FeatureSlots.parked, map])⟩

/-- A writer that reports `listed` under the issuer and changes the parking of no arrival it does not list keeps
`ParkedStep`. -/
theorem ParkedStep.report {s t : State} {listed : List Parked}
    (reports : t.slots.parkedBy = parkedReport s.slots.parkedBy t.issuing listed)
    (covers : ∀ w : Parked, (w ∈ t.slots.parked ↔ w ∈ s.slots.parked) ∨ w ∈ listed) : ParkedStep s t :=
  ⟨fun _ _ inside => by rw [reports, mem_parkedReport]; exact .inl inside,
    fun w => (covers w).imp_right fun listedW => by rw [reports, mem_parkedReport]; exact .inr ⟨rfl, listedW⟩⟩

theorem ParkedStep.trans {s t u : State} (first : ParkedStep s t) (second : ParkedStep t u) (issuing : u.issuing = t.issuing) :
    ParkedStep s u :=
  ⟨fun _ _ inside => second.1 _ _ (first.1 _ _ inside), fun w => by
    rcases second.2 w with same | reported
    · rcases first.2 w with same' | reportedT
      · exact .inl (same.trans same')
      · exact .inr (by rw [issuing]; exact second.1 _ _ reportedT)
    · exact .inr reported⟩

/-- What a micro-step's body and the hooks its conclusion run keep of the parked arrivals of the state `b` the body
started from (DC21): the issuer, every report, and every arrival `s` holds parked as `b` did, or `s` reports it under
the issuer. The closure's settle record re-reads the reported ones (`Step.rereadRuns`). -/
def ParkedReported (b s : State) : Prop :=
  s.issuing = b.issuing ∧ (∀ issuer w, w ∈ b.slots.parkedBy.getD issuer [] → w ∈ s.slots.parkedBy.getD issuer []) ∧
    ∀ w : Parked, (w ∈ s.slots.parked ↔ w ∈ b.slots.parked) ∨ w ∈ s.slots.parkedBy.getD b.issuing []

theorem ParkedReported.refl (b : State) : ParkedReported b b :=
  ⟨rfl, fun _ _ inside => inside, fun _ => .inl Iff.rfl⟩

/-- A writer that keeps the issuer and `ParkedStep` keeps `ParkedReported`. -/
theorem ParkedReported.kept {b s t : State} (held : ParkedReported b s) (issuing : t.issuing = s.issuing)
    (step : ParkedStep s t) : ParkedReported b t := by
  obtain ⟨issuer, grows, local_⟩ := held
  refine ⟨issuing.trans issuer, fun u w inside => step.1 u w (grows u w inside), fun w => ?_⟩
  rcases step.2 w with same | reported
  · rcases local_ w with same' | reportedS
    · exact .inl (same.trans same')
    · exact .inr (step.1 _ _ reportedS)
  · exact .inr (by rw [issuing, issuer] at reported; exact reported)

/-- `ParkedReported` composes: what `s` reports is reported in `t`, under the one issuer. -/
theorem ParkedReported.trans {b s t : State} (first : ParkedReported b s) (second : ParkedReported s t) :
    ParkedReported b t :=
  first.kept second.1 ⟨second.2.1, fun w => by rw [second.1]; exact second.2.2 w⟩

end Kernel.Laws.State
