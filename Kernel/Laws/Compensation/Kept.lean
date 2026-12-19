module

public import Kernel.Laws.Compensation.Rules
public import Kernel.Feature.Compensation.Kept
import all Kernel.Feature.Compensation.Kept

/-! # Laws of compensation: the records a completed Sub-Process keeps

What `Kernel.Feature.Compensation.Kept` does, read from its bodies: a completed Sub-Process's record keeps the records
retained in it flat, each under its group key (`keptRecords`), with the completion positions and elements they held; and
its begin hands them back as records in the begun context (`begunChildren`), naming only the holder's elements and
holding no completion position more often than the holder kept it, so no begin gains a record. `Kernel.Laws.Compensation`
states the hooks over these. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Compensation

open Kernel

/-- Kept records under their completions are the keyed map of them (`Laws.State.Keyed.ofList`). -/
theorem childRecords_eq (children : List CompensableChild) :
    Feature.Compensation.childRecords children = Laws.State.Keyed.ofList (·.completion) children := by
  unfold Feature.Compensation.childRecords Laws.State.Keyed.ofList; rfl

/-- A record a begin hands back keeps only records of the list it was handed. -/
theorem mem_childRecords {children : List CompensableChild} {child : CompensableChild}
    (member : child ∈ (Feature.Compensation.childRecords children).values) : child ∈ children := by
  rw [Laws.State.Keyed.values_eq, childRecords_eq] at member
  exact Laws.State.Keyed.mem_ofList_sub member

theorem keptRecords_completions (record : Compensable) :
    (Feature.Compensation.keptRecords record).map (·.completion) = heldCompletions record := by
  simp [Feature.Compensation.keptRecords, heldCompletions, Function.comp_def]

theorem keptRecords_elements (record : Compensable) :
    (Feature.Compensation.keptRecords record).flatMap childElements = recordElements record := by
  simp only [Feature.Compensation.keptRecords, recordElements, List.flatMap_cons, List.flatMap_map]
  rfl

theorem count_partition {α β : Type} [BEq β] [LawfulBEq β] (p : α → Bool) (f : α → β) (l : List α) (n : β) :
    ((l.filter p).map f).count n + ((l.filter (fun x => !p x)).map f).count n = (l.map f).count n := by
  rw [← List.count_append, ← List.map_append]
  exact ((List.filter_append_perm p l).map f).count_eq n

theorem releaseKept_count (context : ScopeOccurrenceId) (n : Issue) :
    ∀ (direct below : List CompensableChild),
      ((Feature.Compensation.releaseKept context direct below).flatMap heldCompletions).count n ≤
        (direct.map (·.completion)).count n + (below.map (·.completion)).count n
  | [], below => by simp [Feature.Compensation.releaseKept]
  | child :: direct, below => by
    have rest := releaseKept_count context n direct
      (below.filter fun record => !(record.group.head? == some child.completion))
    have split := count_partition (fun record : CompensableChild => record.group.head? == some child.completion)
      (·.completion) below n
    have kept := Laws.State.Keyed.count_ofList_le (key := (·.completion))
      ((below.filter fun record => record.group.head? == some child.completion).map
        fun record => { record with group := record.group.tail }) n
    rw [← Laws.State.Keyed.values_eq, ← childRecords_eq] at kept
    simp only [Feature.Compensation.releaseKept, List.partition_eq_filter_filter, List.flatMap_cons, heldCompletions,
      List.count_append, List.count_cons, List.map_cons, List.map_map, Function.comp_def] at rest split kept ⊢
    omega

theorem releaseKept_scope (context : ScopeOccurrenceId) :
    ∀ (direct below : List CompensableChild), ∀ record ∈ Feature.Compensation.releaseKept context direct below,
      record.scope = context
  | [], _, record, member => by simp [Feature.Compensation.releaseKept] at member
  | child :: direct, below, record, member => by
    simp only [Feature.Compensation.releaseKept, List.partition_eq_filter_filter, List.mem_cons] at member
    rcases member with rfl | later
    · rfl
    · exact releaseKept_scope context direct _ record later

theorem releaseKept_elements (context : ScopeOccurrenceId) :
    ∀ (direct below : List CompensableChild), ∀ record ∈ Feature.Compensation.releaseKept context direct below,
      ∀ element ∈ recordElements record, element ∈ direct.flatMap childElements ∨ element ∈ below.flatMap childElements
  | [], _, record, member, _, _ => by simp [Feature.Compensation.releaseKept] at member
  | child :: direct, below, record, member, element, named => by
    simp only [Feature.Compensation.releaseKept, List.partition_eq_filter_filter, List.mem_cons] at member
    rcases member with rfl | later
    · rw [recordElements] at named
      rcases List.mem_cons.mp named with here | rest
      · exact .inl (List.mem_flatMap.mpr ⟨child, List.mem_cons_self .., by rw [here]; exact List.mem_cons_self ..⟩)
      rcases List.mem_append.mp rest with handler | deeper
      · exact .inl (List.mem_flatMap.mpr ⟨child, List.mem_cons_self .., List.mem_cons_of_mem _ handler⟩)
      obtain ⟨kept, mapped, at_⟩ := List.mem_flatMap.mp deeper
      obtain ⟨original, inside, rfl⟩ := List.mem_map.mp (mem_childRecords mapped)
      exact .inr (List.mem_flatMap.mpr ⟨original, (List.mem_filter.mp inside).1, at_⟩)
    · rcases releaseKept_elements context direct _ record later element named with first | second
      · exact .inl (List.mem_append_right _ first)
      · obtain ⟨original, inside, at_⟩ := List.mem_flatMap.mp second
        exact .inr (List.mem_flatMap.mpr ⟨original, (List.mem_filter.mp inside).1, at_⟩)

theorem begunChildren_eq (record : Compensable) (context : ScopeOccurrenceId) :
    Feature.Compensation.begunChildren record context = Feature.Compensation.releaseKept context
      (record.children.values.filter (·.group.isEmpty)) (record.children.values.filter fun child => !child.group.isEmpty) := by
  simp only [Feature.Compensation.begunChildren, List.partition_eq_filter_filter]
  rfl

/-- What a begun record's children hold: each lies in `context`, names only elements of `record`, and holds no
completion position more often than `record` keeps it. -/
theorem begunChildren_scope (record : Compensable) (context : ScopeOccurrenceId) :
    ∀ child ∈ Feature.Compensation.begunChildren record context, child.scope = context := by
  rw [begunChildren_eq]
  exact releaseKept_scope context _ _

theorem begunChildren_elements (record : Compensable) (context : ScopeOccurrenceId) :
    ∀ child ∈ Feature.Compensation.begunChildren record context, ∀ element ∈ recordElements child,
      element ∈ recordElements record := by
  intro child member element named
  rw [begunChildren_eq] at member
  have kept : ∀ kept ∈ record.children.values, ∀ element ∈ childElements kept, element ∈ recordElements record :=
    fun _ inside _ at_ => recordElements_child inside at_
  rcases releaseKept_elements context _ _ child member element named with first | second <;>
  · obtain ⟨original, inside, at_⟩ := List.mem_flatMap.mp (by assumption)
    exact kept original (List.mem_filter.mp inside).1 element at_

theorem releaseKept_keys (P : OccurrenceKey → Prop) (context : ScopeOccurrenceId) :
    ∀ (direct below : List CompensableChild), (∀ child ∈ direct, P child.occurrence) →
      (∀ child ∈ below, P child.occurrence) → ∀ record ∈ Feature.Compensation.releaseKept context direct below,
        P record.occurrence ∧ ∀ child ∈ record.children.values, P child.occurrence
  | [], _, _, _, record, member => by simp [Feature.Compensation.releaseKept] at member
  | child :: direct, below, first, rest, record, member => by
    simp only [Feature.Compensation.releaseKept, List.partition_eq_filter_filter, List.mem_cons] at member
    rcases member with rfl | later
    · refine ⟨first child List.mem_cons_self, fun kept inside => ?_⟩
      obtain ⟨original, held, rfl⟩ := List.mem_map.mp (mem_childRecords inside)
      exact rest original (List.mem_filter.mp held).1
    · exact releaseKept_keys P context direct _ (fun kept inside => first kept (List.mem_cons_of_mem _ inside))
        (fun kept inside => rest kept (List.mem_filter.mp inside).1) record later

/-- Whatever holds of a record's kept keys holds of its begun children's keys: each is one of them. -/
theorem begunChildren_keys (P : OccurrenceKey → Prop) (record : Compensable) (context : ScopeOccurrenceId)
    (keys : ∀ child ∈ record.children.values, P child.occurrence) :
    ∀ child ∈ Feature.Compensation.begunChildren record context, P child.occurrence ∧
      ∀ kept ∈ child.children.values, P kept.occurrence := by
  rw [begunChildren_eq]
  exact releaseKept_keys P context _ _ (fun child inside => keys child (List.mem_filter.mp inside).1)
    (fun child inside => keys child (List.mem_filter.mp inside).1)

/-- Whatever holds of a record's key and its kept keys holds of the keys it keeps once completed. -/
theorem keptRecords_keys (P : OccurrenceKey → Prop) (record : Compensable) (own : P record.occurrence)
    (keys : ∀ child ∈ record.children.values, P child.occurrence) :
    ∀ child ∈ Feature.Compensation.keptRecords record, P child.occurrence := by
  intro child member
  simp only [Feature.Compensation.keptRecords, List.mem_cons, List.mem_map] at member
  rcases member with rfl | ⟨original, inside, rfl⟩
  · exact own
  · exact keys original inside

/-- Whatever holds of a record's completion position and of its kept records' positions and group keys holds of the
positions and group keys of the records it keeps once completed, each kept record's group led by the record's own. -/
theorem keptRecords_positions (P : Issue → Prop) (record : Compensable) (own : P record.completion)
    (held : ∀ (k : Issue) (child : CompensableChild), record.children[k]? = some child →
      P child.completion ∧ ∀ position ∈ child.group, P position) :
    ∀ child ∈ Feature.Compensation.keptRecords record, P child.completion ∧ ∀ position ∈ child.group, P position := by
  intro child member
  simp only [Feature.Compensation.keptRecords, List.mem_cons, List.mem_map] at member
  rcases member with rfl | ⟨original, inside, rfl⟩
  · exact ⟨own, fun _ none => by simp at none⟩
  · obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp inside
    obtain ⟨completion, group⟩ := held k original found
    exact ⟨completion, fun position named => (List.mem_cons.mp named).elim (fun same => same ▸ own) (group position)⟩

/-- Whatever holds of the completion positions and group keys of the records `direct` and `below` hold holds of the
released records' completion positions and of the keys, positions and group keys of the records each keeps. -/
theorem releaseKept_positions (P : Issue → Prop) (context : ScopeOccurrenceId) :
    ∀ (direct below : List CompensableChild), (∀ child ∈ direct, P child.completion ∧ ∀ position ∈ child.group, P position) →
      (∀ child ∈ below, P child.completion ∧ ∀ position ∈ child.group, P position) →
      ∀ record ∈ Feature.Compensation.releaseKept context direct below, P record.completion ∧
        ∀ k kept, record.children[k]? = some kept → P k ∧ P kept.completion ∧ ∀ position ∈ kept.group, P position
  | [], _, _, _, record, member => by simp [Feature.Compensation.releaseKept] at member
  | child :: direct, below, first, rest, record, member => by
    simp only [Feature.Compensation.releaseKept, List.partition_eq_filter_filter, List.mem_cons] at member
    rcases member with rfl | later
    · refine ⟨(first child List.mem_cons_self).1, fun k kept found => ?_⟩
      rw [childRecords_eq] at found
      have named := Laws.State.Keyed.keyedOn_ofList (key := (·.completion)) _ k kept found
      have listed := Laws.State.Keyed.mem_ofList_sub (Laws.State.Keyed.mem_values.mpr ⟨k, found⟩)
      obtain ⟨original, inside, rfl⟩ := List.mem_map.mp listed
      have held := rest original (List.mem_filter.mp inside).1
      exact ⟨named ▸ held.1, held.1, fun position tail => held.2 position (List.mem_of_mem_tail tail)⟩
    · exact releaseKept_positions P context direct _ (fun kept inside => first kept (List.mem_cons_of_mem _ inside))
        (fun kept inside => rest kept (List.mem_filter.mp inside).1) record later

/-- Whatever holds of a record's kept completion positions and group keys holds of its begun children's completion
positions and of the keys, positions and group keys of the records each keeps. -/
theorem begunChildren_positions (P : Issue → Prop) (record : Compensable) (context : ScopeOccurrenceId)
    (held : ∀ child ∈ record.children.values, P child.completion ∧ ∀ position ∈ child.group, P position) :
    ∀ begun ∈ Feature.Compensation.begunChildren record context, P begun.completion ∧
      ∀ k kept, begun.children[k]? = some kept → P k ∧ P kept.completion ∧ ∀ position ∈ kept.group, P position := by
  rw [begunChildren_eq]
  exact releaseKept_positions P context _ _ (fun child inside => held child (List.mem_filter.mp inside).1)
    (fun child inside => held child (List.mem_filter.mp inside).1)

theorem begunChildren_count (record : Compensable) (context : ScopeOccurrenceId) (n : Issue) :
    ((Feature.Compensation.begunChildren record context).flatMap heldCompletions).count n ≤
      (record.children.values.map (·.completion)).count n := by
  have bound := releaseKept_count context n (record.children.values.filter (·.group.isEmpty))
    (record.children.values.filter fun child => !child.group.isEmpty)
  have split := count_partition (·.group.isEmpty) (·.completion) record.children.values n
  rw [begunChildren_eq]
  omega

/-- The records `releaseKept` hands back are filled when each group of `direct` and `below` keeps a record in `below`, no
two records of either share a completion position, and every group key of `below` names one. -/
theorem releaseKept_filled (context : ScopeOccurrenceId) :
    ∀ (direct below : List CompensableChild), (direct.map (·.completion)).Nodup → (below.map (·.completion)).Nodup →
      (∀ child ∈ direct, child.handler = none → ∃ inner ∈ below, inner.group = [child.completion]) →
      (∀ child ∈ below, child.group ≠ []) → GroupsFilled below →
      ∀ record ∈ Feature.Compensation.releaseKept context direct below, Filled record
  | [], _, _, _, _, _, _, record, member => by simp [Feature.Compensation.releaseKept] at member
  | child :: direct, below, apart, belowApart, first, keyed, nested, record, member => by
    simp only [Feature.Compensation.releaseKept, List.partition_eq_filter_filter, List.mem_cons] at member
    obtain ⟨own, apart⟩ := List.nodup_cons.mp apart
    rcases member with rfl | later
    · have values : ∀ kept, kept ∈ (Feature.Compensation.childRecords ((below.filter fun record =>
          record.group.head? == some child.completion).map fun record => { record with group := record.group.tail })).values ↔
            ∃ old ∈ below, old.group.head? = some child.completion ∧ { old with group := old.group.tail } = kept := fun kept => by
        rw [Laws.State.Keyed.values_eq, childRecords_eq, Laws.State.Keyed.mem_ofList (by
          rw [List.map_map]
          exact belowApart.sublist (List.filter_sublist.map CompensableChild.completion))]
        simp only [List.mem_map, List.mem_filter, beq_iff_eq, and_assoc]
      refine ⟨fun group => ?_, fun kept inside group => ?_⟩
      · obtain ⟨inner, inside, direct⟩ := first child List.mem_cons_self group
        exact ⟨_, (values _).mpr ⟨inner, inside, by simp [direct], rfl⟩, by simp [direct]⟩
      · obtain ⟨old, member, head, rfl⟩ := (values kept).mp inside
        obtain ⟨inner, innerIn, direct⟩ := nested old member group
        obtain ⟨position, rest, split⟩ := List.exists_cons_of_ne_nil (keyed old member)
        refine ⟨_, (values _).mpr ⟨inner, innerIn, ?_, rfl⟩, ?_⟩
        · rw [direct, split]; rw [split] at head; exact head
        · simp [direct, split]
    · refine releaseKept_filled context direct _ apart (belowApart.sublist (List.filter_sublist.map _))
        (fun other inside group => ?_) (fun other inside => keyed other (List.mem_filter.mp inside).1)
        (fun other inside group => ?_) record later
      · obtain ⟨inner, innerIn, named⟩ := first other (List.mem_cons_of_mem _ inside) group
        refine ⟨inner, List.mem_filter.mpr ⟨innerIn, ?_⟩, named⟩
        have differs : other.completion ≠ child.completion := fun same => own (List.mem_map.mpr ⟨other, inside, same⟩)
        simp [named, differs]
      · obtain ⟨member, outside⟩ := List.mem_filter.mp inside
        obtain ⟨inner, innerIn, named⟩ := nested other member group
        obtain ⟨position, rest, split⟩ := List.exists_cons_of_ne_nil (keyed other member)
        refine ⟨inner, List.mem_filter.mpr ⟨innerIn, ?_⟩, named⟩
        simp only [split, Function.comp_apply, named] at outside ⊢
        simpa using outside

/-- A begun record's children are filled when it is and its kept records' completion positions are apart. -/
theorem begunChildren_filled {record : Compensable} (context : ScopeOccurrenceId) (filled : Filled record)
    (apart : (record.children.values.map (·.completion)).Nodup) :
    ∀ child ∈ Feature.Compensation.begunChildren record context, Filled child := by
  rw [begunChildren_eq]
  refine releaseKept_filled context _ _ (apart.sublist (List.filter_sublist.map _)) (apart.sublist (List.filter_sublist.map _))
    (fun child inside group => ?_) (fun child inside => by simpa using (List.mem_filter.mp inside).2) (fun child inside group => ?_)
  · obtain ⟨member, direct⟩ := List.mem_filter.mp inside
    obtain ⟨inner, innerIn, named⟩ := filled.2 child member group
    rw [List.isEmpty_iff.mp direct] at named
    exact ⟨inner, List.mem_filter.mpr ⟨innerIn, by simp [named]⟩, by simpa using named⟩
  · obtain ⟨inner, innerIn, named⟩ := filled.2 child (List.mem_filter.mp inside).1 group
    exact ⟨inner, List.mem_filter.mpr ⟨innerIn, by simp [named]⟩, named⟩

/-- A filled group begins with a record. -/
theorem begunChildren_ne_nil {record : Compensable} (context : ScopeOccurrenceId) (filled : Filled record)
    (group : record.handler = none) : Feature.Compensation.begunChildren record context ≠ [] := by
  obtain ⟨child, inside, direct⟩ := filled.1 group
  have member : child ∈ record.children.values.filter (·.group.isEmpty) := List.mem_filter.mpr ⟨inside, by simp [direct]⟩
  rw [begunChildren_eq]
  intro none
  cases shape : record.children.values.filter (·.group.isEmpty) with
  | nil => rw [shape] at member; cases member
  | cons first rest => rw [shape] at none; simp [Feature.Compensation.releaseKept] at none

/-- A record that keeps, flat, the filled records `inner` retained in its scope occurrence is filled where it is no group
around none. -/
theorem kept_filled {inner : List Compensable} {record : Compensable} (filled : ∀ kept ∈ inner, Filled kept)
    (apart : ((inner.flatMap Feature.Compensation.keptRecords).map (·.completion)).Nodup)
    (children : record.children = Feature.Compensation.childRecords (inner.flatMap Feature.Compensation.keptRecords))
    (grouped : record.handler = none → inner ≠ []) : Filled record := by
  have values : ∀ child, child ∈ record.children.values ↔
      ∃ kept ∈ inner, child ∈ Feature.Compensation.keptRecords kept := fun child => by
    rw [children, Laws.State.Keyed.values_eq, childRecords_eq, Laws.State.Keyed.mem_ofList apart, List.mem_flatMap]
  refine ⟨fun group => ?_, fun child inside group => ?_⟩
  · obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil (grouped group)
    exact ⟨_, (values _).mpr ⟨first, List.mem_cons_self, List.mem_cons_self⟩, rfl⟩
  · obtain ⟨kept, member, at_⟩ := (values child).mp inside
    have below : ∀ inner ∈ kept.children.values,
        { inner with group := kept.completion :: inner.group } ∈ record.children.values := fun inner innerIn =>
      (values _).mpr ⟨kept, member, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨inner, innerIn, rfl⟩)⟩
    rcases List.mem_cons.mp at_ with rfl | later
    · obtain ⟨inner, innerIn, direct⟩ := (filled kept member).1 group
      exact ⟨_, below inner innerIn, by simp [direct]⟩
    · obtain ⟨old, oldIn, rfl⟩ := List.mem_map.mp later
      obtain ⟨inner, innerIn, named⟩ := (filled kept member).2 old oldIn group
      exact ⟨_, below inner innerIn, by simp [named]⟩

theorem recordsOf_eq (records : List Compensable) :
    Feature.Compensation.recordsOf records = Laws.State.Keyed.ofList (·.completion) records := by
  unfold Feature.Compensation.recordsOf Laws.State.Keyed.ofList; rfl

/-- No records, keyed, are the empty map. -/
theorem recordsOf_nil : Feature.Compensation.recordsOf ([] : List Compensable) = ∅ := by
  rw [recordsOf_eq]; rfl

/-- The keys of a run's pending records are their completion positions. -/
theorem mem_recordsOf_keys {records : List Compensable} {k : Issue} :
    k ∈ (Feature.Compensation.recordsOf records).keys ↔ ∃ record ∈ records, record.completion = k := by
  rw [recordsOf_eq, Laws.State.Keyed.mem_ofList_keys]

/-- A run's pending records are the records it took, when their completion positions are apart. -/
theorem mem_recordsOf {records : List Compensable} (apart : (records.map (·.completion)).Nodup) {record : Compensable} :
    record ∈ (Feature.Compensation.recordsOf records).values ↔ record ∈ records := by
  rw [Laws.State.Keyed.values_eq, recordsOf_eq, Laws.State.Keyed.mem_ofList apart]

end Kernel.Laws.Compensation
