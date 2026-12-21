module

public import Kernel.Laws.State.Owners
public import Kernel.Laws.State.Touched
public import Kernel.State
public import Kernel.Laws.State.Resumes

/-! # Laws of the kernel state: the retained records' index

The coherence law of `Compensations.retainedIn` (`RetainedIndexedBy`, DC21, DC29) and its upkeep: a writer that moves
the index at the keys it writes keeps it (`retainedReindex_indexed`), the index built in one pass indexes its records
(`retainedOf_indexed`), and the two readers equal the passes over the records they replace (`retainedWithin_eq`,
`dropRetainedIn_retained`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- The index holds, under each scope occurrence, exactly the keys of the records of `records` retained in it, stated
over the two fields so a writer of neither keeps it by definition. -/
def RetainedIndexedBy (index : RetainedIndex) (records : Records Compensable) : Prop :=
  ∀ scope key, key ∈ index.getD scope ∅ ↔ ∃ record, records[key]? = some record ∧ record.scope = scope

/-- The retained-record index's coherence law (DC29): `Compensations.retainedIn` indexes `Compensations.retained`, so
a reader may take the index for a pass over the records (`retainedWithin_eq`, `dropRetainedIn_retained`). -/
abbrev RetainedIndexed (compensation : Compensations) : Prop :=
  RetainedIndexedBy compensation.retainedIn compensation.retained

theorem RetainedIndexedBy.empty : RetainedIndexedBy ∅ ∅ := fun _ _ => by simp

theorem mem_retainedMark (index : RetainedIndex) (key : Issue) (record : Compensable) (scope : ScopeOccurrenceId)
    (other : Issue) :
    other ∈ (retainedMark index key record).getD scope ∅ ↔
      other ∈ index.getD scope ∅ ∨ (other = key ∧ record.scope = scope) := by
  rw [retainedMark_def]
  rw [Std.ExtTreeMap.getD_insert]
  by_cases same : record.scope = scope
  · subst same
    simp only [Std.ReflCmp.compare_self, ↓reduceIte, Std.ExtTreeMap.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq,
      and_true]
    constructor
    · rintro (rfl | inside) <;> simp_all
    · rintro (inside | rfl) <;> simp_all
  · have apart : compare record.scope scope ≠ .eq := fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)
    simp only [apart, ↓reduceIte, same, and_false, or_false]

theorem mem_retainedUnmark (index : RetainedIndex) (key : Issue) (record : Compensable) (scope : ScopeOccurrenceId)
    (other : Issue) :
    other ∈ (retainedUnmark index key record).getD scope ∅ ↔
      other ∈ index.getD scope ∅ ∧ ¬ (other = key ∧ record.scope = scope) := by
  rw [retainedUnmark_def]
  by_cases same : record.scope = scope
  · subst same
    have erased : other ∈ (index.getD record.scope ∅).erase key ↔ other ∈ index.getD record.scope ∅ ∧ ¬ other = key := by
      rw [Std.ExtTreeMap.mem_erase]
      exact ⟨fun ⟨apart, inside⟩ => ⟨inside, fun eq => apart (by rw [eq]; exact Std.ReflCmp.compare_self)⟩,
        fun ⟨inside, apart⟩ => ⟨fun eq => apart (Std.LawfulEqCmp.eq_of_compare eq).symm, inside⟩⟩
    simp only [and_true]
    split
    · rename_i empty
      rw [Std.ExtTreeMap.getD_erase]
      simp only [Std.ReflCmp.compare_self, ↓reduceIte]
      rw [← erased, Std.ExtTreeMap.isEmpty_iff.mp empty]
    · rw [Std.ExtTreeMap.getD_insert]
      simp only [Std.ReflCmp.compare_self, ↓reduceIte]
      exact erased
  · have apart : compare record.scope scope ≠ .eq := fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)
    simp only [same, and_false, not_false_eq_true, and_true]
    split
    · rw [Std.ExtTreeMap.getD_erase]; simp [apart]
    · rw [Std.ExtTreeMap.getD_insert]; simp [apart]

/-- Unmarking, from an index that lists only records of `before`, each record `before` holds at the keys `keys`
leaves exactly the members outside `keys`. -/
theorem mem_unmarkAll {before : Records Compensable} :
    ∀ (keys : List Issue) (index : RetainedIndex),
      (∀ scope key, key ∈ index.getD scope ∅ → ∃ record, before[key]? = some record ∧ record.scope = scope) →
      ∀ scope key, key ∈ (keys.foldl (fun index key => (before[key]?).elim index (retainedUnmark index key)) index).getD
          scope ∅ ↔ key ∈ index.getD scope ∅ ∧ key ∉ keys
  | [], _, _ => by simp
  | head :: rest, index, sound => by
    have step : ∀ scope key, key ∈ ((before[head]?).elim index (retainedUnmark index head)).getD scope ∅ ↔
        key ∈ index.getD scope ∅ ∧ key ≠ head := by
      intro scope key
      cases found : before[head]? with
      | none =>
        simp only [Option.elim]
        refine ⟨fun inside => ⟨inside, fun eq => ?_⟩, fun ⟨inside, _⟩ => inside⟩
        subst eq
        obtain ⟨record, at_, _⟩ := sound _ _ inside
        rw [found] at at_; cases at_
      | some record =>
        simp only [Option.elim]
        rw [mem_retainedUnmark]
        refine ⟨fun ⟨inside, apart⟩ => ⟨inside, fun eq => apart ⟨eq, ?_⟩⟩, fun ⟨inside, apart⟩ => ⟨inside, fun ⟨eq, _⟩ => apart eq⟩⟩
        subst eq
        obtain ⟨other, at_, placed⟩ := sound _ _ inside
        rw [found] at at_; cases at_; exact placed
    rw [List.foldl_cons]
    intro scope key
    rw [mem_unmarkAll rest _ (fun scope key inside => sound scope key ((step scope key).mp inside).1), step]
    simp only [List.mem_cons, not_or, and_assoc]

/-- Marking each record `after` holds at the keys `keys` adds exactly those. -/
theorem mem_markAll {after : Records Compensable} :
    ∀ (keys : List Issue) (index : RetainedIndex) (scope : ScopeOccurrenceId) (key : Issue),
      key ∈ (keys.foldl (fun index key => (after[key]?).elim index (retainedMark index key)) index).getD scope ∅ ↔
        key ∈ index.getD scope ∅ ∨ (key ∈ keys ∧ ∃ record, after[key]? = some record ∧ record.scope = scope)
  | [], _, _, _ => by simp
  | head :: rest, index, scope, key => by
    rw [List.foldl_cons, mem_markAll rest]
    cases found : after[head]? with
    | none =>
      simp only [Option.elim, List.mem_cons]
      constructor
      · rintro (inside | ⟨later, record, at_, placed⟩)
        · exact .inl inside
        · exact .inr ⟨.inr later, record, at_, placed⟩
      · rintro (inside | ⟨rfl | later, record, at_, placed⟩)
        · exact .inl inside
        · rw [found] at at_; cases at_
        · exact .inr ⟨later, record, at_, placed⟩
    | some record =>
      simp only [Option.elim, List.mem_cons]
      rw [mem_retainedMark]
      constructor
      · rintro ((inside | ⟨rfl, placed⟩) | ⟨later, other, at_, placed⟩)
        · exact .inl inside
        · exact .inr ⟨.inl rfl, record, found, placed⟩
        · exact .inr ⟨.inr later, other, at_, placed⟩
      · rintro (inside | ⟨rfl | later, other, at_, placed⟩)
        · exact .inl (.inl inside)
        · rw [found] at at_; cases at_; exact .inl (.inr ⟨rfl, placed⟩)
        · exact .inr ⟨later, other, at_, placed⟩

/-- **The index moved at the keys a writer wrote indexes what it wrote**: the records agreeing outside `keys`, moving
the index at `keys` (`retainedReindex`) keeps it coherent. -/
theorem retainedReindex_indexed {index : RetainedIndex} {before after : Records Compensable} {keys : List Issue}
    (indexed : RetainedIndexedBy index before) (agree : ∀ key, key ∉ keys → after[key]? = before[key]?) :
    RetainedIndexedBy (retainedReindex index before after keys) after := by
  intro scope key
  rw [retainedReindex_def]
  simp only
  rw [mem_markAll, mem_unmarkAll keys index (fun scope key inside => (indexed scope key).mp inside)]
  by_cases listed : key ∈ keys
  · simp [listed]
  · rw [indexed, agree key listed]
    simp [listed]

theorem mem_markEntries (scope : ScopeOccurrenceId) (key : Issue) :
    ∀ (entries : List (Issue × Compensable)) (index : RetainedIndex),
      key ∈ (entries.foldl (fun index entry => retainedMark index entry.1 entry.2) index).getD scope ∅ ↔
        key ∈ index.getD scope ∅ ∨ ∃ entry ∈ entries, entry.1 = key ∧ entry.2.scope = scope
  | [], _ => by simp
  | head :: rest, index => by
    rw [List.foldl_cons, mem_markEntries scope key rest, mem_retainedMark]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((inside | ⟨rfl, placed⟩) | later)
      · exact .inl inside
      · exact .inr (.inl ⟨rfl, placed⟩)
      · exact .inr (.inr later)
    · rintro (inside | ⟨rfl, placed⟩ | later)
      · exact .inl (.inl inside)
      · exact .inl (.inr ⟨rfl, placed⟩)
      · exact .inr later

/-- The index built in one pass indexes its records. -/
theorem retainedOf_indexed (records : Records Compensable) : RetainedIndexedBy (retainedOf records) records := by
  intro scope key
  rw [retainedOf_def]
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList, mem_markEntries]
  simp only [Std.ExtTreeMap.getD_empty, Std.ExtTreeMap.not_mem_empty, false_or]
  constructor
  · rintro ⟨entry, member, rfl, placed⟩
    exact ⟨entry.2, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member, placed⟩
  · rintro ⟨record, found, placed⟩
    exact ⟨(key, record), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl, placed⟩

/-! ## Reading the records off the index -/

theorem mem_insertKeys (bucket : TreeMap Issue Unit compare) (keys : TreeMap Issue Unit compare) (key : Issue) :
    key ∈ bucket.foldl (fun keys key _ => keys.insert key ()) keys ↔ key ∈ keys ∨ key ∈ bucket := by
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  suffices read : ∀ (l : List (Issue × Unit)) (keys : TreeMap Issue Unit compare),
      key ∈ l.foldl (fun keys entry => keys.insert entry.1 ()) keys ↔ key ∈ keys ∨ ∃ entry ∈ l, entry.1 = key by
    rw [read]
    refine or_congr Iff.rfl ⟨fun ⟨entry, member, named⟩ => ?_, fun inside => ?_⟩
    · subst named
      exact Std.ExtTreeMap.isSome_getElem?_iff_mem.mp
        (by rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member]; rfl)
    · obtain ⟨u, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.isSome_getElem?_iff_mem.mpr inside)
      exact ⟨(key, u), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩
  intro l
  induction l with
  | nil => simp
  | cons head rest ih =>
    intro keys
    rw [List.foldl_cons, ih, Std.ExtTreeMap.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((same | inside) | later)
      · exact .inr (.inl same)
      · exact .inl inside
      · exact .inr (.inr later)
    · rintro (inside | same | later)
      · exact .inl (.inr inside)
      · exact .inl (.inl same)
      · exact .inr later

theorem mem_scopeKeys (index : RetainedIndex) (key : Issue) :
    ∀ (scopes : List ScopeOccurrenceId) (keys : TreeMap Issue Unit compare),
      key ∈ scopes.foldl (fun keys scope => (index.getD scope ∅).foldl (fun keys key _ => keys.insert key ()) keys) keys ↔
        key ∈ keys ∨ ∃ scope ∈ scopes, key ∈ index.getD scope ∅
  | [], _ => by simp
  | head :: rest, keys => by
    rw [List.foldl_cons, mem_scopeKeys index key rest, mem_insertKeys]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

/-- **The records read off the index** (`Compensations.retainedWithin`) are the filter of the retained records by scope
occurrence, in the same order, wherever the index indexes them: both are those records in key order. -/
theorem retainedWithin_eq {compensation : Compensations} (indexed : RetainedIndexed compensation)
    (scopes : List ScopeOccurrenceId) :
    compensation.retainedWithin scopes = compensation.retained.values.filter (scopes.contains ·.scope) := by
  have rewrite : compensation.retained.values.filter (scopes.contains ·.scope) =
      ((compensation.retained.toList.map (·.1)).filter fun k => (compensation.retained[k]?).any (scopes.contains ·.scope)).filterMap
        (fun k => (compensation.retained[k]?).filter (scopes.contains ·.scope)) := by
    rw [keys_filterMap, Keyed.values_eq, Keyed.values, List.filter_map]
    rfl
  rw [rewrite]
  rw [retainedWithin_def]
  simp only
  congr 1
  apply eq_of_sorted_mem
  · exact Std.ExtTreeMap.ordered_keys
  · exact (Range.keys_sorted _).filter _
  · intro x
    rw [Std.ExtTreeMap.mem_keys, mem_scopeKeys, List.mem_filter, Range.mem_keys]
    simp only [Std.ExtTreeMap.not_mem_empty, false_or]
    constructor
    · rintro ⟨scope, member, inside⟩
      obtain ⟨record, found, placed⟩ := (indexed scope x).mp inside
      simp [found, placed, member]
    · intro ⟨_, selected⟩
      cases found : compensation.retained[x]? with
      | none => simp [found] at selected
      | some record =>
        simp only [found, Option.any_some, List.contains_iff_mem] at selected
        exact ⟨record.scope, selected, (indexed _ x).mpr ⟨record, found, rfl⟩⟩

/-- The records retained in the one scope occurrence an occurrence may own, read off the index, are the filter by it. -/
theorem retainedWithin_owned {compensation : Compensations} (indexed : RetainedIndexed compensation)
    (owned : Option ScopeOccurrence) :
    ((owned.map fun scope => compensation.retainedWithin [scope.id]).getD []) =
      compensation.retained.values.filter fun record => owned.any (·.id == record.scope) := by
  cases owned with
  | none => simp
  | some scope =>
    simp only [Option.map_some, Option.getD_some, Option.any_some]
    rw [retainedWithin_eq indexed]
    congr 1; funext record
    by_cases same : record.scope = scope.id
    · simp [same]
    · simp [same, Ne.symm same]

/-- **The records `dropRetainedIn` erases** are those retained in the scope occurrences named, wherever the index
indexes them: the filter it replaces. -/
theorem dropRetainedIn_retained {compensation : Compensations} (indexed : RetainedIndexed compensation)
    (scopes : List ScopeOccurrenceId) :
    (compensation.dropRetainedIn scopes).retained =
      compensation.retained.filter fun _ record => !scopes.contains record.scope := by
  rw [dropRetainedIn_eq]
  simp only
  refine Std.ExtTreeMap.ext_getElem? fun x => ?_
  rw [Range.foldl_erase_getElem?, Std.ExtTreeMap.getElem?_filter']
  have listed : x ∈ scopes.flatMap (fun scope => (compensation.retainedIn.getD scope ∅).keys) ↔
      ∃ record, compensation.retained[x]? = some record ∧ record.scope ∈ scopes := by
    simp only [List.mem_flatMap, Std.ExtTreeMap.mem_keys]
    constructor
    · rintro ⟨scope, member, inside⟩
      obtain ⟨record, found, placed⟩ := (indexed scope x).mp inside
      exact ⟨record, found, placed ▸ member⟩
    · rintro ⟨record, found, member⟩
      exact ⟨record.scope, member, (indexed _ x).mpr ⟨record, found, rfl⟩⟩
  cases found : compensation.retained[x]? with
  | none => simp
  | some record =>
    by_cases member : record.scope ∈ scopes
    · simp [listed.mpr ⟨record, found, member⟩, Option.filter_some, member]
    · have absent : x ∉ scopes.flatMap (fun scope => (compensation.retainedIn.getD scope ∅).keys) := fun inside => by
        obtain ⟨other, at_, placed⟩ := listed.mp inside
        rw [found] at at_; cases at_; exact member placed
      simp [absent, Option.filter_some, member]

/-- Dropping by the index keeps a part of the records, coherent or not. -/
theorem dropRetainedIn_sub (compensation : Compensations) (scopes : List ScopeOccurrenceId) :
    Keyed.Sub (compensation.dropRetainedIn scopes).retained compensation.retained := by
  rw [dropRetainedIn_eq]
  simp only [Range.foldl_erase_eq_filter]
  exact Keyed.Sub.filter _ _

/-- The records erased by the index's keys are the filter by scope occurrence, wherever the index indexes them. -/
theorem droppedKeys_eq {compensation : Compensations} (indexed : RetainedIndexed compensation)
    (scopes : List ScopeOccurrenceId) :
    (scopes.flatMap fun scope => (compensation.retainedIn.getD scope ∅).keys).foldl (·.erase ·) compensation.retained =
      compensation.retained.filter fun _ record => !scopes.contains record.scope := by
  have h := dropRetainedIn_retained indexed scopes
  rw [dropRetainedIn_eq] at h
  exact h

theorem dropRetainedIn_indexed {compensation : Compensations} (indexed : RetainedIndexed compensation)
    (scopes : List ScopeOccurrenceId) : RetainedIndexed (compensation.dropRetainedIn scopes) := by
  rw [dropRetainedIn_eq]
  exact retainedReindex_indexed indexed fun key listed => by rw [Range.foldl_erase_getElem?]; simp [listed]

section Fields

variable (compensation : Compensations) (scopes : List ScopeOccurrenceId)

@[simp] theorem dropRetainedIn_runMap : (compensation.dropRetainedIn scopes).runMap = compensation.runMap := by
  rw [dropRetainedIn_eq]
@[simp] theorem dropRetainedIn_holders : (compensation.dropRetainedIn scopes).holders = compensation.holders := by
  rw [dropRetainedIn_eq]
@[simp] theorem dropRetainedIn_resumes : (compensation.dropRetainedIn scopes).resumes = compensation.resumes := by
  rw [dropRetainedIn_eq]
@[simp] theorem dropRetainedIn_triggers : (compensation.dropRetainedIn scopes).triggers = compensation.triggers := by
  rw [dropRetainedIn_eq]
@[simp] theorem dropRetainedIn_touchedRuns :
    (compensation.dropRetainedIn scopes).touchedRuns = compensation.touchedRuns := by
  rw [dropRetainedIn_eq]
@[simp] theorem dropRetainedIn_touchedRetained :
    (compensation.dropRetainedIn scopes).touchedRetained = compensation.touchedRetained := by
  rw [dropRetainedIn_eq]

end Fields

/-! ## The retained-record index through the slot writers -/

/-- `Compensations.putRun` keeps the retained records and their index. -/
theorem putRun_retainedIndexed {compensation : Compensations} (indexed : RetainedIndexed compensation) (run : CompensationRun) :
    RetainedIndexed (compensation.putRun run) := by
  unfold RetainedIndexed; rw [putRun_retainedIn, putRun_retained]; exact indexed

/-- `Compensations.removeRun` keeps the retained records and their index. -/
theorem removeRun_retainedIndexed {compensation : Compensations} (indexed : RetainedIndexed compensation) (key : RunKey) :
    RetainedIndexed (compensation.removeRun key) := by
  unfold RetainedIndexed; rw [removeRun_retainedIn, removeRun_retained]; exact indexed

/-- `Compensations.unholdContext` keeps the retained records and their index. -/
theorem unholdContext_retainedIndexed {compensation : Compensations} (indexed : RetainedIndexed compensation) (key : RunKey) (context : ScopeOccurrenceId) :
    RetainedIndexed (compensation.unholdContext key context) := by
  unfold RetainedIndexed; rw [unholdContext_retainedIn, unholdContext_retained]; exact indexed

/-- Retaining moves the index at the keys it takes and adds, where alone the records change. -/
theorem retain_retainedIn {compensation : Compensations} (indexed : RetainedIndexed compensation) (taken : List Issue)
    (added : List Compensable) :
    RetainedIndexedBy (retainedReindex compensation.retainedIn compensation.retained
        ((compensation.retained.without taken).adding (·.completion) id added) (taken ++ added.map (·.completion)))
      ((compensation.retained.without taken).adding (·.completion) id added) :=
  retainedReindex_indexed indexed fun key outside => by
    simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and] at outside
    rw [adding_getElem?_of_absent _ _ _ _ fun entry inside same => outside.2 entry inside same, without_getElem?]
    simp [outside.1]

/-- Starting a run moves the index at the keys it takes out of retention. -/
theorem startRun_retainedIn {compensation : Compensations} (indexed : RetainedIndexed compensation) (keys : List Issue) :
    RetainedIndexedBy (retainedReindex compensation.retainedIn compensation.retained (compensation.retained.without keys) keys)
      (compensation.retained.without keys) :=
  retainedReindex_indexed indexed fun key outside => by rw [without_getElem?]; simp [outside]

/-- Dropping the runs of scope occurrences keeps the retained records and their index. -/
theorem dropScopes_retainedIndexed {compensation : Compensations} (indexed : RetainedIndexed compensation)
    (inside : List ScopeOccurrenceId) : RetainedIndexed (compensation.dropScopes inside) := by
  unfold RetainedIndexed; rw [dropScopes_retainedIn, dropScopes_retained]; exact indexed

/-! ## The registry's indexes store no empty entry and no zero count -/

/-- The compensation registry's indexes keep no empty entry and no zero count: each writer erases what it empties
(`holdersUnmark`, `reachUnmark`, `countUnmark`, `retainedUnmark`), so with their coherence laws the indexes are the
literal maps of the runs and the retained records (`Kernel.Proofs.Concurrency.Equal.Compact`). -/
structure RegistryCompact (c : Compensations) : Prop where
  holders : NoEmptyEntries c.holders
  resumes : NoEmptyEntries c.resumes
  triggers : ∀ name : InstanceName, c.triggers[name]? ≠ some 0
  retainedIn : NoEmptyEntries c.retainedIn

theorem NoEmptyEntries.holdersMark {holders : Holders} (full : NoEmptyEntries holders) (key : RunKey)
    (contexts : List ScopeOccurrenceId) : NoEmptyEntries (holdersMark holders key contexts) := by
  rw [holdersMark_def]; exact NoEmptyEntries.fold (fun _ _ full => full.insert _ (insert_ne_empty _ _ _)) _ full

theorem NoEmptyEntries.holdersUnmark {holders : Holders} (full : NoEmptyEntries holders) (key : RunKey)
    (contexts : List ScopeOccurrenceId) : NoEmptyEntries (holdersUnmark holders key contexts) := by
  rw [holdersUnmark_def]; exact NoEmptyEntries.fold (fun _ _ full => full.rest _ _) _ full

theorem NoEmptyEntries.retainedReindex {index : RetainedIndex} (full : NoEmptyEntries index)
    (before after : Records Compensable) (keys : List Issue) : NoEmptyEntries (retainedReindex index before after keys) := by
  rw [retainedReindex_def]
  refine NoEmptyEntries.fold (fun m key full => ?_) _ (NoEmptyEntries.fold (fun m key full => ?_) _ full)
  · cases after[key]? with
    | none => exact full
    | some record => rw [Option.elim, retainedMark_def]; exact full.insert _ (insert_ne_empty _ _ _)
  · cases before[key]? with
    | none => exact full
    | some record => rw [Option.elim, retainedUnmark_def]; exact full.rest _ _

theorem RegistryCompact.putRun {c : Compensations} (at_ : RegistryCompact c) (run : CompensationRun) :
    RegistryCompact (c.putRun run) := by
  rw [putRun_def]
  exact ⟨(at_.holders.holdersUnmark _ _).holdersMark _ _, (at_.resumes.reachMark _).reachUnmark _,
    countUnmark_noZero (countMark_noZero at_.triggers _) _, at_.retainedIn⟩

theorem RegistryCompact.removeRun {c : Compensations} (at_ : RegistryCompact c) (key : RunKey) :
    RegistryCompact (c.removeRun key) := by
  rw [removeRun_def]
  exact ⟨at_.holders.holdersUnmark _ _, at_.resumes.reachUnmark _, countUnmark_noZero at_.triggers _, at_.retainedIn⟩

theorem RegistryCompact.unholdContext {c : Compensations} (at_ : RegistryCompact c) (key : RunKey)
    (context : ScopeOccurrenceId) : RegistryCompact (c.unholdContext key context) := by
  rw [unholdContext_def]
  exact ⟨at_.holders.holdersUnmark _ _, at_.resumes, at_.triggers, at_.retainedIn⟩

theorem RegistryCompact.dropScopes {c : Compensations} (at_ : RegistryCompact c) (inside : List ScopeOccurrenceId) :
    RegistryCompact (c.dropScopes inside) :=
  dropScopes_induct RegistryCompact (fun _ key at_ => at_.removeRun key) inside c at_

theorem RegistryCompact.dropRetainedIn {c : Compensations} (at_ : RegistryCompact c) (scopes : List ScopeOccurrenceId) :
    RegistryCompact (c.dropRetainedIn scopes) := by
  rw [dropRetainedIn_eq]
  exact ⟨at_.holders, at_.resumes, at_.triggers, at_.retainedIn.retainedReindex _ _ _⟩

/-- Starting a run keeps the registry compact: `putRun` moves the run's indexes and the retained index moves at the
keys the run takes (`State.startRun`). -/
theorem RegistryCompact.startRun {c : Compensations} (at_ : RegistryCompact c) (run : CompensationRun)
    (kept : Records Compensable) (keys : List Issue) {marked : Records Unit} :
    RegistryCompact { c.putRun run with
      retained := kept, touchedRetained := marked, retainedIn := retainedReindex c.retainedIn c.retained kept keys } :=
  ⟨(at_.putRun run).holders, (at_.putRun run).resumes, (at_.putRun run).triggers, at_.retainedIn.retainedReindex _ _ _⟩

/-- Replacing the retained records and moving their index at some keys keeps the registry compact (`State.retain`,
`State.startRun`, `State.renameSlots`). -/
theorem RegistryCompact.reindex {c : Compensations} (at_ : RegistryCompact c) (retained : Records Compensable)
    (keys : List Issue) {touched : Records Unit} :
    RegistryCompact { c with retained, touchedRetained := touched, retainedIn := retainedReindex c.retainedIn c.retained retained keys } :=
  ⟨at_.holders, at_.resumes, at_.triggers, at_.retainedIn.retainedReindex _ _ _⟩

end Kernel.Laws.State
