module

public import Kernel.Laws.Step.Compacted
public import Kernel.Laws.Step.Activations
public import Kernel.Laws.State
public import Kernel.Laws.State.CalledKept
public import Kernel.Laws.State.Committed
public import Kernel.Laws.Step.Covers

/-! # Laws of the step function: the commit's renaming of the state's indexes (DC21, DC29)

The commit's renaming moves each index at the entries it finds (`State.renameIndexes`): their contributions unmarked
and their moved ones marked. Wherever the touched keys cover the state (`RenameCovers`), every other entry is fixed and
the moved map's entries are the left-out ones and the moved ones (`Keyed.MovedAt.count_shift`), so the index keeps
counting what it counts (`renameState_busy`, `renameState_reach`, `renameState_called`); the reference index erases the keys
of the occurrences it finds and puts their renamed records' (`renameState_refs`).
The idle reports the renaming keeps close the module. `Kernel.Laws.Step.CompactedKeys` reads them for `WellFormed`
across the commit. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel Kernel.Laws.State.Keyed

theorem filterMap_eq_flatMap {α β : Type} (f : α → Option β) : ∀ l : List α, l.filterMap f = l.flatMap fun a => (f a).toList
  | [] => rfl
  | a :: rest => by
    cases h : f a <;> simp [h, filterMap_eq_flatMap f rest]

variable {r p : Issue → Issue} {c : Continuation → Continuation} {s : State}

/-- **The renaming keeps the busy index counted** wherever the touched keys cover the state. -/
theorem renameState_busy (covers : RenameCovers r p c s) (counted : BusyCounted s) : BusyCounted (renameState r p c s) := by
  cases bulk : bulkRename s
  case true =>
    obtain ⟨renamed, made⟩ := renameState_recounted r p c bulk
    rw [made]
    exact (BusyCounted.recount renamed).frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)
  obtain ⟨index, -⟩ := renameState_indexes r p c bulk
  obtain ⟨scopes, occurrences, items, ⟨parked, held⟩⟩ := covers.moved
  obtain ⟨scopeMap, occurrenceMap, openItems, ⟨parkedMap, heldMap, tokens⟩⟩ := renameState_maps r p c s
  have tokens : allQueuedTokens (renameState r p c s) = allQueuedTokens s := by
    unfold allQueuedTokens; rw [tokens.1, tokens.2]
  refine counted.shift _ _ index fun x => ?_
  have sc := scopes.count_shift (fun e => e.2.parent.toList) x
  have oc := occurrences.count_shift (fun e => Occurrence.busy e.2) x
  have it := items.count_shift (fun e => OpenItem.busy e.2) x
  have pa := parked.count_shift (fun e => [e.1.scope]) x
  have he := held.count_shift (fun e => [e.2.scope]) x
  rw [busyScopes_count, busyScopes_count, TouchedEntries.touchedBusy_eq, TouchedEntries.touchedBusy_eq, TouchedFound.renameFound_eq,
    TouchedFound.countedEntries_eq, TouchedFound.countedEntries_eq, tokens]
  simp only [keptAlive_eq, scopeList_eq, occurrenceList_eq, values, itemList_toList,
    Laws.State.parkedList_def, heldList_toList, scopeMap, occurrenceMap, openItems, parkedMap, heldMap, filterMap_eq_flatMap,
    List.flatMap_map, List.map_map, List.count_append, Function.comp_def] at sc oc it pa he ⊢
  simp only [List.map_eq_flatMap] at pa he ⊢
  omega

/-- The renaming keeps the busy index compact: it recounts it, or moves it by marks and unmarks. -/
theorem renameState_busyCompact (compact : BusyCompact s) : BusyCompact (renameState r p c s) := by
  cases bulk : bulkRename s
  case true =>
    obtain ⟨renamed, made⟩ := renameState_recounted r p c bulk
    rw [made]
    exact (BusyCompact.recount renamed).frame rfl
  obtain ⟨index, -⟩ := renameState_indexes r p c bulk
  exact compact.shift _ _ index

/-- The renaming keeps the called-instance counts free of zeros: it recounts them, or moves them by marks and unmarks. -/
theorem renameState_calledCompact (full : ∀ name : InstanceName, s.calledIn[name]? ≠ some 0) :
    ∀ name : InstanceName, (renameState r p c s).calledIn[name]? ≠ some 0 := by
  cases bulk : bulkRename s
  case true =>
    obtain ⟨renamed, made⟩ := renameState_recounted r p c bulk
    rw [made]
    exact countMark_noZero (fun _ => by simp) _
  obtain ⟨-, -, index, -⟩ := renameState_indexes r p c bulk
  rw [index]
  exact countUnmark_noZero (countMark_noZero full _) _

/-- **The renaming keeps the reach index counted** wherever the touched keys cover the state. -/
theorem renameState_reach (covers : RenameCovers r p c s) (counted : ReachCounted s) : ReachCounted (renameState r p c s) := by
  cases bulk : bulkRename s
  case true =>
    obtain ⟨renamed, made⟩ := renameState_recounted r p c bulk
    rw [made]
    exact (ReachCounted.recount renamed).kept rfl rfl rfl rfl rfl rfl
  obtain ⟨-, index, -⟩ := renameState_indexes r p c bulk
  obtain ⟨scopes, -, items, ⟨parked, held⟩⟩ := covers.moved
  obtain ⟨scopeMap, -, openItems, ⟨parkedMap, heldMap, tokens⟩⟩ := renameState_maps r p c s
  have tokens : allQueuedTokens (renameState r p c s) = allQueuedTokens s := by
    unfold allQueuedTokens; rw [tokens.1, tokens.2]
  refine counted.shift _ _ index fun x => ?_
  have sc := scopes.count_shift (fun e => ScopeOccurrence.elementReach e.2) x
  have it := items.count_shift (fun e => OpenItem.elementReach e.2) x
  have pa := parked.count_shift (fun e => Parked.reach { occurrence := e.1, flow := e.2 }) x
  have he := held.count_shift (fun e => Held.reach { occurrence := e.1, scope := e.2.scope }) x
  rw [reachEntries_count, reachEntries_count, TouchedEntries.touchedReach_eq, TouchedEntries.touchedReach_eq, TouchedFound.renameFound_eq,
    TouchedFound.countedEntries_eq, TouchedFound.countedEntries_eq, tokens]
  simp only [scopeList_eq, values, itemList_toList, Laws.State.parkedList_def, heldList_toList, scopeMap, openItems, parkedMap, heldMap,
    List.flatMap_map, List.count_append] at sc it pa he ⊢
  omega

/-- **The renaming keeps the called-instance index counted** wherever the touched keys cover the state. -/
theorem renameState_called (covers : RenameCovers r p c s) (indexed : CalledIndexed s) :
    CalledIndexed (renameState r p c s) := by
  cases bulk : bulkRename s
  case true =>
    obtain ⟨renamed, made⟩ := renameState_recounted r p c bulk
    rw [made]
    exact (CalledIndexed.recount renamed).frame rfl rfl
  obtain ⟨-, -, index, -⟩ := renameState_indexes r p c bulk
  obtain ⟨scopes, -⟩ := covers.moved
  obtain ⟨scopeMap, -⟩ := renameState_maps r p c s
  refine indexed.shift _ _ index fun x => ?_
  have sc := scopes.count_shift (fun e => e.2.calledInstance.toList) x
  rw [TouchedFound.renameFound_eq, TouchedFound.countedEntries_eq, TouchedFound.countedEntries_eq]
  simp only [scopeList_eq, values, scopeMap, filterMap_eq_flatMap, List.flatMap_map, List.map_map,
    Function.comp_def] at sc ⊢
  omega

/-- Erasing the keys of found records is erasing the index at their identities. -/
theorem eraseFound_refs (m : OccurrenceMap) (f : Occurrence → OccurrenceKey) :
    ∀ (found : List (OccurrenceId × Occurrence)), (∀ e ∈ found, m[e.1]? = some e.2) → ∀ refs : RefIndex,
      (found.map (·.2)).foldl (fun refs o => refs.erase (f o)) refs = (found.map (·.1)).foldl (eraseBy f m) refs
  | [], _, _ => rfl
  | e :: rest, inside, refs => by
    simp only [List.map_cons, List.foldl_cons]
    have step : eraseBy f m refs e.1 = refs.erase (f e.2) := by
      unfold eraseBy; rw [inside e List.mem_cons_self]
    rw [step]
    exact eraseFound_refs m f rest (fun e' member => inside e' (List.mem_cons_of_mem _ member)) _

/-- **The renaming keeps the reference index coherent** wherever the touched keys cover the state, the renamed state's
occurrences sit under their own keys with their keys apart, and every occurrence under a key the commit does not move
keeps its key. -/
theorem renameState_refs (covers : RenameCovers r p c s) (indexed : RefsIndexed s) (apart : KeysApart (key s) s.occurrenceMap)
    (keyedAfter : OccurrencesKeyed (renameState r p c s).occurrenceMap)
    (apartAfter : KeysApart (key (renameState r p c s)) (renameState r p c s).occurrenceMap)
    (fixed : ∀ (k : OccurrenceId) o, s.occurrenceMap[k]? = some o → k.ordinal.isFresh = false → key (renameState r p c s) o = key s o) :
    RefsIndexed (renameState r p c s) := by
  cases bulk : bulkRename s
  case true =>
    obtain ⟨renamed, made⟩ := renameState_recounted r p c bulk
    have keys : key (renameState r p c s) = key renamed := by rw [key_in, key_in, made]
    unfold RefsIndexed
    rw [keys] at apartAfter ⊢
    rw [made] at keyedAfter apartAfter ⊢
    exact refsOf_indexed keyedAfter apartAfter
  obtain ⟨-, -, -, ⟨-, -, -, -, refs⟩⟩ := renameState_indexes r p c bulk
  have keys : (renamedContent r p c s).keyOf = key (renameState r p c s) := by
    rw [keyOf_eq_key, key_in, key_in, (renamedContent_keys r p c s).1, (renamedContent_keys r p c s).2]
  have refsEq : (renameState r p c s).refs =
      ((touchedFoundOf s).occurrences.map fun e => renameOccurrence r p c e.2).foldl
        (fun refs o => refs.insert (key (renameState r p c s) o) o.id)
        (((touchedFoundOf s).occurrences.map (·.2)).foldl (fun refs o => refs.erase (key s o)) s.refs) := by
    rw [refs, keys, keyOf_eq_key, TouchedFound.countedEntries_eq, TouchedFound.countedEntries_eq,
      TouchedFound.renameFound_eq]
    simp only [List.map_map, Function.comp_def]
  rw [touchedFoundOf_occurrences] at refsEq
  have occurrences := (covers.occurrences.movedAt (bound := (issueCounts s.issued).occurrences)).moveFound_eq rfl
  have mapEq : (renameState r p c s).occurrenceMap =
      ((touchedFound (·.ordinal.isFresh) (issueCounts s.issued).occurrences (fun _ => freshOccurrences s.issued)
        s.occurrenceMap).map fun e => renameOccurrence r p c e.2).foldl (fun m o => m.insert o.id o)
        ((touchedFound (·.ordinal.isFresh) (issueCounts s.issued).occurrences (fun _ => freshOccurrences s.issued)
          s.occurrenceMap).foldl (fun kept e => kept.erase e.1) s.occurrenceMap) := by
    rw [(renameState_maps r p c s).2.1, ← occurrences, moveFound_def]
    simp only [List.foldl_map]
  obtain ⟨T, on, still⟩ := touchedFound_on (m := s.occurrenceMap) (moves := fun id : OccurrenceId => id.ordinal.isFresh)
    (touched := freshOccurrences s.issued) (issueCounts s.issued).occurrences covers.occurrences.listed
    covers.occurrences.distinct
  generalize touchedFound (·.ordinal.isFresh) (issueCounts s.issued).occurrences (fun _ => freshOccurrences s.issued)
    s.occurrenceMap = found at on refsEq mapEq
  have inside : ∀ e ∈ found, s.occurrenceMap[e.1]? = some e.2 := fun e member => ((on.mem e).mp member).2
  have erased := RefsBy.eraseAll apart (found.map (·.1)) s.refs s.occurrenceMap indexed fun _ _ at_ => at_
  have mapErase : (found.map (·.1)).foldl (·.erase ·) s.occurrenceMap =
      found.foldl (fun kept e => kept.erase e.1) s.occurrenceMap := List.foldl_map ..
  rw [← eraseFound_refs s.occurrenceMap (key s) found inside, mapErase] at erased
  -- Every record the commit does not find stays under a key it does not move, so it keeps its key.
  have kept : RefsBy (key (renameState r p c s))
      ((found.map (·.2)).foldl (fun refs o => refs.erase (key s o)) s.refs)
      (found.foldl (fun kept e => kept.erase e.1) s.occurrenceMap) :=
    erased.congr (fun _ => rfl) fun id o at_ => by
      rw [eraseFound_getElem?] at at_
      split at at_
      · cases at_
      · rename_i missing
        have notFound : ¬ T id := fun found' => missing ⟨(id, o), (on.mem (id, o)).mpr ⟨found', at_⟩, rfl⟩
        exact fixed id o at_ (still id o at_ notFound)
  have nodup : ((found.map fun e => renameOccurrence r p c e.2).map (·.id)).Nodup := by
    rw [List.map_map]
    refine List.pairwise_map.mpr (on.nodup.imp_of_mem fun {a b} am bm differ same => differ ?_)
    have av := inside a am
    have bv := inside b bm
    have keysSame : a.1 = b.1 := covers.occurrences.apart a.1 a.2 b.1 b.2 av bv same
    rw [keysSame, bv] at av
    exact Prod.ext keysSame (Option.some.inj av).symm
  -- A renamed record lands under no key the erasure leaves: a record left there stays put, and the renaming keeps keys
  -- apart.
  have absent : ∀ o ∈ found.map (fun e => renameOccurrence r p c e.2),
      (found.foldl (fun kept e => kept.erase e.1) s.occurrenceMap)[o.id]? = none := by
    intro o member
    obtain ⟨e, eIn, rfl⟩ := List.mem_map.mp member
    rw [eraseFound_getElem?]
    split
    · rfl
    · rename_i missing
      cases at_ : s.occurrenceMap[(renameOccurrence r p c e.2).id]? with
      | none => rfl
      | some v =>
        exfalso
        have notFound : ¬ T (renameOccurrence r p c e.2).id := fun found' =>
          missing ⟨_, (on.mem (_, v)).mpr ⟨found', at_⟩, rfl⟩
        have stays := congrArg Prod.fst (covers.occurrences.fixes _ v at_ (still _ v at_ notFound))
        simp only at stays
        have same : e.1 = (renameOccurrence r p c e.2).id :=
          covers.occurrences.apart e.1 e.2 _ v (inside e eIn) at_ (by simp only; rw [stays])
        exact missing ⟨e, eIn, same⟩
  unfold RefsIndexed
  rw [refsEq, mapEq]
  exact kept.insertAll _ _ _ nodup absent (by rw [← mapEq]; exact apartAfter)

/-- The owner index with the scope keys: what an owner drop or put keeps, each scope occurrence under its own key. -/
def OwnersKeyed (index : OwnerIndex) (m : ScopeMap) : Prop := OwnersIndexedBy index m ∧ ScopesKeyed m

theorem OwnersKeyed.leave {index : OwnerIndex} {m : ScopeMap} (keyed : OwnersKeyed index m) (e : ScopeOccurrenceId × ScopeOccurrence)
    (found : m[e.1]? = some e.2) : OwnersKeyed (ownersDrop index e.2.id e.2.occurrence) (m.erase e.1) := by
  have named : e.2.id = e.1 := keyed.2 _ _ found
  have owner : ownerIn m e.1 = e.2.occurrence := by simp [ownerIn, found]
  refine ⟨?_, fun k v at_ => ?_⟩
  · rw [named, ← owner]; exact keyed.1.leave e.1
  · rw [Std.ExtTreeMap.getElem?_erase] at at_
    split at at_
    · cases at_
    · exact keyed.2 k v at_

theorem OwnersKeyed.enter {index : OwnerIndex} {m : ScopeMap} (keyed : OwnersKeyed index m) (e : ScopeOccurrenceId × ScopeOccurrence)
    (absent : m[e.1]? = none) (named : e.2.id = e.1) :
    OwnersKeyed (ownersPut index e.2.id e.2.occurrence) (m.insert e.1 e.2) := by
  have owner : ownerIn m e.1 = none := by simp [ownerIn, absent]
  refine ⟨?_, fun k v at_ => ?_⟩
  · have entered := keyed.1.enter e.1 e.2
    rw [owner, Laws.State.ownersDrop_none] at entered
    rw [named]; exact entered
  · rw [Std.ExtTreeMap.getElem?_insert] at at_
    split at at_
    · rename_i same; cases at_; rw [named]; exact Std.LawfulEqCmp.compare_eq_iff_eq.mp same
    · exact keyed.2 k v at_

/-- The item index with the item keys, as `OwnersKeyed`. -/
def ItemsKeyed {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] (named : OpenItem → Option κ) (index : ItemIndex κ)
    (m : OpenItems) : Prop := ItemsIndexedBy index m named ∧ KeyedBy m

theorem ItemsKeyed.leave {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {named : OpenItem → Option κ}
    {index : ItemIndex κ} {m : OpenItems} (keyed : ItemsKeyed named index m) (e : ItemKey × OpenItem)
    (found : m[e.1]? = some e.2) : ItemsKeyed named (itemsDrop index e.2.id (named e.2)) (m.erase e.1) := by
  have key : e.2.id = e.1 := keyed.2 _ _ found
  refine ⟨?_, fun k v at_ => ?_⟩
  · rw [key]
    exact keyed.1.erase e.1 fun k' at_ => by simpa [namedIn, found] using at_
  · rw [Std.ExtTreeMap.getElem?_erase] at at_
    split at at_
    · cases at_
    · exact keyed.2 k v at_

theorem ItemsKeyed.enter {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {named : OpenItem → Option κ}
    {index : ItemIndex κ} {m : OpenItems} (keyed : ItemsKeyed named index m) (e : ItemKey × OpenItem)
    (absent : m[e.1]? = none) (key : e.2.id = e.1) : ItemsKeyed named (itemsPut index e.2.id (named e.2)) (m.insert e.1 e.2) := by
  have none_ : namedIn m named e.2.id = none := by simp [namedIn, key, absent]
  refine ⟨?_, fun k v at_ => ?_⟩
  · have entered := keyed.1.put e.2
    rw [none_, key, Laws.State.itemsDrop_none] at entered
    rw [key]; exact entered
  · rw [Std.ExtTreeMap.getElem?_insert] at at_
    split at at_
    · rename_i same; cases at_; rw [key]; exact Std.LawfulEqCmp.compare_eq_iff_eq.mp same
    · exact keyed.2 k v at_

/-- **The renaming keeps the owner index** wherever the touched keys cover the state and every scope occurrence sits
under its own key. -/
theorem renameState_owners (covers : RenameCovers r p c s) (keyed : ScopesKeyed s.scopeMap)
    (indexed : OwnersIndexedBy s.owners s.scopeMap) :
    OwnersIndexedBy (renameState r p c s).owners (renameState r p c s).scopeMap := by
  cases bulk : bulkRename s
  case true =>
    obtain ⟨renamed, made⟩ := renameState_recounted r p c bulk
    rw [made]
    exact ownersOf_indexed renamed.scopeMap
  obtain ⟨-, -, -, ⟨index, -⟩⟩ := renameState_indexes r p c bulk
  obtain ⟨scopes, -⟩ := covers.moved
  obtain ⟨scopeMap, -⟩ := renameState_maps r p c s
  have moved := scopes.indexed OwnersKeyed (fun i e => ownersDrop i e.2.id e.2.occurrence)
    (fun i e => ownersPut i e.2.id e.2.occurrence) (fun e => e.2.id = e.1) (fun _ _ e keyed found => keyed.leave e found)
    (fun _ _ e keyed absent named => keyed.enter e absent named) (fun _ _ _ => rfl) ⟨indexed, keyed⟩
  rw [scopes.moveFound_eq rfl] at moved
  simp only [List.foldl_map] at moved
  rw [index, scopeMap, TouchedFound.renameFound_eq, TouchedFound.countedEntries_eq, TouchedFound.countedEntries_eq]
  simp only [List.foldl_map]
  exact moved.1

/-- **The renaming keeps an item index** (`attached`, `elements`) wherever the touched keys cover the state and every
item sits under its own key. -/
theorem renameState_items {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] (named : OpenItem → Option κ)
    (covers : RenameCovers r p c s) (keyed : KeyedBy s.openItems) {index : ItemIndex κ}
    (indexed : ItemsIndexedBy index s.openItems named) :
    ItemsIndexedBy (((touchedFoundOf s).renameFound r p c).countedEntries.items.foldl (fun index item => itemsPut index item.id (named item))
      ((touchedFoundOf s).countedEntries.items.foldl (fun index item => itemsDrop index item.id (named item)) index))
      (renameState r p c s).openItems named := by
  obtain ⟨-, -, items, -⟩ := covers.moved
  obtain ⟨-, -, openItems, -⟩ := renameState_maps r p c s
  have moved := items.indexed (ItemsKeyed named) (fun i e => itemsDrop i e.2.id (named e.2))
    (fun i e => itemsPut i e.2.id (named e.2)) (fun e => e.2.id = e.1) (fun _ _ e keyed found => keyed.leave e found)
    (fun _ _ e keyed absent key => keyed.enter e absent key) (fun _ _ _ => rfl) ⟨indexed, keyed⟩
  rw [items.moveFound_eq rfl] at moved
  simp only [List.foldl_map] at moved
  rw [openItems, TouchedFound.renameFound_eq, TouchedFound.countedEntries_eq, TouchedFound.countedEntries_eq]
  simp only [List.foldl_map]
  exact moved.1

theorem renameState_attached (covers : RenameCovers r p c s) (keyed : KeyedBy s.openItems) (indexed : AttachedIndexed s) :
    AttachedIndexed (renameState r p c s) := by
  cases bulk : bulkRename s
  case true =>
    obtain ⟨renamed, made⟩ := renameState_recounted r p c bulk
    rw [made]
    exact itemsOf_indexed _ renamed.openItems
  obtain ⟨-, -, -, ⟨-, index, -⟩⟩ := renameState_indexes r p c bulk
  show ItemsIndexedBy (renameState r p c s).attached _ _
  rw [index]
  exact renameState_items _ covers keyed indexed

theorem renameState_elements (covers : RenameCovers r p c s) (keyed : KeyedBy s.openItems) (indexed : ElementsIndexed s) :
    ElementsIndexed (renameState r p c s) := by
  cases bulk : bulkRename s
  case true =>
    obtain ⟨renamed, made⟩ := renameState_recounted r p c bulk
    rw [made]
    exact itemsOf_indexed _ renamed.openItems
  obtain ⟨-, -, -, ⟨-, -, index, -⟩⟩ := renameState_indexes r p c bulk
  show ItemsIndexedBy (renameState r p c s).elements _ _
  rw [index]
  exact renameState_items _ covers keyed indexed

/-! ## The idle reports -/

theorem mem_insertFold {f : ScopeOccurrenceId → ScopeOccurrenceId} {x : ScopeOccurrenceId} :
    ∀ (l : List ScopeOccurrenceId) (set : TreeMap ScopeOccurrenceId Unit compare),
      x ∈ set ∨ (∃ a ∈ l, f a = x) → x ∈ l.foldl (fun kept scope => kept.insert (f scope) ()) set
  | [], _, held => by
    rcases held with held | ⟨_, inside, _⟩
    · exact held
    · cases inside
  | a :: rest, set, held => by
    simp only [List.foldl_cons]
    refine mem_insertFold rest _ ?_
    rcases held with held | ⟨b, inside, named⟩
    · exact .inl (Std.ExtTreeMap.mem_insert.mpr (.inr held))
    · rcases List.mem_cons.mp inside with rfl | inside
      · exact .inl (Std.ExtTreeMap.mem_insert.mpr (.inl (by rw [named]; exact Std.ReflCmp.compare_self)))
      · exact .inr ⟨b, inside, named⟩

theorem mem_eraseFold {x : ScopeOccurrenceId} : ∀ (l : List ScopeOccurrenceId) (set : TreeMap ScopeOccurrenceId Unit compare),
    x ∈ set → x ∉ l → x ∈ l.foldl (fun kept scope => kept.erase scope) set
  | [], _, held, _ => held
  | a :: rest, set, held, out => by
    simp only [List.foldl_cons]
    refine mem_eraseFold rest _ (Std.ExtTreeMap.mem_erase.mpr ⟨fun same => out ?_, held⟩)
      fun inside => out (List.mem_cons_of_mem _ inside)
    rw [← Std.LawfulEqCmp.compare_eq_iff_eq.mp same]; exact List.mem_cons_self

/-- **The renamed seed set holds each scope occurrence the seed set held, renamed**, given that the renaming fixes it
unless it is listed (`State.renameIdled`). -/
theorem mem_renameIdled {scopes : List ScopeOccurrenceId} {idled : IdleReports} {y : ScopeOccurrenceId}
    (held : y ∈ idled.getD (.ofRoot .seed) ∅) (moves : y ∈ scopes ∨ renameScope r y = y) :
    renameScope r y ∈ (renameIdled r scopes idled).getD (.ofRoot .seed) ∅ := by
  rw [renameIdled_eq]
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?] at held
  cases at_ : idled[UnitKey.ofRoot .seed]? with
  | none => rw [at_] at held; simp at held
  | some seeded =>
    rw [at_] at held
    simp only [Option.getD_some] at held
    simp only [Std.ExtTreeMap.getD_insert_self]
    rcases moves with inside | fixed
    · exact mem_insertFold _ _ (.inr ⟨y, List.mem_filter.mpr ⟨inside, Std.ExtTreeMap.contains_iff_mem.mpr held⟩, rfl⟩)
    · rw [fixed]
      by_cases there : y ∈ scopes.filter seeded.contains
      · exact mem_insertFold _ _ (.inr ⟨y, there, fixed⟩)
      · exact mem_insertFold _ _ (.inl (mem_eraseFold _ _ held there))

/-- **The renaming counts each scope occurrence busy at least as often, renamed, as the state did**: every family's
busy entry moves with its entry, given no queued token and parents that rename with their children. -/
theorem renameState_busy_le (covers : RenameCovers r p c s) (tokens : allQueuedTokens s = [])
    (parents : ∀ (k : ScopeOccurrenceId) (v : ScopeOccurrence), s.scopeMap[k]? = some v → (renameScope r v.id).parent? = v.id.parent?.map (renameScope r))
    (y : ScopeOccurrenceId) : s.busyScopes.count y ≤ (renameState r p c s).busyScopes.count (renameScope r y) := by
  obtain ⟨scopes, occurrences, items, ⟨parked, held⟩⟩ := covers.moved
  obtain ⟨scopeMap, occurrenceMap, openItems, ⟨parkedMap, heldMap, batch, queued⟩⟩ := renameState_maps r p c s
  have renamedTokens : allQueuedTokens (renameState r p c s) = allQueuedTokens s := by
    unfold allQueuedTokens; rw [batch, queued]
  have it := count_moveAll_le items.apart (fun e => OpenItem.busy e.2) (fun e => OpenItem.busy e.2) (renameScope r)
    (fun e _ => renameOpenItem_busy r e.2) y
  have oc := count_moveAll_le occurrences.apart (fun e => Occurrence.busy e.2) (fun e => Occurrence.busy e.2)
    (renameScope r) (fun e _ => renameOccurrence_busy r p c e.2) y
  have sc := count_moveAll_le scopes.apart (fun e => e.2.parent.toList) (fun e => e.2.parent.toList) (renameScope r)
    (fun e found => by simp only [ScopeOccurrence.parent, renameScopeOccurrence_id, parents e.1 e.2 found, Option.toList_map]) y
  have pa := count_moveAll_le parked.apart (fun e => [e.1.scope]) (fun e => [e.1.scope]) (renameScope r)
    (fun e _ => by simp only [renameId_scope, List.map_cons, List.map_nil]) y
  have he := count_moveAll_le held.apart (fun e => [e.2.scope]) (fun e => [e.2.scope]) (renameScope r) (fun _ _ => rfl) y
  rw [busyScopes_count, busyScopes_count, renamedTokens, tokens]
  simp only [keptAlive_eq, scopeList_eq, occurrenceList_eq, values, itemList_toList, Laws.State.parkedList_def, heldList_toList, scopeMap,
    occurrenceMap, openItems, parkedMap, heldMap, filterMap_eq_flatMap, List.flatMap_map, List.map_map, List.count_append,
    List.map_nil, List.count_nil, Function.comp_def] at it oc sc pa he ⊢
  simp only [List.map_eq_flatMap] at pa he ⊢
  -- the parked move as `renameState_maps` states it, which `simp` leaves eta-expanded in the goal alone
  have pa' : ((s.slots.parkedMap.toList).flatMap fun e => [e.1.scope]).count y ≤
      (((moveAll (fun k f => (renameId r k, f)) s.slots.parkedMap).toList).flatMap fun e => [e.1.scope]).count
        (renameScope r y) := pa
  omega

/-- **The renaming keeps every idle scope occurrence reported** wherever the touched keys cover the state, it reports
its idle ones under the seed unit alone, no token is queued, and parents and the root rename with the keys. -/
theorem renameState_tracked (covers : RenameCovers r p c s) (keyed : ScopesKeyed s.scopeMap) (counted : BusyCounted s)
    (seeded : ∀ unit y, y ∈ s.idled.getD unit ∅ → unit = .ofRoot .seed) (tokens : allQueuedTokens s = [])
    (parents : ∀ (k : ScopeOccurrenceId) (v : ScopeOccurrence), s.scopeMap[k]? = some v → (renameScope r v.id).parent? = v.id.parent?.map (renameScope r))
    (root : renameScope r State.root = State.root) (tracked : IdleTracked s) : IdleTracked (renameState r p c s) := by
  cases bulk : bulkRename s
  case true =>
    obtain ⟨renamed, made⟩ := renameState_recounted r p c bulk
    rw [made]
    intro entry member framed notRoot idle
    simp only [Laws.State.idleSeed_def]
    refine ⟨.ofRoot .seed, mem_idleReport.mpr (.inr ⟨rfl, List.mem_filter.mpr ⟨List.mem_map_of_mem
      (List.mem_filter.mpr ⟨member, by simp [framed]⟩), ?_⟩, notRoot⟩)⟩
    simpa [Laws.State.idle_def] using idle
  obtain ⟨-, -, -, ⟨-, -, -, idled, -⟩⟩ := renameState_indexes r p c bulk
  have busy := renameState_busy covers counted
  obtain ⟨scopes, -⟩ := covers.moved
  obtain ⟨scopeMap, -⟩ := renameState_maps r p c s
  intro entry member framed notRoot idle
  obtain ⟨k', at_⟩ := mem_scopeList.mp member
  rw [scopeMap, moveAll_getElem? scopes.apart] at at_
  obtain ⟨⟨k, v⟩, found, moved⟩ := at_
  obtain ⟨-, rfl⟩ := Prod.mk.inj moved
  have vid : v.id = k := keyed k v found
  have zero : ((renameState r p c s).busyScopes).count (renameScope r v.id) = 0 := by
    rw [← busy, ← renameScopeOccurrence_id]
    simpa [Laws.State.idle_def] using idle
  have le := renameState_busy_le covers tokens parents v.id
  have sIdle : s.idle v.id = true := by
    simp only [Laws.State.idle_def, beq_iff_eq]; rw [counted v.id]; omega
  have vNotRoot : v.id ≠ State.root := fun h => notRoot (by rw [renameScopeOccurrence_id, h, root, Laws.State.root_eq])
  obtain ⟨unit, reported⟩ := tracked v (mem_scopeList.mpr ⟨k, found⟩) (renameScopeOccurrence_frame r v ▸ framed) vNotRoot sIdle
  obtain rfl := seeded unit v.id reported
  rw [idled, renameScopeOccurrence_id]
  refine ⟨.ofRoot .seed, mem_renameIdled reported ?_⟩
  obtain ⟨⟨T, on, fixes⟩, -⟩ := scopes
  by_cases t : T k
  · left
    rw [TouchedFound.countedEntries_eq, List.map_map]
    exact List.mem_map.mpr ⟨(k, v), (on.mem (k, v)).mpr ⟨t, found⟩, rfl⟩
  · right
    have same := congrArg Prod.fst (fixes k v found t)
    simp only [renameScopeOccurrence_id] at same
    rw [same, vid]

end Kernel.Laws.State
