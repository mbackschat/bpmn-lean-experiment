module

public import Kernel.Laws.State.Owners
public import Kernel.Laws.State.Items
import Kernel.Laws.State.Busy

/-! # Laws of the kernel state: the item indexes' upkeep

The index-level laws of an index of the open items by a key each may name (`ItemIndex`, DC21), below every writer's
laws: putting an item puts it under the key it names in place of the item it replaces (`ItemsIndexedBy.put`), erasing
an item's key drops it (`ItemsIndexedBy.erase`), erasing listed items drops each (`ItemsIndexedBy.cut`), a change that
keeps the key every item names keeps the index (`ItemsIndexedBy.same`), and the index built in one pass indexes its map
(`itemsOf_indexed`). No key keeps an empty set (`ItemsCompact`), so a map has one index (`ItemsIndexedBy.unique`) and a
rebuild restores the index it replaces. The items read off the index under a key (`itemsIn`) are the filter of the
items by that key (`itemsIn_eq`). The laws are stated for any key, as `State.attached` indexes the items by host.
Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

section ItemIndex

variable {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ]

/-- The key the item under `key` in `items` names under `named`, if the item stands and names one. -/
def namedIn (items : OpenItems) (named : OpenItem → Option κ) (key : ItemKey) : Option κ := (items[key]?).bind named

/-- Every key the index keeps holds an item: no key keeps an empty set (`itemsDrop` erases it). -/
def ItemsCompact (index : ItemIndex κ) : Prop := ∀ k, k ∈ index → ∃ key, key ∈ index.getD k ∅

/-- An item index (DC21) holds each open item of `items` that names a key under `named` under that key, and nothing
else, stated over the two fields so a writer of neither keeps it by definition. -/
structure ItemsIndexedBy (index : ItemIndex κ) (items : OpenItems) (named : OpenItem → Option κ) : Prop where
  members : ∀ k key, key ∈ index.getD k ∅ ↔ namedIn items named key = some k
  compact : ItemsCompact index

theorem mem_itemsGetD_insert {index : ItemIndex κ} {k k' : κ} {inner : TreeMap ItemKey Unit compare} {key : ItemKey} :
    key ∈ (index.insert k inner).getD k' ∅ ↔ (k = k' ∧ key ∈ inner) ∨ (k ≠ k' ∧ key ∈ index.getD k' ∅) := by
  rw [Std.ExtTreeMap.getD_insert]
  by_cases same : k = k'
  · subst same; simp
  · have apart : ¬ compare k k' = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h)
    simp [apart, same]

theorem mem_itemsGetD_erase {index : ItemIndex κ} {k k' : κ} {key : ItemKey} :
    key ∈ (index.erase k).getD k' ∅ ↔ k ≠ k' ∧ key ∈ index.getD k' ∅ := by
  rw [Std.ExtTreeMap.getD_erase]
  by_cases same : k = k'
  · subst same; simp
  · have apart : ¬ compare k k' = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h)
    simp [apart, same]

theorem mem_itemsPut {index : ItemIndex κ} {key key' : ItemKey} {k : Option κ} {k' : κ} :
    key' ∈ (itemsPut index key k).getD k' ∅ ↔ (k = some k' ∧ key' = key) ∨ key' ∈ index.getD k' ∅ := by
  cases k with
  | none => simp [Laws.State.itemsPut_some, Laws.State.itemsPut_none]
  | some k =>
    simp only [Laws.State.itemsPut_some, Laws.State.itemsPut_none, Option.some.injEq]
    rw [mem_itemsGetD_insert, Std.ExtTreeMap.mem_insert]
    by_cases same : k = k'
    · subst same
      constructor
      · rintro (⟨-, h | h⟩ | ⟨h, -⟩)
        · exact .inl ⟨rfl, (Std.LawfulEqCmp.eq_of_compare h).symm⟩
        · exact .inr h
        · exact absurd rfl h
      · rintro (⟨-, rfl⟩ | h)
        · exact .inl ⟨rfl, .inl Std.ReflCmp.compare_self⟩
        · exact .inl ⟨rfl, .inr h⟩
    · simp [same]

theorem mem_itemsDrop {index : ItemIndex κ} {key key' : ItemKey} {k : Option κ} {k' : κ} :
    key' ∈ (itemsDrop index key k).getD k' ∅ ↔ ¬ (k = some k' ∧ key' = key) ∧ key' ∈ index.getD k' ∅ := by
  cases k with
  | none => simp [Laws.State.itemsDrop_some, Laws.State.itemsDrop_none]
  | some k =>
    simp only [Laws.State.itemsDrop_some, Laws.State.itemsDrop_none, Option.some.injEq]
    split
    · next empty =>
      rw [mem_itemsGetD_erase]
      by_cases same : k = k'
      · subst same
        simp only [ne_eq, not_true_eq_false, false_and, true_and, false_iff, not_and]
        intro apart inside
        have : key' ∈ (index.getD k ∅).erase key :=
          Std.ExtTreeMap.mem_erase.mpr ⟨fun h => apart (Std.LawfulEqCmp.eq_of_compare h).symm, inside⟩
        rw [Std.ExtTreeMap.isEmpty_iff.mp empty] at this
        simp at this
      · simp [same]
    · rw [mem_itemsGetD_insert]
      by_cases same : k = k'
      · subst same
        simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false, Std.ExtTreeMap.mem_erase]
        constructor
        · rintro ⟨apart, inside⟩; exact ⟨fun eq => apart (eq ▸ Std.ReflCmp.compare_self), inside⟩
        · rintro ⟨apart, inside⟩; exact ⟨fun h => apart (Std.LawfulEqCmp.eq_of_compare h).symm, inside⟩
      · simp [same]

omit [Std.LawfulEqOrd κ] in
theorem ItemsCompact.empty : ItemsCompact (∅ : ItemIndex κ) := fun _ member => absurd member Std.ExtTreeMap.not_mem_empty

theorem ItemsCompact.put {index : ItemIndex κ} (compact : ItemsCompact index) (key : ItemKey) (k : Option κ) :
    ItemsCompact (itemsPut index key k) := by
  cases k with
  | none => rw [Laws.State.itemsPut_none]; exact compact
  | some k =>
    intro k' member
    by_cases same : k = k'
    · subst same; exact ⟨key, mem_itemsPut.mpr (.inl ⟨rfl, rfl⟩)⟩
    · have kept : k' ∈ index := by
        simp only [Laws.State.itemsPut_some, Laws.State.itemsPut_none, Std.ExtTreeMap.mem_insert] at member
        exact member.resolve_left fun h => same (Std.LawfulEqCmp.eq_of_compare h)
      obtain ⟨inside, held⟩ := compact k' kept
      exact ⟨inside, mem_itemsPut.mpr (.inr held)⟩

theorem ItemsCompact.drop {index : ItemIndex κ} (compact : ItemsCompact index) (key : ItemKey) (k : Option κ) :
    ItemsCompact (itemsDrop index key k) := by
  cases k with
  | none => rw [Laws.State.itemsDrop_none]; exact compact
  | some k =>
    intro k' member
    simp only [Laws.State.itemsDrop_some, Laws.State.itemsDrop_none] at member ⊢
    split at member
    · next empty =>
      simp only [empty, ↓reduceIte]
      obtain ⟨apart, kept⟩ := Std.ExtTreeMap.mem_erase.mp member
      obtain ⟨inside, held⟩ := compact k' kept
      exact ⟨inside, mem_itemsGetD_erase.mpr ⟨fun h => apart (h ▸ Std.ReflCmp.compare_self), held⟩⟩
    · next full =>
      simp only [full]
      by_cases same : k = k'
      · subst same
        have : ¬ (index.getD k ∅).erase key = ∅ := fun h => full (Std.ExtTreeMap.isEmpty_iff.mpr h)
        obtain ⟨inside, held⟩ :=
          Classical.not_forall_not.mp (fun none => this (Std.ExtTreeMap.eq_empty_iff_forall_not_mem.mpr none))
        exact ⟨inside, mem_itemsGetD_insert.mpr (.inl ⟨rfl, held⟩)⟩
      · have kept : k' ∈ index :=
          (Std.ExtTreeMap.mem_insert.mp member).resolve_left fun h => same (Std.LawfulEqCmp.eq_of_compare h)
        obtain ⟨inside, held⟩ := compact k' kept
        exact ⟨inside, mem_itemsGetD_insert.mpr (.inr ⟨same, held⟩)⟩

omit [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] in
theorem namedIn_insert {items : OpenItems} {named : OpenItem → Option κ} {id key : ItemKey} {item : OpenItem} :
    namedIn (items.insert id item) named key = if id = key then named item else namedIn items named key := by
  unfold namedIn
  rw [Std.ExtTreeMap.getElem?_insert]
  by_cases same : id = key
  · subst same; simp [Std.ReflCmp.compare_self]
  · have apart : ¬ compare id key = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h)
    simp [apart, same]

omit [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] in
theorem namedIn_erase {items : OpenItems} {named : OpenItem → Option κ} {id key : ItemKey} :
    namedIn (items.erase id) named key = if id = key then none else namedIn items named key := by
  unfold namedIn
  rw [Std.ExtTreeMap.getElem?_erase]
  by_cases same : id = key
  · subst same; simp [Std.ReflCmp.compare_self]
  · have apart : ¬ compare id key = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h)
    simp [apart, same]

omit [Std.LawfulEqOrd κ] in
/-- The empty index indexes the empty map (`State.initial`). -/
theorem ItemsIndexedBy.empty (named : OpenItem → Option κ) : ItemsIndexedBy (∅ : ItemIndex κ) ∅ named :=
  ⟨fun _ _ => by simp [namedIn], .empty⟩

/-- Putting `item` under its key puts it under the key it names, in place of the item it replaces, if any
(`State.putItem`). -/
theorem ItemsIndexedBy.put {index : ItemIndex κ} {items : OpenItems} {named : OpenItem → Option κ}
    (indexed : ItemsIndexedBy index items named) (item : OpenItem) :
    ItemsIndexedBy (itemsPut (itemsDrop index item.id (namedIn items named item.id)) item.id (named item))
      (items.insert item.id item) named := by
  refine ⟨fun k key => ?_, (indexed.compact.drop _ _).put _ _⟩
  rw [mem_itemsPut, mem_itemsDrop, indexed.members k key, namedIn_insert]
  by_cases same : item.id = key
  · subst same
    simp only [ite_true, and_true]
    constructor
    · rintro (h | ⟨apart, h⟩)
      · exact h
      · exact absurd h apart
    · intro h; exact .inl h
  · have apart : key ≠ item.id := fun h => same h.symm
    simp [same, apart]

/-- Erasing the item under `key` drops it from under the key `k` names, given that `k` is the key the erased item named,
if it named one (`State.closeItem`, and each step of `ItemsIndexedBy.cut`). -/
theorem ItemsIndexedBy.erase {index : ItemIndex κ} {items : OpenItems} {named : OpenItem → Option κ}
    (indexed : ItemsIndexedBy index items named) (key : ItemKey) {k : Option κ}
    (was : ∀ k', namedIn items named key = some k' → k = some k') :
    ItemsIndexedBy (itemsDrop index key k) (items.erase key) named := by
  refine ⟨fun k' key' => ?_, indexed.compact.drop _ _⟩
  rw [mem_itemsDrop, indexed.members k' key', namedIn_erase]
  by_cases same : key = key'
  · subst same
    simp only [ite_true, and_true, reduceCtorEq, iff_false, not_and]
    exact fun apart found => apart (was k' found)
  · have apart : key' ≠ key := fun h => same h.symm
    simp [same, apart]

/-- Erasing the items `gone` by their keys drops each from under the key it names: every item listed stands under its
own key, or has gone already (`State.closeOwnItems`, `State.disarm`, `State.clearInside`, `State.withdrawInside`). -/
theorem ItemsIndexedBy.cut {named : OpenItem → Option κ} :
    ∀ (gone : List OpenItem) {index : ItemIndex κ} {items : OpenItems}, ItemsIndexedBy index items named →
      (∀ item ∈ gone, items[item.id]? = some item ∨ items[item.id]? = none) →
      ItemsIndexedBy (gone.foldl (fun index item => itemsDrop index item.id (named item)) index)
        (gone.foldl (fun cut item => cut.erase item.id) items) named
  | [], _, _, indexed, _ => indexed
  | item :: rest, _, items, indexed, present => by
    refine ItemsIndexedBy.cut rest (indexed.erase item.id fun k' found => ?_) fun other member => ?_
    · rcases present item (List.mem_cons_self ..) with here | gone
      · simp only [namedIn, here, Option.bind_some] at found; exact found
      · simp [namedIn, gone] at found
    · rw [Std.ExtTreeMap.getElem?_erase]
      split
      · exact .inr rfl
      · exact present other (List.mem_cons_of_mem _ member)

omit [Std.LawfulEqOrd κ] in
/-- A change of the items that keeps the key every one names keeps the index (`State.rekindItem`). -/
theorem ItemsIndexedBy.same {index : ItemIndex κ} {items items' : OpenItems} {named : OpenItem → Option κ}
    (indexed : ItemsIndexedBy index items named) (same : ∀ key, namedIn items' named key = namedIn items named key) :
    ItemsIndexedBy index items' named :=
  ⟨fun k key => by rw [indexed.members k key, same], indexed.compact⟩

/-- A map has one index: two indexes of `items` hold the same item keys under each key, and neither keeps a key with
none. -/
theorem ItemsIndexedBy.unique {first second : ItemIndex κ} {items : OpenItems} {named : OpenItem → Option κ}
    (left : ItemsIndexedBy first items named) (right : ItemsIndexedBy second items named) : first = second := by
  have same : ∀ k key, key ∈ first.getD k ∅ ↔ key ∈ second.getD k ∅ := fun k key =>
    (left.members k key).trans (right.members k key).symm
  have absent : ∀ {one other : ItemIndex κ} (k : κ), ItemsCompact other →
      (∀ key, key ∈ one.getD k ∅ ↔ key ∈ other.getD k ∅) → one[k]? = none → other[k]? = none :=
    fun {one other} k compact both missing => by
      cases held : other[k]? with
      | none => rfl
      | some inner =>
        obtain ⟨key, inside⟩ := compact k (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp [held]))
        have := (both key).mpr inside
        rw [Std.ExtTreeMap.getD_eq_getD_getElem?, missing] at this
        simp at this
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  cases found : first[k]? with
  | none => exact (absent k right.compact (same k) found).symm
  | some inner =>
    cases found' : second[k]? with
    | none => rw [absent k left.compact (fun key => (same k key).symm) found'] at found; cases found
    | some inner' =>
      congr 1
      apply Std.ExtTreeMap.ext_mem_unit
      intro key
      have := same k key
      rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, found, found'] at this
      exact this

/-- The index built in one pass from `items` indexes it. -/
theorem itemsOf_indexed (named : OpenItem → Option κ) (items : OpenItems) :
    ItemsIndexedBy (itemsOf named items) items named := by
  suffices built : ∀ (entries : List (ItemKey × OpenItem)) (index : ItemIndex κ) (k : κ) (key : ItemKey),
      key ∈ (entries.foldl (fun index entry => itemsPut index entry.1 (named entry.2)) index).getD k ∅ ↔
        key ∈ index.getD k ∅ ∨ ∃ entry ∈ entries, named entry.2 = some k ∧ key = entry.1 by
    have compact : ∀ (entries : List (ItemKey × OpenItem)) (index : ItemIndex κ), ItemsCompact index →
        ItemsCompact (entries.foldl (fun index entry => itemsPut index entry.1 (named entry.2)) index) := by
      intro entries
      induction entries with
      | nil => exact fun _ compact => compact
      | cons entry rest ih => exact fun _ compact => ih _ (compact.put _ _)
    refine ⟨fun k key => ?_, by rw [Laws.State.itemsOf_def, Std.ExtTreeMap.foldl_eq_foldl_toList]; exact compact _ _ .empty⟩
    rw [Laws.State.itemsOf_def, Std.ExtTreeMap.foldl_eq_foldl_toList, built, namedIn]
    simp only [Std.ExtTreeMap.getD_empty, Std.ExtTreeMap.not_mem_empty, false_or]
    constructor
    · rintro ⟨⟨id, item⟩, member, names, rfl⟩
      simp only at names
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member]
      exact names
    · intro names
      cases found : items[key]? with
      | none => simp [found] at names
      | some item =>
        rw [found] at names
        exact ⟨(key, item), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, names, rfl⟩
  intro entries
  induction entries with
  | nil => intro index k key; simp
  | cons entry rest ih =>
    intro index k key
    rw [List.foldl_cons, ih, mem_itemsPut]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h

/-- **The rebuild restores the index**: an index rebuilt from the items it indexed, as the commit's renaming and the
host's decode rebuild it, is that index. -/
theorem itemsOf_restores {index : ItemIndex κ} {items : OpenItems} {named : OpenItem → Option κ}
    (indexed : ItemsIndexedBy index items named) : itemsOf named items = index :=
  (itemsOf_indexed named items).unique indexed

omit [Std.LawfulEqOrd κ] in
/-- **The items read off the index under a key** (`itemsIn`) are the filter of the items by that key, in the same
order, in every state the index indexes: both are the items naming the key in key order. -/
theorem itemsIn_eq [DecidableEq κ] {index : ItemIndex κ} {items : OpenItems} {named : OpenItem → Option κ}
    (indexed : ItemsIndexedBy index items named) (k : κ) :
    itemsIn index items named k = (itemList items).filter (named · == some k) := by
  have rewrite : (itemList items).filter (named · == some k) =
      ((items.toList.map (·.1)).filter fun key => (items[key]?).any (named · == some k)).filterMap
        (fun key => (items[key]?).filter (named · == some k)) := by
    rw [keys_filterMap, itemList_toList, List.filter_map]
    rfl
  rw [rewrite, Laws.State.itemsIn_def]
  congr 1
  apply eq_of_sorted_mem
  · exact Std.ExtTreeMap.ordered_keys
  · exact (Range.keys_sorted items).filter _
  · intro key
    rw [Std.ExtTreeMap.mem_keys, indexed.members, List.mem_filter, Range.mem_keys]
    unfold namedIn
    cases found : items[key]? with
    | none => simp
    | some item => simp

end ItemIndex

/-- `State.attached` indexes the open items by the occurrence each is attached to (`ItemsIndexedBy`): the `WellFormed`
clause of the attachment index. -/
abbrev AttachedIndexed (s : State) : Prop := ItemsIndexedBy s.attached s.openItems (·.attachedTo)

/-- `State.elements` indexes the open items by their element (`ItemsIndexedBy`): the `WellFormed` clause of the element
index. -/
abbrev ElementsIndexed (s : State) : Prop := ItemsIndexedBy s.elements s.openItems (·.byElement)

/-! ## Key sets read by lookup -/

/-- A read, by lookup, of the keys of a set that holds every key whose item `f` selects is `f`'s filter of the open
items, in key order. -/
theorem keys_filterMap_complete {α : Type} {items : OpenItems} {keys : TreeMap ItemKey Unit compare}
    (f : OpenItem → Option α) (complete : ∀ k item, items[k]? = some item → (f item).isSome → k ∈ keys) :
    keys.keys.filterMap (fun k => (items[k]?).bind f) = (itemList items).filterMap f := by
  have drop : ∀ l : List ItemKey, l.filterMap (fun k => (items[k]?).bind f) =
      (l.filter fun k => ((items[k]?).bind f).isSome).filterMap (fun k => (items[k]?).bind f) := by
    intro l
    induction l with
    | nil => rfl
    | cons k rest ih =>
      cases h : (items[k]?).bind f with
      | none => simp [h, ih]
      | some v => simp [h, ih]
  have whole : (itemList items).filterMap f = (items.toList.map (·.1)).filterMap (fun k => (items[k]?).bind f) := by
    rw [itemList_toList]
    suffices read : ∀ l : List (ItemKey × OpenItem), (∀ e ∈ l, e ∈ items.toList) →
        (l.map (·.2)).filterMap f = (l.map (·.1)).filterMap (fun k => (items[k]?).bind f) from read _ fun _ h => h
    intro l
    induction l with
    | nil => intro _; rfl
    | cons e rest ih =>
      intro listed
      have here : items[e.1]? = some e.2 :=
        Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (listed e (List.mem_cons_self ..))
      simp only [List.map_cons, List.filterMap_cons, here, Option.bind_some,
        ih fun x h => listed x (List.mem_cons_of_mem _ h)]
  rw [whole, drop keys.keys, drop (items.toList.map (·.1))]
  congr 1
  apply eq_of_sorted_mem (Std.ExtTreeMap.ordered_keys.filter _) ((Range.keys_sorted items).filter _)
  intro k
  rw [List.mem_filter, List.mem_filter, Std.ExtTreeMap.mem_keys, Range.mem_keys]
  constructor
  · rintro ⟨_, selected⟩
    refine ⟨?_, selected⟩
    cases found : items[k]? with
    | none => simp [found] at selected
    | some item => rfl
  · rintro ⟨_, selected⟩
    refine ⟨?_, selected⟩
    cases found : items[k]? with
    | none => simp [found] at selected
    | some item => exact complete k item found (by simpa [found] using selected)

/-- Inserting keys into a key set holds what it held and the keys inserted. -/
theorem mem_foldl_insert {keys : TreeMap ItemKey Unit compare} {k : ItemKey} :
    ∀ l : List ItemKey, k ∈ l.foldl (fun (t : TreeMap ItemKey Unit compare) key => t.insert key ()) keys ↔ k ∈ l ∨ k ∈ keys
  | [] => by simp
  | key :: rest => by
    rw [List.foldl_cons, mem_foldl_insert (keys := keys.insert key ()) rest, Std.ExtTreeMap.mem_insert,
      Std.LawfulEqCmp.compare_eq_iff_eq, List.mem_cons]
    constructor
    · rintro (inside | rfl | held)
      · exact .inl (.inr inside)
      · exact .inl (.inl rfl)
      · exact .inr held
    · rintro ((rfl | inside) | held)
      · exact .inr (.inl rfl)
      · exact .inl inside
      · exact .inr (.inr held)

/-- Inserting the open items' keys into a key set holds what it held and the keys inserted. -/
theorem mem_foldl_insert_id {keys : TreeMap ItemKey Unit compare} {k : ItemKey} (l : List OpenItem) :
    k ∈ l.foldl (fun (t : TreeMap ItemKey Unit compare) (item : OpenItem) => t.insert item.id ()) keys ↔
      k ∈ l.map (·.id) ∨ k ∈ keys := by
  rw [← mem_foldl_insert (keys := keys) (l.map (·.id)), List.foldl_map]

/-- A fold whose every step keeps a key holds it once one step of it does, whatever that step started from. -/
theorem mem_foldl_grows {β : Type} (g : TreeMap ItemKey Unit compare → β → TreeMap ItemKey Unit compare) {k : ItemKey}
    (grows : ∀ acc b, k ∈ acc → k ∈ g acc b) :
    ∀ (l : List β) (acc : TreeMap ItemKey Unit compare), (k ∈ acc ∨ ∃ b ∈ l, ∀ acc, k ∈ g acc b) → k ∈ l.foldl g acc
  | [], _, .inl held => held
  | [], _, .inr ⟨_, member, _⟩ => absurd member List.not_mem_nil
  | b :: rest, acc, held => by
    rw [List.foldl_cons]
    refine mem_foldl_grows g grows rest _ ?_
    rcases held with held | ⟨b', member, adds⟩
    · exact .inl (grows acc b held)
    · rcases List.mem_cons.mp member with rfl | later
      · exact .inl (adds acc)
      · exact .inr ⟨b', later, adds⟩

end Kernel.Laws.State
