module

public import Kernel.State
public import Kernel.Laws.State.History
import all Kernel.State.Items

/-! # Laws of the open-item map

The open items are a `Std.ExtTreeMap` keyed by `ItemKey` (KD1), from `Kernel.State.Items`, whose bodies only this
module sees. The laws read them as the list `itemList s.openItems`; this module turns the map's point lemmas into
membership in that list, once, so every other law reasons about membership. `KeyedBy` states that each value carries its own key, which every writer keeps (`State.putItem` inserts an item under
its `id`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- Every open item sits under its own key. -/
def KeyedBy (m : OpenItems) : Prop := ∀ (k : ItemKey) (item : OpenItem), m[k]? = some item → item.id = k

theorem mem_itemList {m : OpenItems} {item : OpenItem} : item ∈ itemList m ↔ ∃ k : ItemKey, m[k]? = some item := by
  simp [itemList, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]

theorem mem_itemList_keyed {m : OpenItems} (keyed : KeyedBy m) {item : OpenItem} :
    item ∈ itemList m ↔ m[item.id]? = some item := by
  rw [mem_itemList]
  constructor
  · rintro ⟨k, h⟩; rwa [keyed k item h]
  · exact fun h => ⟨_, h⟩

/-- A key no open item carries keys no entry. -/
theorem KeyedBy.absent {m : OpenItems} (keyed : KeyedBy m) {k : ItemKey} (unkeyed : ∀ item ∈ itemList m, item.id ≠ k) :
    m[k]? = none := by
  cases found : m[k]? with
  | none => rfl
  | some item => exact absurd (keyed k item found) (unkeyed item (mem_itemList.mpr ⟨k, found⟩))

/-- Two items of the map with one key are one item. -/
theorem KeyedBy.eq_of_id {m : OpenItems} (keyed : KeyedBy m) {a b : OpenItem} (first : a ∈ itemList m)
    (second : b ∈ itemList m) (same : a.id = b.id) : a = b := by
  rw [mem_itemList_keyed keyed] at first second
  rw [same] at first
  exact Option.some.inj (first.symm.trans second)

theorem itemList_empty : itemList (∅ : OpenItems) = [] := by simp [itemList]

theorem keyedBy_empty : KeyedBy (∅ : OpenItems) := by intro k item h; simp at h

theorem keyedBy_insert {m : OpenItems} (keyed : KeyedBy m) (item : OpenItem) : KeyedBy (m.insert item.id item) := by
  intro k v h
  rw [Std.ExtTreeMap.getElem?_insert] at h
  split at h
  · rename_i e; cases h; exact (Std.LawfulEqCmp.eq_of_compare e)
  · exact keyed k v h

theorem keyedBy_filter {m : OpenItems} (keyed : KeyedBy m) (f : ItemKey → OpenItem → Bool) : KeyedBy (m.filter f) := by
  intro k v h
  rw [Std.ExtTreeMap.getElem?_filter'] at h
  exact keyed k v (Option.eq_some_of_filter_eq_some h)

theorem keyedBy_erase {m : OpenItems} (keyed : KeyedBy m) (key : ItemKey) : KeyedBy (m.erase key) := by
  intro k v h
  rw [Std.ExtTreeMap.getElem?_erase] at h
  split at h
  · cases h
  · exact keyed k v h

theorem mem_itemList_filter {m : OpenItems} (keyed : KeyedBy m) {f : ItemKey → OpenItem → Bool} {item : OpenItem} :
    item ∈ itemList (m.filter f) ↔ item ∈ itemList m ∧ f item.id item = true := by
  rw [mem_itemList_keyed (keyedBy_filter keyed f), mem_itemList_keyed keyed, Std.ExtTreeMap.getElem?_filter']
  simp only [Option.filter_eq_some_iff]

theorem mem_itemList_insert {m : OpenItems} (keyed : KeyedBy m) {new item : OpenItem} :
    item ∈ itemList (m.insert new.id new) ↔ item = new ∨ (item ∈ itemList m ∧ item.id ≠ new.id) := by
  rw [mem_itemList_keyed (keyedBy_insert keyed new), mem_itemList_keyed keyed, Std.ExtTreeMap.getElem?_insert]
  constructor
  · intro h
    split at h
    · rename_i e; cases h; exact .inl rfl
    · rename_i e
      exact .inr ⟨h, fun eq => e (by rw [eq]; exact Std.ReflCmp.compare_self)⟩
  · rintro (rfl | ⟨h, ne⟩)
    · simp
    · have hc : ¬ compare new.id item.id = .eq := fun e => ne (Std.LawfulEqCmp.eq_of_compare e).symm
      simp [hc, h]

theorem mem_itemList_erase {m : OpenItems} (keyed : KeyedBy m) {key : ItemKey} {item : OpenItem} :
    item ∈ itemList (m.erase key) ↔ item ∈ itemList m ∧ item.id ≠ key := by
  rw [mem_itemList_keyed (keyedBy_erase keyed key), mem_itemList_keyed keyed, Std.ExtTreeMap.getElem?_erase]
  constructor
  · intro h
    split at h
    · cases h
    · rename_i e
      exact ⟨h, fun eq => e (by rw [eq]; exact Std.ReflCmp.compare_self)⟩
  · rintro ⟨h, ne⟩
    have hc : ¬ compare key item.id = .eq := fun e => ne (Std.LawfulEqCmp.eq_of_compare e).symm
    simp [hc, h]

/-- A key the map does not hold leaves every item in place when inserted. -/
theorem mem_itemList_insert_fresh {m : OpenItems} (keyed : KeyedBy m) {new item : OpenItem}
    (fresh : ∀ old ∈ itemList m, old.id ≠ new.id) :
    item ∈ itemList (m.insert new.id new) ↔ item ∈ itemList m ∨ item = new := by
  rw [mem_itemList_insert keyed]
  constructor
  · rintro (h | ⟨h, _⟩); exact .inr h; exact .inl h
  · rintro (h | h); exact .inr ⟨h, fresh item h⟩; exact .inl h

/-- The map of the items `items`, each under its own key: how a witness writes a state's open items. -/
def ofItems (items : List OpenItem) : OpenItems := items.foldl (fun m item => m.insert item.id item) ∅

theorem keyedBy_foldl (items : List OpenItem) {m : OpenItems} (keyed : KeyedBy m) :
    KeyedBy (items.foldl (fun m item => m.insert item.id item) m) := by
  induction items generalizing m with
  | nil => exact keyed
  | cons item rest ih => exact ih (keyedBy_insert keyed item)

theorem keyedBy_ofItems (items : List OpenItem) : KeyedBy (ofItems items) := keyedBy_foldl items keyedBy_empty

theorem mem_foldl {items : List OpenItem} {m : OpenItems} (keyed : KeyedBy m) (nodup : (items.map (·.id)).Nodup)
    (fresh : ∀ old ∈ itemList m, ∀ new ∈ items, old.id ≠ new.id) {item : OpenItem} :
    item ∈ itemList (items.foldl (fun m item => m.insert item.id item) m) ↔ item ∈ itemList m ∨ item ∈ items := by
  induction items generalizing m with
  | nil => simp
  | cons new rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at nodup
    simp only [List.foldl_cons]
    have fresh' : ∀ old ∈ itemList (m.insert new.id new), ∀ next ∈ rest, old.id ≠ next.id := by
      intro old member next inRest
      rcases (mem_itemList_insert keyed).mp member with rfl | ⟨member, _⟩
      · exact fun eq => nodup.1 ⟨next, inRest, eq.symm⟩
      · exact fresh old member next (List.mem_cons_of_mem _ inRest)
    rw [ih (keyedBy_insert keyed new) nodup.2 fresh', mem_itemList_insert_fresh keyed
      (fun old member => fresh old member new (List.mem_cons_self ..))]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | h) | h) <;> first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr h)
    · rintro (h | h | h) <;> first | exact .inl (.inl h) | exact .inl (.inr h) | exact .inr h

@[simp] theorem mem_ofItems_singleton {new item : OpenItem} : item ∈ itemList (ofItems [new]) ↔ item = new := by
  simp [ofItems, mem_itemList_insert keyedBy_empty, itemList_empty]

/-- Two states with one item map have one item list. -/
theorem items_congr {s t : State} (same : t.openItems = s.openItems) : itemList t.openItems = itemList s.openItems := by
  rw [same]

theorem items_same {s t : State} {item : OpenItem} (member : item ∈ itemList t.openItems)
    (same : t.openItems = s.openItems) : item ∈ itemList s.openItems := items_congr same ▸ member

/-- The open items in key order are the map's values. -/
theorem itemList_def (m : OpenItems) : itemList m = m.toList.map (·.2) := by
  unfold itemList; rfl

theorem openItem_committedFlow_def (item : OpenItem) : item.committedFlow = item.kind.view.job.bind (·.phase.view.flow) := by
  unfold OpenItem.committedFlow; rfl

/-- `inOpenOrder` is the stable sort by order position. -/
theorem inOpenOrder_def (le : Issue → Issue → Bool) (items : List OpenItem) :
    inOpenOrder le items = items.mergeSort fun a b => le a.position b.position := by
  unfold inOpenOrder; rfl

/-- `itemsInOrder` orders every open item (`inOpenOrder`). -/
theorem itemsInOrder_def (le : Issue → Issue → Bool) (m : OpenItems) : itemsInOrder le m = inOpenOrder le (itemList m) := by
  unfold itemsInOrder; rfl

/-- `inOpenOrder` only orders its items. -/
@[simp] theorem mem_inOpenOrder {le : Issue → Issue → Bool} {items : List OpenItem} {item : OpenItem} :
    item ∈ inOpenOrder le items ↔ item ∈ items := by
  unfold inOpenOrder; exact List.mem_mergeSort

/-- The items in opening order are the items: `itemsInOrder` only orders them. -/
@[simp] theorem mem_itemsInOrder {le : Issue → Issue → Bool} {m : OpenItems} {item : OpenItem} :
    item ∈ itemsInOrder le m ↔ item ∈ itemList m := by
  unfold itemsInOrder inOpenOrder; exact List.mem_mergeSort

@[simp] theorem mem_ofItems {items : List OpenItem} (nodup : (items.map (·.id)).Nodup) {item : OpenItem} :
    item ∈ itemList (ofItems items) ↔ item ∈ items := by
  rw [ofItems, mem_foldl keyedBy_empty nodup (by simp [itemList_empty])]
  simp [itemList_empty]

/-- `after`'s items are some of `before`'s, each under the same key, and the item counters are unchanged: what an
operation that only closes items does to the open-item map. -/
structure ItemsNarrow (after before : OpenItems) (afterOrdinals beforeOrdinals : Std.ExtTreeMap OccurrenceId Nat compare) :
    Prop where
  sub : ∀ (k : ItemKey) (item : OpenItem), after[k]? = some item → before[k]? = some item
  ordinals : ∀ o, beforeOrdinals.getD o 0 ≤ afterOrdinals.getD o 0

theorem ItemsNarrow.refl (m : OpenItems) {o : Std.ExtTreeMap OccurrenceId Nat compare} : ItemsNarrow m m o o :=
  ⟨fun _ _ h => h, fun _ => Nat.le_refl _⟩

theorem ItemsNarrow.filter (f : ItemKey → OpenItem → Bool) {m : OpenItems} {o : Std.ExtTreeMap OccurrenceId Nat compare} :
    ItemsNarrow (m.filter f) m o o :=
  ⟨fun k item h => by rw [Std.ExtTreeMap.getElem?_filter'] at h; exact Option.eq_some_of_filter_eq_some h,
    fun _ => Nat.le_refl _⟩

theorem ItemsNarrow.erase (key : ItemKey) {m : OpenItems} {o : Std.ExtTreeMap OccurrenceId Nat compare} :
    ItemsNarrow (m.erase key) m o o :=
  ⟨fun k item h => by
    rw [Std.ExtTreeMap.getElem?_erase] at h
    split at h
    · cases h
    · exact h, fun _ => Nat.le_refl _⟩

theorem ItemsNarrow.keyed {after before : OpenItems} {o o' : Std.ExtTreeMap OccurrenceId Nat compare}
    (narrow : ItemsNarrow after before o o') (keyed : KeyedBy before) : KeyedBy after :=
  fun k item h => keyed k item (narrow.sub k item h)

theorem ItemsNarrow.subset {after before : OpenItems} {o o' : Std.ExtTreeMap OccurrenceId Nat compare}
    (narrow : ItemsNarrow after before o o') : itemList after ⊆ itemList before := by
  intro item member
  obtain ⟨k, h⟩ := mem_itemList.mp member
  exact mem_itemList.mpr ⟨k, narrow.sub k item h⟩

theorem ItemsNarrow.trans {a b c : OpenItems} {oa ob oc : Std.ExtTreeMap OccurrenceId Nat compare}
    (one : ItemsNarrow b a ob oa) (two : ItemsNarrow c b oc ob) : ItemsNarrow c a oc oa :=
  ⟨fun k item h => one.sub k item (two.sub k item h), fun o => Nat.le_trans (one.ordinals o) (two.ordinals o)⟩

/-- `after` holds some of `before`'s items, each under the same key. -/
def ItemsSub (after before : OpenItems) : Prop := ∀ (k : ItemKey) (item : OpenItem), after[k]? = some item → before[k]? = some item

theorem ItemsSub.refl (m : OpenItems) : ItemsSub m m := fun _ _ h => h

theorem ItemsSub.trans {a b c : OpenItems} (one : ItemsSub b a) (two : ItemsSub c b) : ItemsSub c a :=
  fun k item h => one k item (two k item h)

theorem ItemsSub.filter (f : ItemKey → OpenItem → Bool) (m : OpenItems) : ItemsSub (m.filter f) m :=
  (ItemsNarrow.filter f (o := ∅)).sub

theorem ItemsSub.keyed {after before : OpenItems} (sub : ItemsSub after before) (keyed : KeyedBy before) :
    KeyedBy after :=
  fun k item h => keyed k item (sub k item h)

theorem ItemsSub.subset {after before : OpenItems} (sub : ItemsSub after before) : itemList after ⊆ itemList before :=
  (show ItemsNarrow after before ∅ ∅ from ⟨sub, fun _ => Nat.le_refl _⟩).subset

/-- What `ItemsSub` keeps, read over the states' item lists. -/
theorem ItemsSub.items {before after : State} (sub : ItemsSub after.openItems before.openItems) :
    itemList after.openItems ⊆ itemList before.openItems := sub.subset

/-- The item clause of `IssuedBelow` carries to a state whose items are some of `before`'s, whose occurrences are
some of `before`'s, whose counters agree with `before`'s on every occurrence that stays, and whose issue table grows. -/
theorem issuedItems_transport {before after : State} (sub : ItemsSub after.openItems before.openItems)
    (occurrences : ∀ occurrence ∈ after.occurrences, occurrence ∈ before.occurrences)
    (ordinals : ∀ occurrence ∈ after.occurrences,
      after.itemOrdinals.getD occurrence.id 0 = before.itemOrdinals.getD occurrence.id 0)
    (table : TableGrows before after)
    (issued : ∀ item ∈ itemList before.openItems, ItemIssued before item.id) :
    ∀ item ∈ itemList after.openItems, ItemIssued after item.id := by
  intro item member
  obtain ⟨owner, below, tabled⟩ := issued item (sub.subset member)
  refine ⟨owner, fun ⟨occurrence, present, same⟩ n committed => ?_, fun unit index fresh => table _ _ (tabled unit index fresh)⟩
  rw [← same, ordinals occurrence present, same]
  exact below ⟨occurrence, occurrences occurrence present, same⟩ n committed

theorem getD_filter_keep {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] {m : Std.ExtTreeMap α Nat compare}
    {f : α → Nat → Bool} {k : α} {d : Nat}
    (keepK : ∀ v, f k v = true) : (m.filter f).getD k d = m.getD k d := by
  rw [Std.ExtTreeMap.getD_filter', Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases m[k]? <;> simp [Option.filter, keepK]

theorem filter_erase_comm {ν : Type} (m : Std.ExtTreeMap OccurrenceId ν compare) (f : OccurrenceId → ν → Bool) (id : OccurrenceId) :
    (m.erase id).filter f = (m.filter f).erase id := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  simp only [Std.ExtTreeMap.getElem?_filter', Std.ExtTreeMap.getElem?_erase]
  split <;> rfl

/-- A filter that reads only the value needs no `KeyedBy`. -/
theorem mem_itemList_filter_val {m : OpenItems} {p : OpenItem → Bool} {item : OpenItem} :
    item ∈ itemList (m.filter fun _ v => p v) ↔ item ∈ itemList m ∧ p item = true := by
  simp only [mem_itemList, Std.ExtTreeMap.getElem?_filter', Option.filter_eq_some_iff]
  constructor
  · rintro ⟨k, h, hp⟩; exact ⟨⟨k, h⟩, hp⟩
  · rintro ⟨⟨k, h⟩, hp⟩; exact ⟨k, h, hp⟩

theorem mem_itemList_map {m : OpenItems} {g : OpenItem → OpenItem} {item : OpenItem} :
    item ∈ itemList (m.map fun _ v => g v) ↔ ∃ old ∈ itemList m, g old = item := by
  simp only [mem_itemList, Std.ExtTreeMap.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨k, old, h, rfl⟩; exact ⟨old, ⟨k, h⟩, rfl⟩
  · rintro ⟨old, ⟨k, h⟩, rfl⟩; exact ⟨k, old, h, rfl⟩

theorem keyedBy_map {m : OpenItems} (keyed : KeyedBy m) {g : OpenItem → OpenItem} (ids : ∀ v, (g v).id = v.id) :
    KeyedBy (m.map fun _ v => g v) := by
  intro k item h
  rw [Std.ExtTreeMap.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨old, h, rfl⟩ := h
  rw [ids]; exact keyed k old h

theorem getD_bump (m : Std.ExtTreeMap OccurrenceId Nat compare) (o k : OccurrenceId) :
    m.getD k 0 ≤ (m.insert o (m.getD o 0 + 1)).getD k 0 := by
  rw [Std.ExtTreeMap.getD_insert]
  split
  · rename_i e; have := Std.LawfulEqCmp.eq_of_compare e; subst this; omega
  · exact Nat.le_refl _

theorem getD_bump_self (m : Std.ExtTreeMap OccurrenceId Nat compare) (o : OccurrenceId) :
    (m.insert o (m.getD o 0 + 1)).getD o 0 = m.getD o 0 + 1 := by
  simp

theorem getD_erase_ne {m : Std.ExtTreeMap OccurrenceId Nat compare} {id k : OccurrenceId} {d : Nat} (other : k ≠ id) :
    (m.erase id).getD k d = m.getD k d := by
  rw [Std.ExtTreeMap.getD_erase]
  split
  · rename_i e; exact absurd (Std.LawfulEqCmp.eq_of_compare e).symm other
  · rfl

/-- What a fold of inserts holds came from its start or from one of its entries. -/
theorem foldl_from {β : Type} {f : OpenItems → β → OpenItems} {g : β → OpenItem}
    (step : ∀ (m : OpenItems) (x : β) (k : ItemKey) (v : OpenItem), (f m x)[k]? = some v → m[k]? = some v ∨ v = g x) :
    ∀ (entries : List β) (acc : OpenItems) (k : ItemKey) (v : OpenItem), (entries.foldl f acc)[k]? = some v →
      acc[k]? = some v ∨ ∃ x ∈ entries, v = g x
  | [], _, _, _, held => .inl held
  | x :: rest, acc, k, v, held => by
    rcases foldl_from step rest (f acc x) k v held with first | later
    · rcases step acc x k v first with old | new
      · exact .inl old
      · exact .inr ⟨x, List.mem_cons_self, new⟩
    · obtain ⟨y, member, same⟩ := later
      exact .inr ⟨y, List.mem_cons_of_mem _ member, same⟩

/-- The item list is the map's values in key order (`Laws.State.Keyed.values`). -/
theorem itemList_toList (m : OpenItems) : itemList m = m.toList.map (·.2) := by
  unfold itemList; rfl

/-- The open items in key order are the map's values. -/
theorem itemList_values (m : OpenItems) : itemList m = m.toList.map (·.2) := by
  simp [itemList]

/-! ## An item's site

`Kernel.State.Items` hides the bodies of `ItemSite`'s projections and of `OpenItem.attachedTo` and `OpenItem.passive`; these
are their equations, by constructor, so a law reads a literal item's attachment as it read the former fields. -/

theorem openItem_attachedTo_def (item : OpenItem) : item.attachedTo = item.site.host? := by
  unfold OpenItem.attachedTo; rfl

theorem openItem_passive_def (item : OpenItem) : item.passive = item.site.passive := by
  unfold OpenItem.passive; rfl

@[simp] theorem attachedTo_mk (id : ItemKey) (position : Issue) (kind : OpenKind) (element : ElementId)
    (scope : ScopeOccurrenceId) (site : ItemSite) :
    (OpenItem.mk id position kind element scope site).attachedTo = site.host? := by
  unfold OpenItem.attachedTo; rfl

@[simp] theorem passive_mk (id : ItemKey) (position : Issue) (kind : OpenKind) (element : ElementId)
    (scope : ScopeOccurrenceId) (site : ItemSite) :
    (OpenItem.mk id position kind element scope site).passive = site.passive := by
  unfold OpenItem.passive; rfl

theorem retryCycle_timeout (task : OccurrenceId) (listener : String) :
    (ItemSite.timeout task listener).siteView.retryCycle = false := by unfold ItemSite.siteView; rfl
theorem retryCycle_delivery (host : OccurrenceId) : (ItemSite.delivery host).siteView.retryCycle = false := by
  unfold ItemSite.siteView; rfl
@[simp] theorem host?_wait : ItemSite.wait.host? = none := by unfold ItemSite.host? ItemSite.siteView; rfl
@[simp] theorem host?_boundary (host : OccurrenceId) : (ItemSite.boundary host).host? = some host := by unfold ItemSite.host? ItemSite.siteView; rfl
@[simp] theorem host?_arm (gateway : OccurrenceId) : (ItemSite.arm gateway).host? = some gateway := by unfold ItemSite.host? ItemSite.siteView; rfl
@[simp] theorem host?_start : ItemSite.start.host? = none := by unfold ItemSite.host? ItemSite.siteView; rfl
@[simp] theorem host?_job : ItemSite.job.host? = none := by unfold ItemSite.host? ItemSite.siteView; rfl
@[simp] theorem host?_staged : ItemSite.staged.host? = none := by unfold ItemSite.host? ItemSite.siteView; rfl
@[simp] theorem passive_wait : ItemSite.wait.passive = false := by unfold ItemSite.passive ItemSite.siteView; rfl
@[simp] theorem passive_boundary (host : OccurrenceId) : (ItemSite.boundary host).passive = false := by unfold ItemSite.passive ItemSite.siteView; rfl
@[simp] theorem passive_arm (gateway : OccurrenceId) : (ItemSite.arm gateway).passive = false := by unfold ItemSite.passive ItemSite.siteView; rfl
@[simp] theorem passive_start : ItemSite.start.passive = true := by unfold ItemSite.passive ItemSite.siteView; rfl
@[simp] theorem passive_job : ItemSite.job.passive = false := by unfold ItemSite.passive ItemSite.siteView; rfl
@[simp] theorem passive_staged : ItemSite.staged.passive = false := by unfold ItemSite.passive ItemSite.siteView; rfl
@[simp] theorem role_wait : ItemSite.wait.role = .element := by unfold ItemSite.role ItemSite.siteView; rfl
@[simp] theorem role_boundary (host : OccurrenceId) : (ItemSite.boundary host).role = .element := by unfold ItemSite.role ItemSite.siteView; rfl
@[simp] theorem role_arm (gateway : OccurrenceId) : (ItemSite.arm gateway).role = .element := by unfold ItemSite.role ItemSite.siteView; rfl
@[simp] theorem role_start : ItemSite.start.role = .element := by unfold ItemSite.role ItemSite.siteView; rfl
@[simp] theorem role_job : ItemSite.job.role = .job := by unfold ItemSite.role ItemSite.siteView; rfl
@[simp] theorem role_staged : ItemSite.staged.role = .element := by unfold ItemSite.role ItemSite.siteView; rfl

@[simp] theorem host?_timeout (task : OccurrenceId) (listener : String) : (ItemSite.timeout task listener).host? = some task := by
  unfold ItemSite.host? ItemSite.siteView; rfl
@[simp] theorem passive_timeout (task : OccurrenceId) (listener : String) : (ItemSite.timeout task listener).passive = false := by
  unfold ItemSite.passive ItemSite.siteView; rfl
@[simp] theorem role_timeout (task : OccurrenceId) (listener : String) : (ItemSite.timeout task listener).role = .job := by
  unfold ItemSite.role ItemSite.siteView; rfl
@[simp] theorem mapHost_timeout (f : OccurrenceId → OccurrenceId) (task : OccurrenceId) (listener : String) :
    (ItemSite.timeout task listener).mapHost f = .timeout (f task) listener := by unfold ItemSite.mapHost; rfl

@[simp] theorem host?_delivery (host : OccurrenceId) : (ItemSite.delivery host).host? = some host := by
  unfold ItemSite.host? ItemSite.siteView; rfl
@[simp] theorem passive_delivery (host : OccurrenceId) : (ItemSite.delivery host).passive = false := by
  unfold ItemSite.passive ItemSite.siteView; rfl
@[simp] theorem role_delivery (host : OccurrenceId) : (ItemSite.delivery host).role = .job := by
  unfold ItemSite.role ItemSite.siteView; rfl
@[simp] theorem mapHost_delivery (f : OccurrenceId → OccurrenceId) (host : OccurrenceId) :
    (ItemSite.delivery host).mapHost f = .delivery (f host) := by unfold ItemSite.mapHost; rfl

@[simp] theorem mapHost_wait (f : OccurrenceId → OccurrenceId) : ItemSite.wait.mapHost f = .wait := by unfold ItemSite.mapHost; rfl
@[simp] theorem mapHost_boundary (f : OccurrenceId → OccurrenceId) (host : OccurrenceId) :
    (ItemSite.boundary host).mapHost f = .boundary (f host) := by unfold ItemSite.mapHost; rfl
@[simp] theorem mapHost_arm (f : OccurrenceId → OccurrenceId) (gateway : OccurrenceId) :
    (ItemSite.arm gateway).mapHost f = .arm (f gateway) := by unfold ItemSite.mapHost; rfl
@[simp] theorem mapHost_start (f : OccurrenceId → OccurrenceId) : ItemSite.start.mapHost f = .start := by unfold ItemSite.mapHost; rfl
@[simp] theorem mapHost_job (f : OccurrenceId → OccurrenceId) : ItemSite.job.mapHost f = .job := by unfold ItemSite.mapHost; rfl
@[simp] theorem mapHost_staged (f : OccurrenceId → OccurrenceId) : ItemSite.staged.mapHost f = .staged := by
  unfold ItemSite.mapHost; rfl

theorem role_cases (site : ItemSite) : site.role = .element ∨ site.role = .job := by
  cases site <;> simp

theorem role_ne_body (site : ItemSite) : site.role ≠ .multiInstanceBody := by
  cases site <;> simp

@[simp] theorem mapHost_role (f : OccurrenceId → OccurrenceId) (site : ItemSite) : (site.mapHost f).role = site.role := by
  cases site <;> unfold ItemSite.mapHost ItemSite.role ItemSite.siteView <;> rfl

@[simp] theorem mapHost_host? (f : OccurrenceId → OccurrenceId) (site : ItemSite) :
    (site.mapHost f).host? = site.host?.map f := by
  cases site <;> unfold ItemSite.mapHost ItemSite.host? ItemSite.siteView <;> rfl

/-- Renaming hosts keeps a catch Event's own wait, which names none. -/
@[simp] theorem mapHost_eq_wait (f : OccurrenceId → OccurrenceId) (site : ItemSite) : site.mapHost f = .wait ↔ site = .wait := by
  cases site <;> simp

/-- Renaming hosts keeps a start Event's wait, which names none. -/
theorem mapHost_eq_start (f : OccurrenceId → OccurrenceId) (site : ItemSite) : site.mapHost f = .start ↔ site = .start := by
  cases site <;> simp

@[simp] theorem mapHost_passive (f : OccurrenceId → OccurrenceId) (site : ItemSite) : (site.mapHost f).passive = site.passive := by
  cases site <;> unfold ItemSite.mapHost ItemSite.passive ItemSite.siteView <;> rfl

/-- A renaming that fixes the site's host fixes the site. -/
theorem mapHost_fixed {f : OccurrenceId → OccurrenceId} {site : ItemSite} (fixed : ∀ host, site.host? = some host → f host = host) :
    site.mapHost f = site := by
  cases site <;> simp_all

/-- A site numbering on the element counter does not number on the job counter. -/
theorem role_element_ne_job {site : ItemSite} (role : site.role = .element) : site.role ≠ .job := by
  rw [role]; nofun

end Kernel.Laws.State
