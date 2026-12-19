module

public import Kernel.Laws.State.Removal

/-! # Laws of the kernel state: the open items cut by key

What the item cuts read by key (DC21) are, as the filters they replace: an occurrence's items, cut as one key range
(`closeOwnItems_eq`), a host's attached items, read off the attachment index (`attachedItems_eq`, `disarm_eq`), and the
items inside a scope occurrence (`withdrawInside_eq_of`), with what the cuts keep. The equations that see the bodies stay
in `Kernel.Laws.State.Removal` (`closeOwnItems_def`, `disarm_def`). Every State-layer writer of the open items keeps the
attachment and element indexes coherent with them (`AttachedIndexed`, `ElementsIndexed`, DC21): putting and closing an
item, closing an occurrence's items, disarming a host, clearing inside a scope occurrence and leaving it, removing an
occurrence and withdrawing the items inside a scope occurrence; the renaming's rebuild is `Kernel.Laws.State.Rename`'s
(`renameState_attached`, `renameState_elements`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- Erasing the items a predicate selects drops each from under the key it names, in a map whose items sit under their
own keys: an item index across a cut read as the filter it replaces. -/
theorem ItemsIndexedBy.filter {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {index : ItemIndex κ}
    {items : OpenItems} {named : OpenItem → Option κ} (indexed : ItemsIndexedBy index items named) (keyed : KeyedBy items)
    (p : OpenItem → Bool) :
    ItemsIndexedBy (((itemList items).filter p).foldl (fun index item => itemsDrop index item.id (named item)) index)
      (items.filter fun _ item => !p item) named := by
  have cut := indexed.cut ((itemList items).filter p) fun item member =>
    .inl ((mem_itemList_keyed keyed).mp (List.mem_filter.mp member).1)
  rwa [Range.foldl_erase_map_eq_filter (f := OpenItem.id), openItems_cut_eq keyed p] at cut

/-- The items of an occurrence read as one key range are its items in key order, in every state whose items sit under
their own keys. -/
theorem closeOwnItems_own {state : State} (keyed : KeyedBy state.openItems) (id : OccurrenceId) :
    rangeValues state.openItems ⟨id, .wait, default⟩ (·.occurrence == id) =
      (itemList state.openItems).filter (·.id.occurrence == id) := by
  rw [Range.rangeValues_eq_filter _ (RangeScopes.own_interval id _ _), itemList_toList, List.filter_map]
  congr 1
  refine List.filter_congr fun e member => ?_
  have named := keyed e.1 e.2 (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member)
  simp only [Function.comp_apply, named]

/-- **Closing an occurrence's items by key range** (`State.closeOwnItems`) is the filter of the items it replaces, in
every state whose items sit under their own keys. -/
theorem closeOwnItems_eq (state : State) (id : OccurrenceId) (keyed : KeyedBy state.openItems) : state.closeOwnItems id = { state with
      openItems := state.openItems.filter fun _ item => item.id.occurrence != id
      attached := ((itemList state.openItems).filter (·.id.occurrence == id)).foldl
        (fun index item => itemsDrop index item.id item.attachedTo) state.attached
      elements := ((itemList state.openItems).filter (·.id.occurrence == id)).foldl
        (fun index item => itemsDrop index item.id item.byElement) state.elements
      busyCount := busyUnmark state.busyCount (((itemList state.openItems).filter (·.id.occurrence == id)).flatMap OpenItem.busy)
      reachIn := reachUnmark state.reachIn (((itemList state.openItems).filter (·.id.occurrence == id)).flatMap OpenItem.elementReach), reporting := state.reachReported ((((itemList state.openItems).filter (·.id.occurrence == id)).flatMap OpenItem.elementReach).map (·.1))
      idled := idleReport state.idled state.issuing (((itemList state.openItems).filter (·.id.occurrence == id)).flatMap OpenItem.busy) } := by
  rw [closeOwnItems_def, closeOwnItems_own keyed, Range.eraseRange_eq_filter _ (RangeScopes.own_interval id _ _),
    Range.filter_congr_entries state.openItems (q := fun _ item => item.id.occurrence != id)
      fun k item found => by rw [keyed k item found]; rfl]

/-- The items attached to a host read off the attachment index (`State.attachedItems`) are the filter of the open items
by host, in key order, wherever the index indexes them (`itemsIn_eq`). -/
theorem attachedItems_eq {s : State} (indexed : AttachedIndexed s) (host : OccurrenceId) :
    s.attachedItems host = (itemList s.openItems).filter (·.attachedTo == some host) := by
  rw [attachedItems_def]; exact itemsIn_eq indexed host

/-- **`State.disarm` closes the items attached to `host` and drops the reservations they hold**: its reads off the
attachment index and its cuts by key are the filters they replace, in every state whose items and occurrences sit under
their own keys and whose attachment index indexes its items. -/
theorem disarm_eq {s : State} (ready : RangeKeyed s) (indexed : AttachedIndexed s) (host : OccurrenceId) :
    s.disarm host = { s with
    openItems := s.openItems.filter fun _ item => item.attachedTo != some host
    attached := ((itemList s.openItems).filter (·.attachedTo == some host)).foldl
      (fun index item => itemsDrop index item.id item.attachedTo) s.attached
    elements := ((itemList s.openItems).filter (·.attachedTo == some host)).foldl
      (fun index item => itemsDrop index item.id item.byElement) s.elements
    occurrenceMap := s.occurrenceMap.filter fun _ occurrence =>
      occurrence.begun || !((itemList s.openItems).filter (·.attachedTo == some host)).any (·.id.occurrence == occurrence.id)
    itemOrdinals := s.itemOrdinals.filter fun id _ => !s.occurrences.any fun occurrence =>
      occurrence.id == id && !occurrence.begun && ((itemList s.openItems).filter (·.attachedTo == some host)).any (·.id.occurrence == occurrence.id)
    busyCount := busyUnmark s.busyCount (((itemList s.openItems).filter (·.attachedTo == some host)).flatMap OpenItem.busy)
    reachIn := reachUnmark s.reachIn (((itemList s.openItems).filter (·.attachedTo == some host)).flatMap OpenItem.elementReach), reporting := s.reachReported ((((itemList s.openItems).filter (·.attachedTo == some host)).flatMap OpenItem.elementReach).map (·.1)) (((itemList s.openItems).filter (·.attachedTo == some host)).filterMap fun item => ((s.occurrenceMap[item.id.occurrence]?).filter (!·.begun)).map fun _ => item.id.occurrence)
    idled := idleReport s.idled s.issuing
      (((itemList s.openItems).filter (·.attachedTo == some host)).flatMap OpenItem.busy)
    refs := (((itemList s.openItems).filter (·.attachedTo == some host)).filterMap fun item =>
      ((s.occurrenceMap[item.id.occurrence]?).filter (!·.begun)).map fun _ => item.id.occurrence).foldl s.refsErase s.refs } := by
  have dropped : ∀ id, (((itemList s.openItems).filter (·.attachedTo == some host)).filterMap fun item =>
      ((s.occurrenceMap[item.id.occurrence]?).filter (!·.begun)).map fun _ => item.id.occurrence).contains id =
      s.occurrences.any fun occurrence =>
        occurrence.id == id && !occurrence.begun &&
          ((itemList s.openItems).filter (·.attachedTo == some host)).any (·.id.occurrence == occurrence.id) := by
    intro id
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filterMap, List.any_eq_true]
    constructor
    · rintro ⟨item, member, found⟩
      cases at_ : s.occurrenceMap[item.id.occurrence]? with
      | none => simp only [at_, Option.filter_none, Option.map_none, reduceCtorEq] at found
      | some occurrence =>
        rw [at_] at found
        cases begun : occurrence.begun <;> simp [Option.filter, begun] at found
        subst found
        have named := ready.occurrences _ _ at_
        refine ⟨occurrence, by rw [occurrences_eq]; exact mem_occurrenceList.mpr ⟨_, at_⟩, ?_⟩
        simp only [named, beq_self_eq_true, begun, Bool.not_false, Bool.and_self, Bool.true_and, List.any_eq_true]
        exact ⟨item, member, by simp only [BEq.rfl]⟩
    · rintro ⟨occurrence, member, holds⟩
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_true] at holds
      obtain ⟨⟨named, unbegun⟩, item, inside, same⟩ := holds
      rw [occurrences_eq] at member
      obtain ⟨k, at_⟩ := mem_occurrenceList.mp member
      have keyedHere := ready.occurrences k occurrence at_
      subst named
      rw [← keyedHere] at at_
      refine ⟨item, inside, ?_⟩
      rw [same, at_]
      simp only [Option.filter, unbegun, Bool.not_false, ↓reduceIte, Option.map_some]
  rw [disarm_def, attachedItems_eq indexed, Range.foldl_erase_eq_filter, Range.foldl_erase_eq_filter,
    Range.foldl_erase_map_eq_filter]
  congr 1
  case e_itemOrdinals => exact Range.filter_congr_entries _ fun k _ _ => by rw [dropped k]
  case e_openItems =>
    refine Range.filter_congr_entries _ fun k item found => ?_
    have named := ready.items k item found
    have listed : item ∈ itemList s.openItems := mem_itemList.mpr ⟨k, found⟩
    cases attachedHere : item.attachedTo == some host
    · simp only [List.any_filter, Bool.not_eq_eq_eq_not, Bool.not_true, attachedHere, bne, Bool.not_false]
      rw [List.any_eq_false]
      intro other inside
      simp only [Bool.and_eq_true, not_and, Bool.not_eq_true]
      intro attachedOther
      cases same : other.id == k
      · rfl
      · have : other = item := ready.items.eq_of_id (by simpa only using inside) listed (by rw [named]; exact beq_iff_eq.mp same)
        subst this
        simp only [attachedHere, Bool.false_eq_true] at attachedOther
    · simp only [bne, attachedHere, Bool.not_true, Bool.not_eq_false', List.any_eq_true, List.mem_filter]
      exact ⟨item, ⟨listed, attachedHere⟩, by simp only [named, BEq.rfl]⟩
  case e_occurrenceMap =>
    refine Range.filter_congr_entries _ fun k occurrence found => ?_
    have named := ready.occurrences k occurrence found
    have unique : ∀ (p : Occurrence → Bool), (s.occurrences.any fun other => other.id == k && p other) = p occurrence := by
      intro p
      rw [Bool.eq_iff_iff, List.any_eq_true]
      constructor
      · rintro ⟨other, member, holds⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at holds
        rw [occurrences_eq] at member
        obtain ⟨k', at_⟩ := mem_occurrenceList.mp member
        rw [← ready.occurrences k' other at_, holds.1, found] at at_
        cases Option.some.inj at_
        exact holds.2
      · intro holds
        exact ⟨occurrence, by rw [occurrences_eq]; exact mem_occurrenceList.mpr ⟨k, found⟩, by simp only [named,
            BEq.rfl, holds, Bool.and_self]⟩
    rw [dropped k, show (s.occurrences.any fun other => other.id == k && !other.begun &&
        ((itemList s.openItems).filter (·.attachedTo == some host)).any (·.id.occurrence == other.id)) =
        (s.occurrences.any fun other => other.id == k && (!other.begun &&
          ((itemList s.openItems).filter (·.attachedTo == some host)).any (·.id.occurrence == other.id))) by
        simp only [Bool.and_assoc], unique]
    cases occurrence.begun <;> simp


/-! ## The attachment index's writers -/

variable {le : Issue → Issue → Bool}

/-- `State.withdrawInside` closes the open items inside the scope occurrence, read as the filters they replace. -/
theorem withdrawInside_eq_of {s : State} (ready : RangeKeyed s) (scope : ScopeOccurrenceId) :
    s.withdrawInside scope = { s with
      openItems := s.openItems.filter fun _ item => !(s.inside scope).contains item.scope
      attached := (itemList s.openItems |>.filter fun (item : OpenItem) => (s.inside scope).contains item.scope).foldl
        (fun index item => itemsDrop index item.id item.attachedTo) s.attached
      elements := (itemList s.openItems |>.filter fun (item : OpenItem) => (s.inside scope).contains item.scope).foldl
        (fun index item => itemsDrop index item.id item.byElement) s.elements
      busyCount := busyUnmark s.busyCount
        ((itemList s.openItems |>.filter fun (item : OpenItem) => (s.inside scope).contains item.scope).flatMap OpenItem.busy)
      reachIn := reachUnmark s.reachIn
        ((itemList s.openItems |>.filter fun (item : OpenItem) => (s.inside scope).contains item.scope).flatMap OpenItem.elementReach), reporting := s.reachReported (((itemList s.openItems |>.filter fun (item : OpenItem) => (s.inside scope).contains item.scope).flatMap OpenItem.elementReach).map (·.1))
      idled := idleReport s.idled s.issuing
        ((itemList s.openItems |>.filter fun (item : OpenItem) => (s.inside scope).contains item.scope).flatMap OpenItem.busy) } := by
  rw [withdrawInside_eq, itemsInside_eq ready, openItems_cut_eq ready.items]

/-- What a cut lists stands under its own key in a map whose items sit under their own keys. -/
theorem listed_present {items : OpenItems} (keyed : KeyedBy items) {gone : List OpenItem} (within : ∀ item ∈ gone, item ∈ itemList items) :
    ∀ item ∈ gone, items[item.id]? = some item ∨ items[item.id]? = none :=
  fun item member => .inl ((mem_itemList_keyed keyed).mp (within item member))

theorem putItem_attached {s : State} (indexed : AttachedIndexed s) (item : OpenItem) (occurrence : Occurrence) : AttachedIndexed (s.putItem item occurrence) := by
  rw [putItem_eq]
  exact indexed.put item

theorem closeItem_attached {s : State} (indexed : AttachedIndexed s) (id : ItemKey) : AttachedIndexed (s.closeItem id) := by
  rw [closeItem_eq]
  exact indexed.erase id fun _ found => found

theorem closeOwnItems_attached {s : State} (keyed : KeyedBy s.openItems) (indexed : AttachedIndexed s) (id : OccurrenceId) :
    AttachedIndexed (s.closeOwnItems id) := by
  rw [closeOwnItems_eq s id keyed]
  exact indexed.filter keyed _

theorem disarm_attached {s : State} (ready : RangeKeyed s) (indexed : AttachedIndexed s) (host : OccurrenceId) :
    AttachedIndexed (s.disarm host) := by
  rw [disarm_eq ready indexed]
  exact indexed.filter ready.items _

theorem clearInside_attached {s : State} (ready : RangeKeyed s) (indexed : AttachedIndexed s) (scope : ScopeOccurrenceId)
    (keep : List OccurrenceId) : AttachedIndexed (s.clearInside le scope keep) := by
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope keep
  rw [made]
  have cut := indexed.cut (s.clearedItems scope keep) (listed_present ready.items fun item member => by
    rw [clearedItems_eq (le := le) ready] at member; exact (List.mem_filter.mp member).1)
  rwa [Range.foldl_erase_map_eq_filter] at cut

theorem leaveScope_attached {s : State} (ready : RangeKeyed s) (indexed : AttachedIndexed s) (scope : ScopeOccurrenceId) :
    AttachedIndexed (s.leaveScope le scope) := by
  rw [(leaveScope_eq s scope).1]
  exact clearInside_attached (le := le) ready indexed scope []

theorem leaveAll_attached : ∀ (scopes : List ScopeOccurrence) (t : State), RangeKeyed t → AttachedIndexed t →
    AttachedIndexed (scopes.foldl (fun t entry => t.leaveScope le entry.id) t)
  | [], _, _, indexed => indexed
  | entry :: rest, _, ready, indexed =>
    leaveAll_attached rest _ (leaveScope_rangeKeyed ready entry.id) (leaveScope_attached ready indexed entry.id)

/-- Removing an occurrence keeps the attachment index coherent: its record goes, and each scope occurrence it owns is
left. -/
theorem removeOccurrence_attached {s : State} (ready : RangeKeyed s) (indexed : AttachedIndexed s) (id : OccurrenceId) :
    AttachedIndexed (s.removeOccurrence le id) := by
  rw [removeOccurrence_def]
  exact leaveAll_attached _ _ (withoutRecord_rangeKeyed ready id) (by rw [withoutRecord_eq]; exact indexed)

theorem withdrawInside_attached {s : State} (ready : RangeKeyed s) (indexed : AttachedIndexed s) (scope : ScopeOccurrenceId) :
    AttachedIndexed (s.withdrawInside scope) := by
  rw [withdrawInside_eq]
  have cut := indexed.cut (s.itemsInside scope) (listed_present ready.items fun item member => by
    rw [itemsInside_eq ready] at member; exact (List.mem_filter.mp member).1)
  rwa [Range.foldl_erase_map_eq_filter] at cut

/-! ## The element index's writers -/

theorem putItem_elements {s : State} (indexed : ElementsIndexed s) (item : OpenItem) (occurrence : Occurrence) : ElementsIndexed (s.putItem item occurrence) := by
  rw [putItem_eq]
  exact indexed.put item

theorem closeItem_elements {s : State} (indexed : ElementsIndexed s) (id : ItemKey) : ElementsIndexed (s.closeItem id) := by
  rw [closeItem_eq]
  exact indexed.erase id fun _ found => found

theorem closeOwnItems_elements {s : State} (keyed : KeyedBy s.openItems) (indexed : ElementsIndexed s) (id : OccurrenceId) :
    ElementsIndexed (s.closeOwnItems id) := by
  rw [closeOwnItems_eq s id keyed]
  exact indexed.filter keyed _

theorem disarm_elements {s : State} (ready : RangeKeyed s) (attached : AttachedIndexed s) (indexed : ElementsIndexed s)
    (host : OccurrenceId) : ElementsIndexed (s.disarm host) := by
  rw [disarm_eq ready attached]
  exact indexed.filter ready.items _

theorem clearInside_elements {s : State} (ready : RangeKeyed s) (indexed : ElementsIndexed s) (scope : ScopeOccurrenceId)
    (keep : List OccurrenceId) : ElementsIndexed (s.clearInside le scope keep) := by
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope keep
  rw [made]
  have cut := indexed.cut (s.clearedItems scope keep) (listed_present ready.items fun item member => by
    rw [clearedItems_eq (le := le) ready] at member; exact (List.mem_filter.mp member).1)
  rwa [Range.foldl_erase_map_eq_filter] at cut

theorem leaveScope_elements {s : State} (ready : RangeKeyed s) (indexed : ElementsIndexed s) (scope : ScopeOccurrenceId) :
    ElementsIndexed (s.leaveScope le scope) := by
  rw [(leaveScope_eq s scope).1]
  exact clearInside_elements (le := le) ready indexed scope []

theorem leaveAll_elements : ∀ (scopes : List ScopeOccurrence) (t : State), RangeKeyed t → ElementsIndexed t →
    ElementsIndexed (scopes.foldl (fun t entry => t.leaveScope le entry.id) t)
  | [], _, _, indexed => indexed
  | entry :: rest, _, ready, indexed =>
    leaveAll_elements rest _ (leaveScope_rangeKeyed ready entry.id) (leaveScope_elements ready indexed entry.id)

/-- Removing an occurrence keeps the element index coherent: its record goes, and each scope occurrence it owns is
left. -/
theorem removeOccurrence_elements {s : State} (ready : RangeKeyed s) (indexed : ElementsIndexed s) (id : OccurrenceId) :
    ElementsIndexed (s.removeOccurrence le id) := by
  rw [removeOccurrence_def]
  exact leaveAll_elements _ _ (withoutRecord_rangeKeyed ready id) (by rw [withoutRecord_eq]; exact indexed)

theorem withdrawInside_elements {s : State} (ready : RangeKeyed s) (indexed : ElementsIndexed s) (scope : ScopeOccurrenceId) :
    ElementsIndexed (s.withdrawInside scope) := by
  rw [withdrawInside_eq]
  have cut := indexed.cut (s.itemsInside scope) (listed_present ready.items fun item member => by
    rw [itemsInside_eq ready] at member; exact (List.mem_filter.mp member).1)
  rwa [Range.foldl_erase_map_eq_filter] at cut

/-- Disarming keeps a sublist of the occurrences: it drops only reservations hanging on the host. -/
theorem disarm_occurrences (s : State) (host : OccurrenceId) : (s.disarm host).occurrences.Sublist s.occurrences := by
  rw [disarm_def, occurrences_eq, Range.foldl_erase_eq_filter]
  exact occurrenceList_filter_sublist _ _

/-- Disarming keeps every begun occurrence: it drops only the unbegun reservations it looks up. -/
theorem disarm_keeps_begun (s : State) (host : OccurrenceId) {o : Occurrence} (member : o ∈ s.occurrences)
    (begun : o.begun = true) : o ∈ (s.disarm host).occurrences := by
  obtain ⟨k, found⟩ := mem_occurrenceList.mp member
  have absent : k ∉ (s.attachedItems host).filterMap fun item =>
      ((s.occurrenceMap[item.id.occurrence]?).filter (!·.begun)).map fun _ => item.id.occurrence := by
    intro named
    obtain ⟨item, _, hit⟩ := List.mem_filterMap.mp named
    cases look : s.occurrenceMap[item.id.occurrence]? with
    | none => simp only [look, Option.filter_none, Option.map_none, reduceCtorEq] at hit
    | some v =>
      cases flag : v.begun <;> simp [look, flag, Option.filter] at hit
      subst hit
      rw [found] at look
      cases look
      simp only [begun, Bool.true_eq_false] at flag
  rw [disarm_def, occurrences_eq, Range.foldl_erase_eq_filter]
  refine mem_occurrenceList.mpr ⟨k, ?_⟩
  rw [Std.ExtTreeMap.getElem?_filter', found]
  simp only [List.contains_eq_mem, absent, decide_false, Bool.not_false, Option.filter_eq_some_iff, and_self]

/-- Disarming keeps no open item the state did not hold. -/
theorem disarm_items (s : State) (host : OccurrenceId) {item : OpenItem}
    (inside : item ∈ itemList (s.disarm host).openItems) : item ∈ itemList s.openItems := by
  rw [disarm_def, Range.foldl_erase_map_eq_filter (fun item : OpenItem => item.id)] at inside
  simp only [mem_itemList, Std.ExtTreeMap.getElem?_filter', Option.filter_eq_some_iff] at inside ⊢
  obtain ⟨k, found, _⟩ := inside
  exact ⟨k, found⟩

/-- `closeOwnItems` keeps the scope occurrences and the occurrences, and leaves only items that wait for another
occurrence. -/
theorem closeOwnItems_facts (state : State) (id : OccurrenceId) (keyed : KeyedBy state.openItems) :
    (state.closeOwnItems id).scopeMap = state.scopeMap ∧ (state.closeOwnItems id).occurrences = state.occurrences ∧
      (∀ item ∈ itemList (state.closeOwnItems id).openItems, item ∈ itemList state.openItems) ∧
      ∀ item ∈ itemList (state.closeOwnItems id).openItems, item.id.occurrence ≠ id := by
  rw [closeOwnItems_eq _ _ keyed]
  refine ⟨rfl, rfl, fun item member => (mem_itemList_filter_val.mp (member)).1,
    fun item member => ?_⟩
  simpa only [ne_eq, bne_iff_ne] using (mem_itemList_filter_val.mp (member)).2

end Kernel.Laws.State
