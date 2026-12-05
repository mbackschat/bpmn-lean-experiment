module

public import Kernel.Laws.State.RangeScopes
public import Kernel.Laws.State.Transitions

/-! # Laws of the kernel state: the subtree of a scope occurrence

In a well-formed state a standing scope occurrence's parent stands, and the subtree `State.subtree` walks from a
present scope occurrence is exactly what lies within it (`Within`). What a clearing reads within a scope occurrence by
key range (`Kernel.State.Tree`) is the filter of the whole family it replaces whenever the state is `RangeKeyed`, which
`WellFormed` carries. `Kernel.Laws.State` imports this module; nothing executable does.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- Under the keyed invariant, the keys below `P` are the standing scope occurrences whose identifiers lie below it. -/
theorem mem_nestedKeys_scopes {s : State} (keyed : ScopesKeyed s.scopeMap) (P x : ScopeOccurrenceId) :
    x ∈ s.nestedKeys P ↔ ∃ entry ∈ s.scopes, entry.id = x ∧ State.below P.segments x.segments = true := by
  rw [mem_nestedKeys]
  constructor
  · rintro ⟨found, below⟩
    obtain ⟨entry, at_⟩ := Option.isSome_iff_exists.mp found
    exact ⟨entry, mem_scopeList.mpr ⟨x, at_⟩, keyed x entry at_, below⟩
  · rintro ⟨entry, member, rfl, below⟩
    obtain ⟨k, at_⟩ := mem_scopeList.mp member
    have own : entry.id = k := keyed k entry at_
    exact ⟨by rw [own, at_]; rfl, below⟩

/-- Under the keyed invariant, `State.subtree` holds `scope` and the standing scope occurrences whose keys lie below its
key, under every position order. -/
theorem mem_subtree_scopes {s : State} (keyed : ScopesKeyed s.scopeMap) (le : Issue → Issue → Bool) (scope x : ScopeOccurrenceId) :
    x ∈ s.subtree le scope ↔ x = scope ∨ ∃ entry ∈ s.scopes, entry.id = x ∧ State.below scope.segments x.segments = true := by
  rw [mem_subtree, mem_nestedKeys_scopes keyed]

/-- `State.insideHas` is `State.subtree`'s membership, under every position order. -/
theorem insideHas_eq (s : State) (le : Issue → Issue → Bool) (scope x : ScopeOccurrenceId) :
    s.insideHas scope x = (s.subtree le scope).contains x := by
  rw [insideHas_def, Bool.eq_iff_iff, List.contains_iff_mem, mem_subtree, mem_nestedKeys,
    Std.ExtTreeMap.contains_eq_isSome_getElem?]
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true]
  exact or_congr_right and_comm

/-- `State.insideHas` at `scope` is `State.inside`'s membership test, as a function. -/
theorem insideHas_inside (s : State) (scope : ScopeOccurrenceId) : s.insideHas scope = (s.inside scope).contains := by
  funext x
  rw [insideHas_def, Bool.eq_iff_iff, List.contains_iff_mem, mem_inside, mem_nestedKeys,
    Std.ExtTreeMap.contains_eq_isSome_getElem?]
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true]
  exact or_congr_right and_comm

/-- `State.insideHas` at `scope` is `State.subtree`'s membership test, as a function, under every position order. -/
theorem insideHas_fun (s : State) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) :
    s.insideHas scope = (s.subtree le scope).contains :=
  funext (insideHas_eq s le scope)

/-- Asking a list without `a` for `x` asks whether `x` is not `a` and the list holds it. -/
theorem contains_filter_ne {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a x : α) :
    (l.filter (· != a)).contains x = (x != a && l.contains x) := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem, and_comm]

end Kernel.Laws.State

namespace Kernel.Laws.State.RangeScopes

open Kernel Kernel.Laws.State.Range

/-- A scope occurrence in the subtree other than its root is a standing one strictly below the root. -/
theorem mem_nested {s : State} (keyed : ScopesKeyed s.scopeMap) (le : Issue → Issue → Bool) (P x : ScopeOccurrenceId) :
    x ∈ (s.subtree le P).filter (· != P) ↔
      x ≠ P ∧ ∃ entry ∈ s.scopes, entry.id = x ∧ State.below P.segments x.segments = true := by
  simp only [List.mem_filter, mem_subtree_scopes keyed, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨rfl | found, ne⟩
    · exact absurd rfl ne
    · exact ⟨ne, found⟩
  · rintro ⟨ne, found⟩
    exact ⟨.inr found, ne⟩

/-- Under the keyed invariant, a standing scope occurrence is nested in `P`'s subtree exactly when its key lies
strictly below `P`. -/
theorem nested_contains (s : State) (le : Issue → Issue → Bool) (P k : ScopeOccurrenceId) (entry : ScopeOccurrence)
    (keyed : ScopesKeyed s.scopeMap) (found : s.scopeMap[k]? = some entry) :
    ((s.subtree le P).filter (· != P)).contains entry.id = State.below P.segments k.segments := by
  have own : entry.id = k := keyed k entry found
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem, mem_nested keyed, own]
  constructor
  · rintro ⟨_, found'⟩
    obtain ⟨_, _, _, hb⟩ := found'
    exact hb
  · intro hb
    refine ⟨fun same => ?_, entry, mem_scopeList.mpr ⟨k, found⟩, own, hb⟩
    subst same
    have := ((below_iff _ _).mp hb).2
    omega

end Kernel.Laws.State.RangeScopes

namespace Kernel.Laws.State

variable {le : Issue → Issue → Bool}

open Kernel

variable {program : Program}

/-- What lies within the root is the root or stands. -/
private theorem within_root_stands {s : State} (formed : WellFormed program s) :
    ∀ {x outer : ScopeOccurrenceId}, Within s x outer → outer = State.root → x ∈ scopeIds s
  | _, _, .refl _, rfl => formed.rooted.1
  | _, _, .parent _ _ _ member _ _, _ => List.mem_map_of_mem (f := ScopeOccurrence.id) member

/-- A standing scope occurrence's parent stands, in a rooted state. -/
theorem parent_stands {s : State} (formed : WellFormed program s) {entry : ScopeOccurrence} (member : entry ∈ s.scopes)
    {segment : ScopeSegment} {rest : List ScopeSegment} (keyed : entry.id.segments = segment :: rest) :
    (.ofSegments rest : ScopeOccurrenceId) ∈ scopeIds s := by
  suffices up : ∀ {x outer : ScopeOccurrenceId}, Within s x outer → outer = State.root → x = entry.id →
      (.ofSegments rest : ScopeOccurrenceId) ∈ scopeIds s from up (formed.rooted.2.2 entry member) rfl rfl
  intro x outer within rooted named
  cases within with
  | refl =>
    subst rooted
    have orphan := (formed.rooted.2.1 entry member).mpr named.symm
    rw [ScopeOccurrence.parent_eq, ScopeOccurrenceId.parent?_cons_eq keyed] at orphan
    cases orphan
  | parent child parent _ _ link above =>
    have same : parent = .ofSegments rest := by
      rw [ScopeOccurrence.parent_eq, named, ScopeOccurrenceId.parent?_cons_eq keyed] at link
      exact (Option.some.inj link).symm
    exact same ▸ within_root_stands formed above rooted

/-- In a well-formed state, the subtree of a present scope occurrence is exactly what lies within it. -/
theorem subtree_iff {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s)
    (x : ScopeOccurrenceId) : x ∈ s.subtree le scope ↔ Within s x scope := by
  rw [mem_subtree_scopes formed.distinct.scopesKeyed]
  constructor
  · rintro (rfl | ⟨entry, member, rfl, below⟩)
    · exact .refl _
    · suffices up : ∀ (segments : List ScopeSegment) (entry : ScopeOccurrence), entry ∈ s.scopes →
          entry.id.segments = segments → State.below scope.segments segments = true → Within s entry.id scope from
        up _ entry member rfl below
      intro segments
      induction segments with
      | nil => intro _ _ _ below; simp [below_nil] at below
      | cons segment rest ih =>
        intro entry member keyed below
        have link : entry.parent = some (.ofSegments rest) := by
          rw [ScopeOccurrence.parent_eq, ScopeOccurrenceId.parent?_cons_eq keyed]
        rw [below_cons, Bool.or_eq_true, beq_iff_eq] at below
        rcases below with same | deeper
        · have top : (.ofSegments rest : ScopeOccurrenceId) = scope := by rw [same, ScopeOccurrenceId.ofSegments_eta]
          exact .parent entry _ scope member link (top ▸ .refl _)
        · obtain ⟨parentEntry, parentMember, named⟩ := List.mem_map.mp (parent_stands formed member keyed)
          exact .parent entry _ scope member link
            (named ▸ ih parentEntry parentMember (by rw [named, ScopeOccurrenceId.ofSegments_segments]) deeper)
  · intro within
    induction within with
    | refl => exact .inl rfl
    | parent child parent outer member link _ ih =>
      have keyed : ∃ segment, child.id.segments = segment :: parent.segments :=
        ScopeOccurrenceId.parent?_eq_some.mp (by rwa [ScopeOccurrence.parent_eq] at link)
      obtain ⟨segment, keyed⟩ := keyed
      refine .inr ⟨child, member, rfl, ?_⟩
      rw [keyed, below_cons, Bool.or_eq_true, beq_iff_eq]
      rcases ih present with same | ⟨_, _, rfl, deeper⟩
      · exact .inl (by rw [same])
      · exact .inr deeper

/-- In a well-formed state, what lies inside a present scope occurrence (`State.inside`) is exactly what lies within it. -/
theorem inside_iff {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s)
    (x : ScopeOccurrenceId) : x ∈ s.inside scope ↔ Within s x scope := by
  rw [← mem_subtree_inside s (fun _ _ => true)]
  exact subtree_iff (le := fun _ _ => true) formed present x

/-! ## What a clearing reads by key range (DC21)

A clearing reads the occurrences, open items and scope occurrences it removes as key ranges (`State.occurrencesAt`,
`State.itemsWithin`, `State.occurrencesWithin`, `State.scopesBelow`) and cuts what it read by key. Each read equals the
filter of the whole family it replaces when every entry sits under its own key and that key leads with the scope
occurrence the entry stands in: `RangeKeyed`, which `WellFormed` carries (`WellFormed.rangeKeyed`) and every removal
keeps, since it only cuts. -/

/-- What a clearing's key-range reads need of the state (DC21): every scope occurrence, occurrence and open item sits
under its own key, an occurrence's key leads with the scope occurrence it stands in (`Owned.occurrenceKeys`), and so
does an item's (`Owned.itemOccurrences`). -/
structure RangeKeyed (s : State) : Prop where
  scopes : ScopesKeyed s.scopeMap
  occurrences : OccurrencesKeyed s.occurrenceMap
  occurrenceScopes : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope
  items : KeyedBy s.openItems
  itemScopes : ∀ item ∈ itemList s.openItems, item.id.occurrence.scope = item.scope
  /-- A Multi-Instance body's scope occurrence is a child of the one its key leads with (`RenameCovered.bodies`), so a
  clearing reads a scope occurrence's runs off its parent's key range (`clearRuns_eq`). -/
  runs : RunsKeyed s.slots.multiInstanceMap
  /-- A held occurrence's scope occurrence is the one its key leads with (`RenameCovered.held`), so a clearing reads the
  occurrences held within a scope occurrence off its key range (`heldWithin_subtree`). -/
  held : HeldKeyed s.slots.heldMap

theorem WellFormed.rangeKeyed {s : State} (formed : WellFormed program s) : RangeKeyed s :=
  ⟨formed.distinct.scopesKeyed, formed.distinct.occurrencesKeyed, formed.owned.occurrenceKeys, formed.distinct.items,
    fun item member => by
      obtain ⟨occurrence, present, same, facts⟩ := formed.owned.itemOccurrences item member
      rw [← same, formed.owned.occurrenceKeys occurrence present, facts.2],
    fun k v found => by
      obtain ⟨standing, parent⟩ := formed.covered.bodies k v found
      obtain ⟨entry, member, same⟩ := List.mem_map.mp standing
      exact same ▸ parent entry member same,
    fun k v found => (formed.covered.held k v found).1⟩

/-- What only cuts the three maps keeps them `RangeKeyed`: every removal (`clearInside_rangeKeyed`, …). -/
theorem RangeKeyed.sub {s t : State} (ready : RangeKeyed s) (scopes : ScopesSub t.scopeMap s.scopeMap)
    (occurrences : OccurrencesSub t.occurrenceMap s.occurrenceMap) (items : ItemsSub t.openItems s.openItems)
    (runs : ∀ (k : OccurrenceId) (v : MultiInstanceRecord), t.slots.multiInstanceMap[k]? = some v →
      s.slots.multiInstanceMap[k]? = some v)
    (held : ∀ (k : OccurrenceId) (v : ScopeOccurrenceId), t.slots.heldMap[k]? = some v → s.slots.heldMap[k]? = some v) :
    RangeKeyed t where
  runs k v found := ready.runs k v (runs k v found)
  held k v found := ready.held k v (held k v found)
  scopes := scopes.keyed ready.scopes
  occurrences := occurrences.keyed ready.occurrences
  occurrenceScopes o member := by
    rw [occurrences_eq] at member
    obtain ⟨k, found⟩ := mem_occurrenceList.mp member
    exact ready.occurrenceScopes o (by rw [occurrences_eq]; exact mem_occurrenceList.mpr ⟨k, occurrences k o found⟩)
  items k item found := ready.items k item (items k item found)
  itemScopes item member := by
    obtain ⟨k, found⟩ := mem_itemList.mp member
    exact ready.itemScopes item (mem_itemList.mpr ⟨k, items k item found⟩)

/-- An occurrence of a `RangeKeyed` state sits under its own key, which leads with its scope occurrence. -/
theorem RangeKeyed.occurrence_scope {s : State} (ready : RangeKeyed s) {k : OccurrenceId} {o : Occurrence}
    (found : s.occurrenceMap[k]? = some o) : k.scope = o.scope := by
  rw [← ready.occurrences k o found]
  exact ready.occurrenceScopes o (by rw [occurrences_eq]; exact mem_occurrenceList.mpr ⟨k, found⟩)

theorem RangeKeyed.item_scope {s : State} (ready : RangeKeyed s) {k : ItemKey} {item : OpenItem}
    (found : s.openItems[k]? = some item) : k.occurrence.scope = item.scope := by
  rw [← ready.items k item found]
  exact ready.itemScopes item (mem_itemList.mpr ⟨k, found⟩)

theorem atOrBelow_iff (scope x : ScopeOccurrenceId) : State.atOrBelow scope x = true ↔ RangeScopes.InRange scope x := by
  rw [← RangeScopes.region_iff]; simp [atOrBelow_def]

/-- The occurrence keys within a scope occurrence are one interval with its anchor. -/
theorem occurrenceWithin_interval (scope : ScopeOccurrenceId) :
    Range.Interval (OccurrenceId.anchor scope) (State.atOrBelow scope ·.scope) := by
  have anchor : State.atOrBelow scope (OccurrenceId.anchor scope).scope = true := by simp [atOrBelow_def, OccurrenceId.anchor_scope]
  intro a b c ha hc hab hbc
  have ia : RangeScopes.InRange scope a.scope := (atOrBelow_iff _ _).mp (by rcases ha with rfl | h <;> simp_all)
  have ic : RangeScopes.InRange scope c.scope := (atOrBelow_iff _ _).mp (by rcases hc with rfl | h <;> simp_all)
  exact .inr ((atOrBelow_iff _ _).mpr (RangeScopes.occurrence_convex scope a b c ia ic hab hbc))

/-- The item keys within a scope occurrence are one interval with its anchor. -/
theorem itemWithin_interval (scope : ScopeOccurrenceId) :
    Range.Interval (⟨OccurrenceId.anchor scope, .wait, default⟩ : ItemKey) (State.atOrBelow scope ·.occurrence.scope) := by
  intro a b c ha hc hab hbc
  have ia : RangeScopes.InRange scope a.occurrence.scope :=
    (atOrBelow_iff _ _).mp (by rcases ha with rfl | h <;> simp_all [atOrBelow_def, OccurrenceId.anchor_scope])
  have ic : RangeScopes.InRange scope c.occurrence.scope :=
    (atOrBelow_iff _ _).mp (by rcases hc with rfl | h <;> simp_all [atOrBelow_def, OccurrenceId.anchor_scope])
  exact .inr ((atOrBelow_iff _ _).mpr (RangeScopes.item_convex scope a b c ia ic hab hbc))

/-- **The arrivals parked within a scope occurrence, read by key range** (`State.parkedWithin`), are the filter of all
parked arrivals, whatever the state: a parked arrival is its key's occurrence. -/
theorem parkedWithin_eq (s : State) (scope : ScopeOccurrenceId) :
    s.parkedWithin scope = (parkedList s.slots.parkedMap).filter (State.atOrBelow scope ·.occurrence.scope) := by
  rw [parkedWithin_def, Range.rangeKeys_eq_filter _ (occurrenceWithin_interval scope)]
  suffices read : ∀ l : List (OccurrenceId × FlowId), (∀ e ∈ l, e ∈ s.slots.parkedMap.toList) →
      ((l.map (·.1)).filter (State.atOrBelow scope ·.scope)).filterMap (fun occurrence =>
        (s.slots.parkedMap[occurrence]?).map fun flow => ({ occurrence, flow } : Parked)) =
      (l.map fun (occurrence, flow) => ({ occurrence, flow } : Parked)).filter (State.atOrBelow scope ·.occurrence.scope) from
    by rw [parkedList_def]; exact read _ fun _ h => h
  intro l
  induction l with
  | nil => intro _; rfl
  | cons e rest ih =>
    intro listed
    have here : s.slots.parkedMap[e.1]? = some e.2 :=
      Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (listed e (List.mem_cons_self ..))
    rw [List.map_cons, List.map_cons, List.filter_cons, List.filter_cons]
    cases within : State.atOrBelow scope e.1.scope <;>
      simp [ih fun x hx => listed x (List.mem_cons_of_mem _ hx), here]

/-- A member of the subtree lies within its root. -/
theorem subtree_atOrBelow {s : State} {scope x : ScopeOccurrenceId} (member : x ∈ s.subtree le scope) :
    State.atOrBelow scope x = true := by
  rcases (mem_subtree s le scope x).mp member with rfl | nested
  · simp [atOrBelow_def]
  · simp [atOrBelow_def, ((mem_nestedKeys s scope x).mp nested).2]

/-- The arrivals parked within `scope` that lie in its subtree are all the parked arrivals that do. -/
theorem parkedWithin_subtree (s : State) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) :
    (s.parkedWithin scope).filter ((s.subtree le scope).contains ·.occurrence.scope) =
      s.slots.parked.filter ((s.subtree le scope).contains ·.occurrence.scope) := by
  rw [parkedWithin_eq, List.filter_filter, parked_eq]
  refine List.filter_congr fun waiting _ => ?_
  cases member : (s.subtree le scope).contains waiting.occurrence.scope
  · simp
  · simp [subtree_atOrBelow (List.contains_iff_mem.mp member)]

/-- **The occurrences held within a scope occurrence, read by key range** (`State.heldWithin`), are the filter of all
held occurrences by the scope occurrence their keys lead with, whatever the state. -/
theorem heldWithin_eq (s : State) (scope : ScopeOccurrenceId) :
    s.heldWithin scope = (heldList s.slots.heldMap).filter (State.atOrBelow scope ·.occurrence.scope) := by
  rw [heldWithin_def, Range.rangeKeys_eq_filter _ (occurrenceWithin_interval scope), heldList_toList]
  suffices read : ∀ l : List (OccurrenceId × ScopeOccurrenceId), (∀ e ∈ l, e ∈ s.slots.heldMap.toList) →
      ((l.map (·.1)).filter (State.atOrBelow scope ·.scope)).filterMap (fun occurrence =>
        (s.slots.heldMap[occurrence]?).map fun held => ({ occurrence, scope := held } : Held)) =
      (l.map fun (occurrence, held) => ({ occurrence, scope := held } : Held)).filter
        (State.atOrBelow scope ·.occurrence.scope) from
    read _ fun _ h => h
  intro l
  induction l with
  | nil => intro _; rfl
  | cons e rest ih =>
    intro listed
    have here : s.slots.heldMap[e.1]? = some e.2 :=
      Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (listed e (List.mem_cons_self ..))
    rw [List.map_cons, List.map_cons, List.filter_cons, List.filter_cons]
    cases within : State.atOrBelow scope e.1.scope <;>
      simp [ih fun x hx => listed x (List.mem_cons_of_mem _ hx), here]

/-- The occurrences held within `scope` that lie in its subtree are all the held occurrences that do, for keyed held
occurrences (`HeldKeyed`): one in the subtree is keyed within `scope`. -/
theorem heldWithin_subtree {s : State} (keyed : HeldKeyed s.slots.heldMap) (le : Issue → Issue → Bool)
    (scope : ScopeOccurrenceId) :
    (s.heldWithin scope).filter ((s.subtree le scope).contains ·.scope) =
      s.slots.held.filter ((s.subtree le scope).contains ·.scope) := by
  rw [heldWithin_eq, List.filter_filter, held_eq]
  refine List.filter_congr fun held listed => ?_
  cases member : (s.subtree le scope).contains held.scope
  · simp
  · rw [← keyed _ _ (mem_heldList.mp listed)]
    simp [subtree_atOrBelow (List.contains_iff_mem.mp member)]

/-- The scope occurrences in `scope`'s subtree that a slot keeps alive, the parked arrivals and the held occurrences read
within `scope` by key range: those of all the slots' (`FeatureSlots.keptAlive`), for keyed held occurrences. -/
theorem keptAlive_subtree {s : State} (keyed : HeldKeyed s.slots.heldMap) (le : Issue → Issue → Bool)
    (scope : ScopeOccurrenceId) :
    ((s.parkedWithin scope).map (·.occurrence.scope) ++ (s.heldWithin scope).map (·.scope)).filter
        (s.subtree le scope).contains =
      s.slots.keptAlive.filter (s.subtree le scope).contains := by
  rw [keptAlive_eq, List.filter_append, List.filter_append]
  congr 1
  · rw [List.filter_map, List.filter_map, ← parked_eq]
    exact congrArg (List.map _) (parkedWithin_subtree s le scope)
  · rw [List.filter_map, List.filter_map, ← held_eq]
    exact congrArg (List.map _) (heldWithin_subtree keyed le scope)

/-- **The occurrences a clearing reads at a scope occurrence by key range** (`State.occurrencesAt`) are, under any
filter that selects only occurrences standing there, that filter of all occurrences. -/
theorem occurrencesAt_filter {s : State} (ready : RangeKeyed s) (scope : ScopeOccurrenceId) {p : Occurrence → Bool}
    (there : ∀ o, p o = true → o.scope = scope) : (s.occurrencesAt scope).filter p = s.occurrences.filter p := by
  rw [occurrencesAt_def, Range.rangeValues_eq_filter _ (occurrenceAt_interval scope),
    Range.filter_range_values (r := fun (k : OccurrenceId) => k.scope == scope) _ fun k o found selected => by
      simp [ready.occurrence_scope found, there o selected],
    occurrences_eq, occurrenceList_toList]

theorem occurrencesWithin_filter {s : State} (ready : RangeKeyed s) (scope : ScopeOccurrenceId) {p : Occurrence → Bool}
    (within : ∀ o, p o = true → State.atOrBelow scope o.scope = true) :
    (s.occurrencesWithin scope).filter p = s.occurrences.filter p := by
  rw [occurrencesWithin_def, Range.rangeValues_eq_filter _ (occurrenceWithin_interval scope),
    Range.filter_range_values (r := fun (k : OccurrenceId) => State.atOrBelow scope k.scope) _ fun k o found selected => by
      rw [ready.occurrence_scope found]; exact within o selected,
    occurrences_eq, occurrenceList_toList]

theorem itemsWithin_filter {s : State} (ready : RangeKeyed s) (scope : ScopeOccurrenceId) {p : OpenItem → Bool}
    (within : ∀ item, p item = true → State.atOrBelow scope item.scope = true) :
    (s.itemsWithin scope).filter p = (itemList s.openItems).filter p := by
  rw [itemsWithin_def, Range.rangeValues_eq_filter _ (itemWithin_interval scope),
    Range.filter_range_values (r := fun (k : ItemKey) => State.atOrBelow scope k.occurrence.scope) _ fun k item found selected => by
      rw [ready.item_scope found]; exact within item selected,
    itemList_toList]

theorem scopesBelow_filter {s : State} (keyed : ScopesKeyed s.scopeMap) (scope : ScopeOccurrenceId) {p : ScopeOccurrence → Bool}
    (beneath : ∀ entry, p entry = true → State.below scope.segments entry.id.segments = true) :
    (s.scopesBelow scope).filter p = s.scopes.filter p := by
  rw [scopesBelow_def, Range.rangeValues_eq_filter _ (RangeScopes.below_interval scope),
    Range.filter_range_values (r := fun (k : ScopeOccurrenceId) => State.below scope.segments k.segments) _ fun k entry found selected => by
      rw [← keyed k entry found]; exact beneath entry selected,
    scopes_eq, scopeList_toList]

/-- The entries `State.scopesBelow` reads are those keyed strictly below the scope occurrence, each under its own key. -/
theorem mem_scopesBelow {s : State} (keyed : ScopesKeyed s.scopeMap) (scope : ScopeOccurrenceId) {entry : ScopeOccurrence} :
    entry ∈ s.scopesBelow scope ↔ s.scopeMap[entry.id]? = some entry ∧ State.below scope.segments entry.id.segments = true := by
  rw [scopesBelow_def, Range.rangeValues_eq_filter _ (RangeScopes.below_interval scope)]
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨key, found⟩, ⟨member, inside⟩, rfl⟩
    have at_ := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member
    have named := keyed key found at_
    simp only at named inside
    subst named
    exact ⟨at_, inside⟩
  · rintro ⟨at_, inside⟩
    exact ⟨(entry.id, entry), ⟨Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr at_, inside⟩, rfl⟩

/-- The occurrences a clearing removes, read level by level as key ranges, are those the filter of all occurrences
selects. -/
theorem clearedOccurrences_eq {s : State} (ready : RangeKeyed s) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    s.clearedOccurrences le scope keep = (s.subtree le scope).reverse.flatMap fun current =>
      (s.occurrences.filter fun occurrence => occurrence.scope == current && !keep.contains occurrence.id).mergeSort
        fun a b => le a.position b.position := by
  rw [clearedOccurrences_def]
  congr 1
  funext current
  rw [occurrencesAt_filter ready current fun o selected => by
    simp only [Bool.and_eq_true, beq_iff_eq] at selected; exact selected.1]

/-- The open items a clearing closes, read as the key range within the scope occurrence, are those the filter of all
items selects. -/
theorem clearedItems_eq {s : State} (ready : RangeKeyed s) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    s.clearedItems scope keep = (itemList s.openItems).filter fun item =>
      (s.subtree le scope).contains item.scope && !keep.contains item.id.occurrence := by
  rw [clearedItems_def, insideHas_fun s le scope]
  exact itemsWithin_filter ready scope fun _ selected =>
    subtree_atOrBelow (List.contains_iff_mem.mp (Bool.and_eq_true _ _ ▸ selected).1)

/-- What a clearing removes, as a membership: the occurrences standing in its subtree that `keep` does not name. -/
theorem mem_clearedOccurrences_iff {s : State} (ready : RangeKeyed s) (scope : ScopeOccurrenceId) (keep : List OccurrenceId)
    (o : Occurrence) : o ∈ s.clearedOccurrences le scope keep ↔
      o ∈ s.occurrences ∧ o.scope ∈ s.subtree le scope ∧ o.id ∉ keep := by
  rw [clearedOccurrences_eq ready]
  simp only [List.mem_flatMap, List.mem_reverse, List.mem_mergeSort, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  constructor
  · rintro ⟨_, inside, member, placed⟩
    obtain ⟨rfl, outside⟩ := placed
    exact ⟨member, inside, outside⟩
  · rintro ⟨member, inside, outside⟩; exact ⟨_, inside, member, rfl, outside⟩

/-- **A clearing's cut of the occurrences by key** is the filter by scope occurrence it replaces. -/
theorem clearedOccurrences_cut_eq {s : State} (ready : RangeKeyed s) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.occurrenceMap.filter fun key _ => !((s.subtree le scope).reverse.flatMap fun current =>
        (s.occurrences.filter fun occurrence => occurrence.scope == current && !keep.contains occurrence.id).mergeSort
          fun a b => le a.position b.position).any (·.id == key)) =
      s.occurrenceMap.filter fun _ occurrence => !(s.subtree le scope).contains occurrence.scope || keep.contains occurrence.id := by
  rw [← clearedOccurrences_eq ready]
  refine Range.filter_congr_entries _ fun k o found => ?_
  have own : o.id = k := ready.occurrences k o found
  have member : o ∈ s.occurrences := by rw [occurrences_eq]; exact mem_occurrenceList.mpr ⟨k, found⟩
  have any : (s.clearedOccurrences le scope keep).any (·.id == k) = true ↔ o ∈ s.clearedOccurrences le scope keep := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨o', listed, same⟩
      have same : o'.id = k := by simpa using same
      have present := ((mem_clearedOccurrences_iff ready scope keep o').mp listed).1
      rw [occurrences_eq] at present member
      obtain rfl := OccurrencesKeyed.eq_of_id ready.occurrences present member (same.trans own.symm)
      exact listed
    · intro listed; exact ⟨o, listed, by simp [own]⟩
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', Bool.or_eq_true, List.contains_iff_mem]
  rw [← Bool.not_eq_true, any, mem_clearedOccurrences_iff ready]
  simp only [member, true_and, not_and, Decidable.not_not, List.contains_eq_mem,
    decide_eq_false_iff_not]
  constructor
  · intro h
    by_cases inside : o.scope ∈ s.subtree le scope
    · exact .inr (h inside)
    · exact .inl inside
  · rintro (outside | kept) inside
    · exact absurd inside outside
    · exact kept

/-- In a keyed item map, erasing the keys of the items a filter selects is that filter's complement. -/
theorem openItems_cut_eq {m : OpenItems} (keyed : KeyedBy m) (p : OpenItem → Bool) :
    (m.filter fun key _ => !((itemList m).filter p).any (·.id == key)) = m.filter fun _ item => !p item := by
  refine Range.filter_congr_entries _ fun k item found => ?_
  have own : item.id = k := keyed k item found
  have member : item ∈ itemList m := mem_itemList.mpr ⟨k, found⟩
  have any : ((itemList m).filter p).any (·.id == k) = p item := by
    rw [Bool.eq_iff_iff, List.any_eq_true]
    constructor
    · rintro ⟨other, listed, same⟩
      obtain ⟨present, selected⟩ := List.mem_filter.mp listed
      obtain rfl := keyed.eq_of_id present member (by simpa [own] using same)
      exact selected
    · intro selected; exact ⟨item, List.mem_filter.mpr ⟨member, selected⟩, by simp [own]⟩
  rw [any]

/-- **A clearing's cut of the open items by key** is the filter by scope occurrence it replaces. -/
theorem clearedItems_cut_eq {s : State} (ready : RangeKeyed s) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.openItems.filter fun key _ => !((itemList s.openItems).filter fun item =>
        (s.subtree le scope).contains item.scope && !keep.contains item.id.occurrence).any (·.id == key)) =
      s.openItems.filter fun _ item => !(s.subtree le scope).contains item.scope || keep.contains item.id.occurrence := by
  rw [openItems_cut_eq ready.items]
  congr 1; funext _ item
  cases (s.subtree le scope).contains item.scope <;> cases keep.contains item.id.occurrence <;> rfl

/-- What a clearing unmarks, its reads by key range read as the filters they replace. -/
theorem cleared_gone_eq {s : State} (ready : RangeKeyed s) (scope : ScopeOccurrenceId) (keep : List OccurrenceId)
    (taken : List ScopeOccurrenceId) (rest : List ScopeOccurrenceId) :
    taken ++ (s.clearedItems scope keep).flatMap OpenItem.busy ++
        ((s.occurrencesWithin scope).filter fun occurrence =>
          (s.subtree le scope).contains occurrence.scope && !keep.contains occurrence.id).flatMap Occurrence.busy ++
        ((s.scopesBelow scope).filter (((s.subtree le scope).filter (· != scope)).contains ·.id)).filterMap (·.parent) ++
        rest =
      taken ++ ((itemList s.openItems).filter fun item =>
            (s.subtree le scope).contains item.scope && !keep.contains item.id.occurrence).flatMap OpenItem.busy ++
        (s.occurrences.filter fun occurrence =>
          (s.subtree le scope).contains occurrence.scope && !keep.contains occurrence.id).flatMap Occurrence.busy ++
        (s.scopes.filter (((s.subtree le scope).filter (· != scope)).contains ·.id)).filterMap (·.parent) ++ rest := by
  rw [clearedItems_eq ready,
    occurrencesWithin_filter ready scope fun o selected =>
      subtree_atOrBelow (List.contains_iff_mem.mp (Bool.and_eq_true _ _ ▸ selected).1),
    scopesBelow_filter ready.scopes scope fun entry selected => by
      obtain ⟨member, other⟩ := List.mem_filter.mp (List.contains_iff_mem.mp selected)
      rcases (mem_subtree s le scope entry.id).mp member with same | nested
      · simp [same] at other
      · exact ((mem_nestedKeys s scope entry.id).mp nested).2]

/-- What a clearing reads of the open items and the scope occurrences, it reads alike in two states that agree on them. -/
theorem clearedItems_congr {s t : State} (items : t.openItems = s.openItems) (scopes : t.scopeMap = s.scopeMap)
    (scope : ScopeOccurrenceId) (keep : List OccurrenceId) : t.clearedItems scope keep = s.clearedItems scope keep := by
  simp only [clearedItems_def, itemsWithin_def, items, insideHas_def, scopes]

/-- A member of what lies inside lies within its root. -/
theorem inside_atOrBelow {s : State} {scope x : ScopeOccurrenceId} (member : x ∈ s.inside scope) :
    State.atOrBelow scope x = true := by
  rcases (mem_inside s scope x).mp member with rfl | nested
  · simp [atOrBelow_def]
  · simp [atOrBelow_def, ((mem_nestedKeys s scope x).mp nested).2]

/-- The open items inside a scope occurrence, read as the key range within it, are those the filter of all items
selects. -/
theorem itemsInside_eq {s : State} (ready : RangeKeyed s) (scope : ScopeOccurrenceId) :
    s.itemsInside scope = (itemList s.openItems).filter fun item => (s.inside scope).contains item.scope := by
  rw [itemsInside_def, insideHas_inside s scope]
  exact itemsWithin_filter ready scope fun _ selected => inside_atOrBelow (List.contains_iff_mem.mp selected)

/-- A key lies within whatever its parent's key lies within. -/
theorem atOrBelow_child {w p c : ScopeOccurrenceId} (up : c.parent? = some p) (within : State.atOrBelow w p = true) :
    State.atOrBelow w c = true := by
  obtain ⟨segment, segments⟩ := ScopeOccurrenceId.parent?_eq_some.mp up
  rw [atOrBelow_def] at within ⊢
  rw [segments, below_cons]
  simp only [Bool.or_eq_true, beq_iff_eq] at within ⊢
  rcases within with rfl | below
  · exact .inr (.inl rfl)
  · exact .inr (.inr below)

/-- A key other than `w` within `w` has a parent within `w`. -/
theorem atOrBelow_parent {w p c : ScopeOccurrenceId} (up : c.parent? = some p) (within : State.atOrBelow w c = true)
    (other : c ≠ w) : State.atOrBelow w p = true := by
  obtain ⟨segment, segments⟩ := ScopeOccurrenceId.parent?_eq_some.mp up
  rw [atOrBelow_def] at within ⊢
  rw [segments, below_cons] at within
  simp only [Bool.or_eq_true, beq_iff_eq] at within ⊢
  rcases within with same | parent | below
  · exact absurd same other
  · exact .inl (ScopeOccurrenceId.ext parent)
  · exact .inr below

end Kernel.Laws.State
