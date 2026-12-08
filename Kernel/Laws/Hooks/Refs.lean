module

public import Kernel.Laws.Hooks
public import Kernel.Laws.State
public import Kernel.Laws.State.RangeScopes
public import Kernel.Laws.Step.OfferOrder

/-! # Laws of the reference index's reads: they see what the former scan saw (DC21's F1)

Before `88e2bf65a` an addressed input found what its reference names by a pass over every occurrence
(`Step.occurrenceOf?`) and every open item (`Hooks.itemDetail?`); now it reads the occurrences the reference index holds
under the reference's public key (`Hooks.Ctx.refOccurrences`) and their items' key ranges (`State.ownItems`). These laws
state the former passes as readings (`ScanNames`, `ScanMatch`, `scanDetail?`) and prove the index's reads complete
against them in every well-formed state whose process instance names are committed (`NamesCommitted`), for a program
whose public naming `PublicNaming` states (every program's, by `Kernel.Laws.IL.Types`): every
occurrence the former pass accepted is one the reference may name (`refOccurrences_complete`), every item it accepted
is a candidate (`candidates_complete`), and so an input that addresses no item through the index addressed none
through the pass (`itemDetail?_none_scan`), and the index addresses an item exactly when the pass did
(`itemDetail?_isSome_scan`). Under a transitive order of units it picks the item the pass picked
(`itemDetail?_eq_scan`): the candidates are the open items of the occurrences the reference may name in key order
(`candidates_eq_filter`), and the opening order's stable sort commutes with that filter (`mergeSort_filter`). That an item's occurrence is no Multi-Instance body, which the index's key
(role `element`) needs, is `WellFormed`'s `ItemRoles`. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Hooks

open Kernel Kernel.Laws.State

/-- **Every process instance name the state holds is committed** (`InstanceName.named`), as `InstanceName.text` says
of a committed state: the former pass compared a name's identifier text, the index compares the name, and only a
pending name (`InstanceName.called`) has text without being `named` by it. A premise here: no `Laws.State.Committed`
clause states it yet. -/
def NamesCommitted (s : State) : Prop :=
  ∀ entry ∈ s.scopes, ∀ name, entry.calledInstance = some name → ∃ id, name = .named id

/-- **What these laws read of public naming** (`Program.publicNamed`): an identifier is among those its public
identifier may name, and those are distinct. `Laws.IL.mem_publicNamed_publicId` and `Laws.IL.publicNamed_nodup` prove
it of every program; a premise here, since only `Kernel.Laws.IL.Types` sees the naming's body and guard 15 holds that
module at its five direct importers, none of which this module reads. -/
def PublicNaming (program : Program) : Prop :=
  (∀ id, id ∈ program.publicNamed (program.publicId id)) ∧ ∀ id, (program.publicNamed id).Nodup

/-- Under committed names, a scope occurrence's process instance is the one its identifier text names. -/
theorem instanceOf_text {s : State} (named : NamesCommitted s) {scope : ScopeOccurrenceId} {id : String}
    (text : (s.instanceOf scope).text = id) : s.instanceOf scope = .named id := by
  have committed : ∃ id, s.instanceOf scope = .named id := by
    rw [instanceOf_root]
    cases found : s.scopeOf? (s.instanceRoot scope) with
    | none => exact ⟨_, rfl⟩
    | some entry =>
      cases called : entry.calledInstance with
      | none => exact ⟨s.instanceId, by simp only [Option.bind_some, called, Option.getD_none]⟩
      | some name =>
        obtain ⟨id, rfl⟩ := named entry (scopeOf?_some found).1 name called
        exact ⟨id, by simp only [Option.bind_some, called, Option.getD_some]⟩
  obtain ⟨other, same⟩ := committed
  rw [same, text_named] at text
  rw [same, text]

/-! ## The occurrences -/

/-- The occurrences a reference may name are those the reference index holds under the reference's public key for an
element its public identifier may name, each found by its identity. -/
theorem mem_refOccurrences_iff {ctx : Ctx} {state : State} {ref : OccurrenceRef} {occurrence : Occurrence} :
    occurrence ∈ ctx.refOccurrences state ref ↔ ∃ element ∈ ctx.program.publicNamed ref.element, ∃ id,
      state.refs[({ processInstanceId := .named ref.processInstanceId, element, activation := .committed ref.activation } :
        OccurrenceKey)]? = some id ∧ state.occurrence? id = some occurrence := by
  rw [refOccurrences_eq]
  simp only [List.mem_mergeSort, List.mem_filterMap, Option.bind_eq_some_iff]


/-- What the former pass over the occurrences accepted (`Step.occurrenceOf?` before `88e2bf65a`, its begun-or-held
clause aside, which both read alike): an occurrence of the state numbered under its element's counter, whose element's
public identifier, activation and process instance's identifier are the reference's. -/
def ScanNames (ctx : Ctx) (s : State) (ref : OccurrenceRef) (occurrence : Occurrence) : Prop :=
  occurrence ∈ s.occurrences ∧ occurrence.role = .element ∧ occurrence.activation = .committed ref.activation ∧
    ctx.program.publicId occurrence.element = ref.element ∧ (s.instanceOf occurrence.scope).text = ref.processInstanceId

/-- An occurrence under the reference's public key is one the reference may name: the index holds its identity under
its key (`RefsIndexed`), and its element is among those the public identifier may name. -/
theorem mem_refOccurrences_of_key {ctx : Ctx} {s : State} {ref : OccurrenceRef} (refs : RefsIndexed s)
    (naming : PublicNaming ctx.program)
    (keyed : OccurrencesKeyed s.occurrenceMap) {occurrence : Occurrence} (present : occurrence ∈ s.occurrences)
    (role : occurrence.role = .element) (activation : occurrence.activation = .committed ref.activation)
    (element : ctx.program.publicId occurrence.element = ref.element)
    (named : s.instanceOf occurrence.scope = .named ref.processInstanceId) :
    occurrence ∈ ctx.refOccurrences s ref := by
  have found := occurrence?_of_mem keyed present
  have stored : s.occurrenceMap[occurrence.id]? = some occurrence := by
    rw [occurrence?_def] at found
    obtain ⟨stored, -⟩ := Option.filter_eq_some_iff.mp found
    exact stored
  refine mem_refOccurrences_iff.mpr ⟨occurrence.element, ?_, occurrence.id, ?_, found⟩
  · rw [← element]; exact naming.1 _
  · refine (refs _ _).mpr ⟨occurrence, stored, ?_⟩
    simp only [key, named, activation, role]

/-- **The occurrences a reference may name hold every occurrence the former pass accepted** (`ScanNames`), in a
well-formed state whose names are committed. -/
theorem refOccurrences_complete {program : Program} {ctx : Ctx} {s : State} {ref : OccurrenceRef}
    (formed : WellFormed program s) (named : NamesCommitted s) (naming : PublicNaming ctx.program)
    {occurrence : Occurrence} (scanned : ScanNames ctx s ref occurrence) : occurrence ∈ ctx.refOccurrences s ref := by
  obtain ⟨present, role, named'⟩ := scanned
  obtain ⟨activation, element, text⟩ := named'
  refine mem_refOccurrences_of_key formed.refs naming formed.distinct.occurrencesKeyed present role activation element ?_
  exact instanceOf_text named text

/-! ## The items -/

/-- What the former pass over the open items accepted (`Hooks.itemDetail?` before `88e2bf65a`): an item whose element's
public identifier, occurrence's activation and process instance's identifier are the reference's. -/
def ScanMatch (ctx : Ctx) (s : State) (ref : OccurrenceRef) (item : OpenItem) : Bool :=
  ctx.program.publicId item.element == ref.element &&
    ((s.occurrence? item.id.occurrence).map (·.activation)) == some (.committed ref.activation) &&
    (s.instanceOf item.scope).text == ref.processInstanceId

/-- The former pass (`Hooks.itemDetail?` before `88e2bf65a`): the first open item, in the order the items opened, that
matches the reference and carries the detail, with that detail. -/
def scanDetail? {α : Type} (ctx : Ctx) (s : State) (ref : OccurrenceRef) (detail : WaitView → Option α) :
    Option (OpenItem × α) :=
  (itemsInOrder ctx.positionLe s.openItems).findSome? fun item =>
    if ScanMatch ctx s ref item then (detail item.kind.view).map (item, ·) else none

/-- An item key whose occurrence's key comes first comes first. -/
theorem itemKey_lt {a b : ItemKey} (lt : compare a.occurrence b.occurrence = .lt) : compare a b = .lt := by
  show compareLex (compareOn fun key : ItemKey => key.occurrence) _ a b = .lt
  simp only [compareLex, compareOn, lt, Ordering.lt_then]

/-- The open items are in strict key order, keyed by their keys. -/
theorem itemList_sorted {s : State} (keyed : KeyedBy s.openItems) :
    (itemList s.openItems).Pairwise fun a b => compare a.id b.id = .lt := by
  rw [itemList_def]
  refine List.pairwise_map.mpr ((Std.ExtTreeMap.ordered_keys_toList (t := s.openItems)).imp_of_mem fun {a b} am bm lt => ?_)
  rw [keyed _ _ (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp am),
    keyed _ _ (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp bm)]
  exact lt

/-- An occurrence's key range is the filter of the open items by occurrence, in key order. -/
theorem ownItems_eq_filter {s : State} (keyed : KeyedBy s.openItems) (id : OccurrenceId) :
    s.ownItems id = (itemList s.openItems).filter (·.id.occurrence == id) := by
  rw [ownItems_def, Range.rangeValues_eq_filter _ (RangeScopes.own_interval id .wait default), itemList_def, List.filter_map]
  congr 1
  refine List.filter_congr fun e member => ?_
  simp only [Function.comp_apply, keyed _ _ (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member)]

/-- **The candidates of an addressed item hold every item the former pass accepted** (`ScanMatch`), in a well-formed
state whose names are committed: the item's occurrence stands with its element and scope (`Owned.itemOccurrences`), is
no Multi-Instance body (`ItemRoles`), so stands under the reference's public key, and the item lies in its key range. -/
theorem candidates_complete {program : Program} {ctx : Ctx} {s : State} {ref : OccurrenceRef}
    (formed : WellFormed program s) (named : NamesCommitted s) (naming : PublicNaming ctx.program) {item : OpenItem}
    (member : item ∈ itemList s.openItems) (scanned : ScanMatch ctx s ref item = true) :
    item ∈ inOpenOrder ctx.positionLe ((ctx.refOccurrences s ref).flatMap (s.ownItems ·.id)) := by
  simp only [ScanMatch, Bool.and_eq_true, beq_iff_eq] at scanned
  obtain ⟨⟨element, activation⟩, text⟩ := scanned
  obtain ⟨occurrence, present, placed⟩ := formed.owned.itemOccurrences item member
  obtain ⟨same, elements, scopes⟩ := placed
  have found := occurrence?_of_mem formed.distinct.occurrencesKeyed present
  rw [← same, found, Option.map_some, Option.some.injEq] at activation
  have reached : occurrence ∈ ctx.refOccurrences s ref :=
    mem_refOccurrences_of_key formed.refs naming formed.distinct.occurrencesKeyed present
      (formed.itemRoles item member occurrence present same) activation (by rw [elements]; exact element)
      (by rw [scopes]; exact instanceOf_text named text)
  refine Laws.State.mem_inOpenOrder.mpr (List.mem_flatMap.mpr ⟨occurrence, reached, ?_⟩)
  rw [same, ownItems_eq_filter formed.distinct.items]
  exact List.mem_filter.mpr ⟨member, beq_self_eq_true _⟩

/-- **An input that addresses no item through the index addressed none through the former pass**, in a well-formed
state whose names are committed: every item the pass accepted is a candidate (`candidates_complete`), and every
candidate that matches lacks the detail. -/
theorem itemDetail?_none_scan {α : Type} {program : Program} {ctx : Ctx} {s : State} {ref : OccurrenceRef}
    {detail : WaitView → Option α} (formed : WellFormed program s) (named : NamesCommitted s)
    (naming : PublicNaming ctx.program) (none_ : itemDetail? ctx s ref detail = none) : scanDetail? ctx s ref detail = none := by
  rw [itemDetail?_eq] at none_
  unfold scanDetail?
  refine List.findSome?_eq_none_iff.mpr fun item inside => ?_
  have member : item ∈ itemList s.openItems := Laws.State.mem_itemsInOrder.mp inside
  cases scanned : ScanMatch ctx s ref item with
  | false => rfl
  | true =>
    have skipped := List.findSome?_eq_none_iff.mp none_ item (candidates_complete formed named naming member scanned)
    simp only [ScanMatch] at scanned
    simp only [scanned, ↓reduceIte] at skipped ⊢
    exact skipped

/-- **The index addresses an item exactly when the former pass did**, in a well-formed state whose names are committed:
the candidates are open items read by the same test (`itemDetail?_none_scan` the other way). -/
theorem itemDetail?_isSome_scan {α : Type} {program : Program} {ctx : Ctx} {s : State} {ref : OccurrenceRef}
    {detail : WaitView → Option α} (formed : WellFormed program s) (named : NamesCommitted s)
    (naming : PublicNaming ctx.program) : (itemDetail? ctx s ref detail).isSome = (scanDetail? ctx s ref detail).isSome := by
  cases found : itemDetail? ctx s ref detail with
  | none => rw [itemDetail?_none_scan formed named naming found]
  | some pair =>
    cases scanned : scanDetail? ctx s ref detail with
    | some _ => rfl
    | none =>
      exfalso
      rw [itemDetail?_eq] at found
      obtain ⟨item, inside, made⟩ := List.exists_of_findSome?_eq_some found
      unfold scanDetail? at scanned
      have skipped := List.findSome?_eq_none_iff.mp scanned item
        (Laws.State.mem_itemsInOrder.mpr (mem_ownItemsIn inside))
      simp only [ScanMatch] at skipped
      split at made
      · rename_i matched
        simp only [matched, ↓reduceIte] at skipped
        rw [skipped] at made
        cases made
      · cases made

/-! ## The choice -/

/-- **The occurrences a reference may name are in strict identity order**: sorted by identity, and distinct, since the
index holds one identity under each key (`RefsIndexed`) and the elements a public identifier may name are distinct
(`PublicNaming`). -/
theorem refOccurrences_sorted {ctx : Ctx} {s : State} {ref : OccurrenceRef} (refs : RefsIndexed s)
    (naming : PublicNaming ctx.program) :
    (ctx.refOccurrences s ref).Pairwise fun a b => compare a.id b.id = .lt := by
  rw [refOccurrences_eq]
  have ordered := List.pairwise_mergeSort (le := fun a b : Occurrence => compare a.id b.id != .gt)
    (fun a b c ab bc => by
      simp only [bne_iff_ne, ne_eq] at ab bc ⊢
      exact Ordering.isLE_iff_ne_gt.mp
        (Std.TransCmp.isLE_trans (cmp := compare) (Ordering.isLE_iff_ne_gt.mpr ab) (Ordering.isLE_iff_ne_gt.mpr bc)))
    (fun a b => by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]
      cases ab : compare a.id b.id
      · exact .inl (by simp)
      · exact .inl (by simp)
      · exact .inr (by rw [Std.OrientedCmp.eq_swap (cmp := compare), ab]; simp [Ordering.swap]))
    (((ctx.program.publicNamed ref.element).filterMap fun element =>
      (s.refs[({ processInstanceId := .named ref.processInstanceId, element, activation := .committed ref.activation } :
        OccurrenceKey)]?).bind s.occurrence?))
  have apart : ((ctx.program.publicNamed ref.element).filterMap fun element =>
      (s.refs[({ processInstanceId := .named ref.processInstanceId, element, activation := .committed ref.activation } :
        OccurrenceKey)]?).bind s.occurrence?).Pairwise fun a b => a.id ≠ b.id := by
    refine List.pairwise_filterMap.mpr ((naming.2 _).imp fun {e e'} differ => ?_)
    intro o found o' found' same
    obtain ⟨id, at_, read⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨id', at', read'⟩ := Option.bind_eq_some_iff.mp found'
    have ids : id = id' := (occurrence?_some read).2.symm.trans (same.trans (occurrence?_some read').2)
    subst ids
    obtain ⟨r, stored, keyR⟩ := (refs _ _).mp at_
    obtain ⟨r', stored', keyR'⟩ := (refs _ _).mp at'
    rw [stored] at stored'
    cases stored'
    exact differ (OccurrenceKey.mk.inj (keyR.symm.trans keyR')).2.1
  have distinct := ((List.mergeSort_perm _ (fun a b : Occurrence => compare a.id b.id != .gt)).pairwise_iff
    (R := fun a b : Occurrence => a.id ≠ b.id) (fun ne => Ne.symm ne)).mpr apart
  refine (ordered.and distinct).imp fun {a b} ⟨le, ne⟩ => ?_
  simp only [bne_iff_ne, ne_eq] at le
  cases ab : compare a.id b.id
  · rfl
  · exact absurd (Std.LawfulEqCmp.compare_eq_iff_eq.mp ab) ne
  · exact absurd ab le

/-- The items read off the occurrences a reference may name are the open items of those occurrences, in key order. -/
theorem candidates_eq_filter {ctx : Ctx} {s : State} {ref : OccurrenceRef} (refs : RefsIndexed s)
    (naming : PublicNaming ctx.program) (keyed : KeyedBy s.openItems) :
    (ctx.refOccurrences s ref).flatMap (s.ownItems ·.id) =
      (itemList s.openItems).filter fun item => (ctx.refOccurrences s ref).any (·.id == item.id.occurrence) := by
  have irrefl : ∀ a : OpenItem, ¬ compare a.id a.id = .lt := fun a => by simp [Std.ReflCmp.compare_self]
  have asymm : ∀ a b : OpenItem, compare a.id b.id = .lt → ¬ compare b.id a.id = .lt := fun a b ab ba => by
    rw [Std.OrientedCmp.eq_swap (cmp := compare), ab] at ba; cases ba
  refine Laws.Step.eq_of_sorted irrefl asymm ?_ ((itemList_sorted keyed).filter _) fun item => ?_
  · refine List.pairwise_flatMap.mpr ⟨fun o _ => ?_, (refOccurrences_sorted refs naming).imp fun {a b} lt x inX y inY => ?_⟩
    · rw [ownItems_eq_filter keyed]; exact (itemList_sorted keyed).filter _
    · rw [ownItems_eq_filter keyed, List.mem_filter, beq_iff_eq] at inX inY
      apply itemKey_lt
      rw [inX.2, inY.2]
      exact lt
  · simp only [List.mem_flatMap, ownItems_eq_filter keyed, List.mem_filter, beq_iff_eq, List.any_eq_true]
    constructor
    · rintro ⟨o, inside, member, named⟩
      exact ⟨member, o, inside, named.symm⟩
    · rintro ⟨member, o, inside, named⟩
      exact ⟨o, inside, member, named.symm⟩

/-- A stable sort commutes with a filter of a list in strict order, under a total preorder. -/
theorem mergeSort_filter {α : Type} {le : α → α → Bool} {r : α → α → Prop}
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a) (irrefl : ∀ a, ¬ r a a)
    (asymm : ∀ a b, r a b → ¬ r b a) {l : List α} (sorted : l.Pairwise r) (q : α → Bool) :
    (l.filter q).mergeSort le = (l.mergeSort le).filter q := by
  have refl : ∀ a, le a a = true := fun a => by simpa using total a a
  refine Laws.Step.eq_of_sorted (r := fun a b => le a b ∧ (le b a → r a b)) (fun a ⟨_, back⟩ => irrefl a (back (refl a)))
    (fun a b ⟨ab, ba⟩ ⟨ab', ba'⟩ => asymm a b (ba ab') (ba' ab)) (Laws.Step.mergeSort_lex trans total irrefl (sorted.filter q))
    ((Laws.Step.mergeSort_lex trans total irrefl sorted).filter q) fun a => ?_
  simp only [List.mem_mergeSort, List.mem_filter]

/-- A first match is unchanged by filtering out elements it would skip. -/
theorem findSome?_filter {α β : Type} (f : α → Option β) (q : α → Bool) {l : List α}
    (skipped : ∀ a ∈ l, q a = false → f a = none) : (l.filter q).findSome? f = l.findSome? f := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have rest' := ih fun x inside => skipped x (List.mem_cons_of_mem _ inside)
    cases kept : q a
    · rw [List.filter_cons_of_neg (by simp [kept]), rest', List.findSome?_cons, skipped a (List.mem_cons_self ..) kept]
    · rw [List.filter_cons_of_pos kept, List.findSome?_cons, List.findSome?_cons, rest']

/-- **The index picks the item the former pass picked** (DC21's F1 keeps the opening-order choice), in a well-formed
state whose names are committed, under a transitive order of units: the candidates are the open items of the
occurrences the reference may name in key order (`candidates_eq_filter`), a stable sort commutes with that filter
(`mergeSort_filter`), and every item the filter drops fails the former test (`candidates_complete`). -/
theorem itemDetail?_eq_scan {α : Type} {program : Program} {ctx : Ctx} {s : State} {ref : OccurrenceRef}
    (detail : WaitView → Option α) (formed : WellFormed program s) (named : NamesCommitted s)
    (naming : PublicNaming ctx.program) [Std.TransCmp ctx.issuerOrder] : itemDetail? ctx s ref detail = scanDetail? ctx s ref detail := by
  have trans : ∀ a b c : OpenItem, ctx.positionLe a.position b.position → ctx.positionLe b.position c.position →
      ctx.positionLe a.position c.position := fun _ _ _ ab bc => by
    rw [positionLe_eq] at ab bc ⊢; exact notAfter_trans ab bc
  have total : ∀ a b : OpenItem, (ctx.positionLe a.position b.position || ctx.positionLe b.position a.position) = true :=
    fun a b => by rw [positionLe_eq]; rcases notAfter_total (units := ctx.issuerOrder) a.position b.position with h | h <;> simp [h]
  have irrefl : ∀ a : OpenItem, ¬ compare a.id a.id = .lt := fun a => by simp [Std.ReflCmp.compare_self]
  have asymm : ∀ a b : OpenItem, compare a.id b.id = .lt → ¬ compare b.id a.id = .lt := fun a b ab ba => by
    rw [Std.OrientedCmp.eq_swap (cmp := compare), ab] at ba; cases ba
  rw [itemDetail?_eq, inOpenOrder_def, candidates_eq_filter formed.refs naming formed.distinct.items,
    mergeSort_filter trans total irrefl asymm (itemList_sorted formed.distinct.items), scanDetail?, itemsInOrder_def,
    inOpenOrder_def]
  refine findSome?_filter _ _ fun item inside dropped => ?_
  have member : item ∈ itemList s.openItems := List.mem_mergeSort.mp inside
  cases scanned : ScanMatch ctx s ref item with
  | false =>
    simp only [ScanMatch] at scanned
    simp only [scanned, Bool.false_eq_true, ↓reduceIte]
  | true =>
    have candidate := Laws.State.mem_inOpenOrder.mp (candidates_complete formed named naming member scanned)
    rw [candidates_eq_filter formed.refs naming formed.distinct.items, List.mem_filter, dropped] at candidate
    cases candidate.2

end Kernel.Laws.Hooks
