module

public import Kernel.Hooks
public import Kernel.Laws.State.Crossing
public import Kernel.Laws.IL.Reads
public import Kernel.Laws.State.Values
public import Kernel.Laws.State.Items
public import Kernel.Laws.State.Summarized
import Kernel.Laws.State.Tree
import Kernel.Laws.State
import all Kernel.Hooks

/-! # Laws of the hooks module

What `Kernel.Hooks`' shared helpers compute, for the proofs that need a helper's value rather than its name. This is the
one module that sees `Kernel.Hooks`' bodies ([module table](../../docs/kernel/ARCHITECTURE-SPEC.md#modules-and-build-shape));
a helper enters here when a proof first needs it. Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.Hooks

open Kernel

/-- `Ctx.positionLe` restated: `Issue.notAfter` under the context's order of units. -/
theorem positionLe_eq (ctx : Ctx) : ctx.positionLe = Issue.notAfter ctx.issuerOrder := by
  simp only [Ctx.positionLe]

/-- `Ctx.interruptInside` restated: the withdrawal, the clearing, the interruption mark and the handled Error. -/
theorem interruptInside_eq (ctx : Ctx) (scope : ScopeOccurrenceId) (keep : List OccurrenceId)
    (handled : Option InstanceFailure) (state : State) :
    ctx.interruptInside scope keep handled state =
      let cleared := (state.withdrawHost scope).clearInside ctx.positionLe scope keep
      let cleared := if ctx.interruptedEnds then cleared.interrupt scope else cleared
      if ctx.interruptionEndsInstance scope then cleared.handling handled else cleared := by
  unfold Ctx.interruptInside; rfl

/-- In a program with no mark no job stands for, an effect records the running input's issuer, whatever its
occurrence's key (`behind`, which `Feature.Work.asyncBefore` reads): under `orderInvariant` that is every admitted
program (`Laws.AdmissionRegistry.unmarked_of_admit`), so the issuer reads no run order (T53's twin). -/
theorem recordedIssuer_unmarked {ctx : Ctx} (unmarked : Laws.State.Unmarked ctx.program) (state : State)
    (key : OccurrenceKey) : ctx.recordedIssuer state (behind ctx.program key) = .ok ctx.issuer := by
  unfold Ctx.recordedIssuer
  split <;> simp_all [Laws.State.behind_unmarked unmarked, Laws.State.crossed_unmarked unmarked]

/-- An expression evaluated from `scope` reads the variables visible from it and the logical time. -/
theorem evalContext_eq (state : State) (program : Program) (scope : ScopeOccurrenceId) :
    state.evalContext program scope =
      { variables := state.visible program scope, nowMs := state.logicalTimeMs, bounds := program.options.bounds } := by
  simp only [State.evalContext]

/-- A held occurrence joins `FeatureSlots.held` (`State.putHeld`) and the micro-step's Ready list under its key; nothing
else changes. -/
theorem hold_eq (state : State) (occurrence : Occurrence) :
    state.hold occurrence =
      { state.putHeld occurrence with draft := { state.draft with ready := state.draft.ready ++ [state.keyOf occurrence] } } := by
  simp only [State.hold]

/-- PD2's Ready list grows in lockstep with `FeatureSlots.held`: holding an occurrence puts its held entry under its
key and appends, to the micro-step's Ready list, its key, and nothing else, so the Ready list a micro-step journals
(`Laws.Step.conclude_ok`), empty when it began (`Laws.Step.microStep_ready`), names exactly the occurrences that
micro-step holds. -/
theorem hold_ready (state : State) (occurrence : Occurrence) :
    (state.hold occurrence).slots.heldMap = state.slots.heldMap.insert occurrence.id { scope := occurrence.scope } ∧
      (state.hold occurrence).draft.ready = state.draft.ready ++ [state.keyOf occurrence] := by
  rw [hold_eq, Laws.State.putHeld_eq]
  exact ⟨rfl, rfl⟩

/-- **Multiplicity of the held occurrences** at their one writer (K5a): holding an occurrence that is not held adds one
held entry (`Laws.State.putHeld_size`). -/
theorem hold_size (state : State) (occurrence : Occurrence)
    (unheld : state.slots.heldMap[occurrence.id]? = none) :
    (state.hold occurrence).slots.heldMap.size = state.slots.heldMap.size + 1 := by
  rw [hold_eq]
  exact Laws.State.putHeld_size state occurrence (by rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, unheld]; rfl)

/-- An occurrence a reference may name is one the state finds by its identity (`Laws.State.occurrence?_some`). -/
theorem mem_refOccurrences {ctx : Ctx} {state : State} {ref : OccurrenceRef} {occurrence : Occurrence}
    (member : occurrence ∈ ctx.refOccurrences state ref) : ∃ id, state.occurrence? id = some occurrence := by
  unfold Ctx.refOccurrences at member
  obtain ⟨_, _, found⟩ := List.mem_filterMap.mp (List.mem_mergeSort.mp member)
  obtain ⟨id, _, read⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨id, read⟩

/-- The occurrences the reference `ref` may name: for each element its public identifier may name, the one the
reference index holds under the reference's public key, found by its identity, sorted by identity. -/
theorem refOccurrences_eq (ctx : Ctx) (state : State) (ref : OccurrenceRef) : ctx.refOccurrences state ref =
    ((ctx.program.publicNamed ref.element).filterMap fun element =>
      (state.refs[({ processInstanceId := .named ref.processInstanceId, element, activation := .committed ref.activation
                     role := ref.role } : OccurrenceKey)]?).bind state.occurrence?).mergeSort fun a b => compare a.id b.id != .gt := by
  unfold Ctx.refOccurrences; rfl

/-- An item of an occurrence's key range stands. -/
theorem mem_ownItems {state : State} {id : OccurrenceId} {item : OpenItem} (member : item ∈ state.ownItems id) :
    item ∈ itemList state.openItems := by
  rw [Laws.State.ownItems_def] at member
  obtain ⟨k, found⟩ := Laws.State.Range.mem_rangeValues member
  exact Laws.State.mem_itemList.mpr ⟨k, found⟩

/-- An item read off the items of some occurrences stands. -/
theorem mem_ownItemsIn {le : Issue → Issue → Bool} {state : State} {occurrences : List Occurrence} {item : OpenItem}
    (member : item ∈ inOpenOrder le (occurrences.flatMap (state.ownItems ·.id))) : item ∈ itemList state.openItems := by
  obtain ⟨occurrence, _, inside⟩ := List.mem_flatMap.mp (Laws.State.mem_inOpenOrder.mp member)
  exact mem_ownItems inside

/-- The item an input addresses is one of the state's open items, and its element, its occurrence's activation and
its instance are the ones the input's reference names. -/
theorem itemDetail?_some {α : Type} {ctx : Ctx} {state : State} {ref : OccurrenceRef} {detail : WaitView → Option α}
    {item : OpenItem} {value : α} (found : itemDetail? ctx state ref detail = some (item, value)) :
    item ∈ itemList state.openItems ∧ ctx.program.publicId item.element = ref.element ∧
      (state.occurrence? item.id.occurrence).map (·.activation) = some (.committed ref.activation) ∧
      (state.instanceOf item.scope).text = ref.processInstanceId ∧
      (state.occurrence? item.id.occurrence).map (·.role) = some ref.role := by
  unfold itemDetail? at found
  obtain ⟨candidate, member, made⟩ := List.exists_of_findSome?_eq_some found
  split at made
  · rename_i matches_
    obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp made
    obtain ⟨rfl, _⟩ := Prod.mk.inj same
    simp only [Bool.and_eq_true, beq_iff_eq] at matches_
    exact ⟨mem_ownItemsIn member, matches_.1.1.1, matches_.1.1.2, matches_.1.2,
      Laws.State.ActivationRole.any_sharesCounter_iff.mp matches_.2⟩
  · simp at made

/-- **The item an input addresses opened first** among the items of the occurrences its reference may name that match
the reference and carry the detail: every item before it in their opening order (`inOpenOrder`) that matches lacks the
detail. Reading those items by key range instead of all open items keeps the choice the opening order makes. -/
theorem itemDetail?_first {α : Type} {ctx : Ctx} {state : State} {ref : OccurrenceRef} {detail : WaitView → Option α}
    {item : OpenItem} {value : α} (found : itemDetail? ctx state ref detail = some (item, value)) :
    ∃ earlier later, inOpenOrder ctx.positionLe ((ctx.refOccurrences state ref).flatMap (state.ownItems ·.id)) =
        earlier ++ item :: later ∧
      ∀ other ∈ earlier, ctx.program.publicId other.element = ref.element →
        (state.occurrence? other.id.occurrence).map (·.activation) = some (.committed ref.activation) →
        (state.instanceOf other.scope).text = ref.processInstanceId →
        (state.occurrence? other.id.occurrence).map (·.role) = some ref.role → detail other.kind.view = none := by
  unfold itemDetail? at found
  obtain ⟨earlier, first, later, chosen⟩ := List.findSome?_eq_some_iff.mp found
  obtain ⟨split, picked, before⟩ := chosen
  have same : first = item := by
    split at picked
    · obtain ⟨_, _, pair⟩ := Option.map_eq_some_iff.mp picked
      exact (Prod.mk.inj pair).1
    · cases picked
  refine ⟨earlier, later, same ▸ split, fun other inside element activation named role => ?_⟩
  have skipped := before other inside
  simp only [element, activation, named, Laws.State.ActivationRole.any_sharesCounter_iff.mpr role, beq_self_eq_true,
    Bool.and_self, ↓reduceIte, Option.map_eq_none_iff] at skipped
  exact skipped

/-- `itemDetail?` is the first match among the items of the occurrences the reference may name, in their opening order:
the reading `Kernel.Laws.Hooks.Refs` compares with the former pass over every open item. -/
theorem itemDetail?_eq {α : Type} (ctx : Ctx) (state : State) (ref : OccurrenceRef) (detail : WaitView → Option α) :
    itemDetail? ctx state ref detail =
      (inOpenOrder ctx.positionLe ((ctx.refOccurrences state ref).flatMap (state.ownItems ·.id))).findSome? fun item =>
        if ctx.program.publicId item.element == ref.element &&
            ((state.occurrence? item.id.occurrence).map (·.activation)) == some (.committed ref.activation) &&
            (state.instanceOf item.scope).text == ref.processInstanceId &&
            (state.occurrence? item.id.occurrence).any (·.role.sharesCounter ref.role)
        then (detail item.kind.view).map (item, ·) else none := by
  unfold itemDetail?; rfl

theorem itemDetail?_mem {α : Type} {ctx : Ctx} {state : State} {occurrence : OccurrenceRef}
    {detail : WaitView → Option α} {item : OpenItem} {value : α}
    (found : itemDetail? ctx state occurrence detail = some (item, value)) : item ∈ itemList state.openItems :=
  (itemDetail?_some found).1

theorem item?_mem {α : Type} {ctx : Ctx} {state : State} {occurrence : OccurrenceRef} {detail : WaitView → Option α}
    {item : OpenItem} (found : item? ctx state occurrence detail = some item) : item ∈ itemList state.openItems := by
  unfold item? at found
  obtain ⟨⟨_, value⟩, made, same⟩ := Option.map_eq_some_iff.mp found
  cases same
  exact itemDetail?_mem made

/-- An item one of two lookups finds is open. -/
theorem item?_orElse_mem {α β : Type} {ctx : Ctx} {state : State} {occurrence : OccurrenceRef}
    {first : WaitView → Option α} {second : WaitView → Option β} {item : OpenItem}
    (found : (item? ctx state occurrence first <|> item? ctx state occurrence second) = some item) :
    item ∈ itemList state.openItems := by
  cases taken : item? ctx state occurrence first with
  | some found' =>
    rw [taken] at found
    cases found
    exact item?_mem taken
  | none =>
    rw [taken] at found
    exact item?_mem found

/-- The start `chooseStart` picks is one of the fired starts. -/
theorem chooseStart_mem {named : Option ElementId} {fired : List ElementId} {start : ElementId}
    (chosen : chooseStart named fired = .ok start) : start ∈ fired := by
  unfold chooseStart at chosen
  split at chosen
  · split at chosen
    · rename_i listed
      cases chosen
      simpa using listed
    · cases chosen
  · cases chosen
    exact List.mem_singleton_self _
  · cases chosen
  · cases chosen

/-- The item an input addresses has the detail it was looked up by. -/
theorem itemDetail?_view {α : Type} {ctx : Ctx} {state : State} {occurrence : OccurrenceRef}
    {detail : WaitView → Option α} {item : OpenItem} {value : α}
    (found : itemDetail? ctx state occurrence detail = some (item, value)) : detail item.kind.view = some value := by
  unfold itemDetail? at found
  obtain ⟨candidate, _, made⟩ := List.exists_of_findSome?_eq_some found
  split at made
  · obtain ⟨_, same, pair⟩ := Option.map_eq_some_iff.mp made
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    exact same
  · simp at made

theorem item?_view {α : Type} {ctx : Ctx} {state : State} {occurrence : OccurrenceRef} {detail : WaitView → Option α}
    {item : OpenItem} (found : item? ctx state occurrence detail = some item) : (detail item.kind.view).isSome = true := by
  unfold item? at found
  obtain ⟨⟨_, value⟩, made, same⟩ := Option.map_eq_some_iff.mp found
  cases same
  simp [itemDetail?_view made]

/-- A delivery's frame write (`Ctx.frameWrite`) leaves the state as it was, for no values, or queues one write. -/
theorem frameWrite_ok {ctx : Ctx} {owner : OccurrenceId} {values : List (String × Value)} {state after : State}
    (ran : ctx.frameWrite owner values state = .ok after) :
    after = state ∨ ∃ frame writer, after = state.signal (.write frame values writer) := by
  unfold Ctx.frameWrite at ran
  split at ran
  · exact .inl (Except.ok.inj ran).symm
  · simp only [bind, Except.bind] at ran
    split at ran
    · cases ran
    · exact .inr ⟨_, _, (Except.ok.inj ran).symm⟩

/-- The frame a delivery's local values land in (`Ctx.deliveryFrame`) stands. -/
theorem deliveryFrame_stands {ctx : Ctx} {owner : OccurrenceId} {state : State} {frame : ScopeOccurrenceId}
    (found : ctx.deliveryFrame owner state = .ok frame) : ∃ entry ∈ state.scopes, entry.id = frame := by
  unfold Ctx.deliveryFrame at found
  split at found
  · cases found
  · split at found
    · cases found
      exact Laws.State.localScope?_stands ‹_›
    · cases found

/-- A delivery's frame write keeps an invariant every queued write keeps, and the open items. -/
theorem frameWrite_keeps {inv : State → Prop}
    (write : ∀ state scope writes writer, inv state → inv (state.signal (.write scope writes writer))) {ctx : Ctx}
    {owner : OccurrenceId} {values : List (String × Value)} {state after : State} (holds : inv state)
    (ran : ctx.frameWrite owner values state = .ok after) : inv after ∧ after.openItems = state.openItems := by
  rcases frameWrite_ok ran with rfl | ⟨_, _, rfl⟩
  · exact ⟨holds, rfl⟩
  · exact ⟨write _ _ _ _ holds, by rw [State.signal_eq]⟩

/-- How a boundary fires (`Boundary.fire`): an interrupting one cancels its host first, if it names one; then the
reservation completes, or a fresh occurrence occurs. -/
theorem fire_eq (boundary : Boundary) (host reserved : Option OccurrenceId) (scope : ScopeOccurrenceId)
    (writes : List (String × Value)) (offers : List WriteEvent) (state : State) :
    boundary.fire host reserved scope writes offers state =
      (if boundary.interrupting then host.elim state (state.signal <| .cancel ·) else state).signal
        (reserved.elim (.occur boundary.id scope (.flows boundary.outgoing) writes .outward offers)
          (.complete · (.flows boundary.outgoing) (.values writes) .outward)) := by
  unfold Boundary.fire
  cases boundary.interrupting <;> cases host <;> cases reserved <;> rfl

/-- No item is found where no item detail is. -/
theorem item?_none {α : Type} {ctx : Ctx} {state : State} {occurrence : OccurrenceRef} {detail : WaitView → Option α}
    (none_ : itemDetail? ctx state occurrence detail = none) : item? ctx state occurrence detail = none := by
  simp [item?, none_]

/-- A List's members are its items and a String List's are its texts as Strings, in order. -/
theorem collectionItems_lists {value : Value} {outputs : List Value}
    (lists : value = .list outputs ∨ ∃ texts, value = .stringList texts ∧ texts.map .string = outputs) :
    collectionItems value = some outputs := by
  rcases lists with rfl | ⟨texts, rfl, rfl⟩ <;> rfl

/-! ## Failed mapping sources

What `Ctx.evaluateMappings` computes, against `Kernel.Laws.Data.Values`' statement of a failed mapping source. -/

/-- `lastWrites` restated: the keyed bindings, in name order. -/
theorem lastWrites_eq (bindings : List (String × Value)) :
    lastWrites bindings = (keyed bindings).mergeSort fun left right => decide (left.1 ≤ right.1) := by
  simp only [lastWrites]

/-- One mapping whose source, an expression or a structured value, fails to evaluate with `code` reads by its
dialect: a Data Association's leaves the set unavailable, an input or output parameter's rolls back with the code
(CIB-EXT-0024, a structured value's failing leaf included, CIB-EXT-0063), and a Call variable's binds its target to
null. -/
theorem evaluateMappings_failed {ctx : Ctx} {context : EvalContext} {mapping : Mapping} {code : String}
    (unresolved : ctx.evaluateSource context mapping.source = .failure code) :
    ctx.evaluateMappings context [mapping] = match mapping.dialect with
      | .dataAssociation => .ok none
      | .ioParameter => .error (.rolledBack code)
      | .callVariable => .ok (some (lastWrites [(mapping.target, .null .untyped)])) := by
  unfold Ctx.evaluateMappings Ctx.evaluateMappingsWith
  simp only [List.foldlM_cons, List.foldlM_nil, unresolved]
  cases mapping.dialect <;> rfl

/-- An expression source evaluates by the profile's evaluator, so `evaluateMappings_failed` reads a failing expression
as before structured sources were carried. -/
theorem evaluateSource_expression {ctx : Ctx} {context : EvalContext} {body : Expression} :
    ctx.evaluateSource context (.expression body) = ctx.evaluate context body := by
  unfold Ctx.evaluateSource; rfl

/-- A structured source evaluates by `Ctx.construct`. -/
theorem evaluateSource_structured {ctx : Ctx} {context : EvalContext} {nodes : List ParameterNode} :
    ctx.evaluateSource context (.structured nodes) = ctx.construct context nodes := by
  unfold Ctx.evaluateSource; rfl

/-- The bindings an evaluation that ends available makes are the last writes of what its mappings bound. -/
theorem evaluateMappings_some {ctx : Ctx} {context : EvalContext} {mappings : List Mapping}
    {bindings : List (String × Value)} (evaluated : ctx.evaluateMappings context mappings = .ok (some bindings)) :
    ∃ made, bindings = lastWrites made := by
  unfold Ctx.evaluateMappings Ctx.evaluateMappingsWith at evaluated
  simp only [bind, Except.bind] at evaluated
  split at evaluated
  · cases evaluated
  · rename_i result _
    simp only [pure, Except.pure, Except.ok.injEq] at evaluated
    split at evaluated
    · exact ⟨result.1, (Option.some.inj evaluated).symm⟩
    · cases evaluated

/-- `Ctx.spliceCopies`' step, named so its fold can be reasoned over. -/
private def spliceStep (ctx : Ctx) (context : EvalContext) (all : Bool → List (String × Value)) :
    List (String × Value) × Bool → VariableCopy → Except Failure (List (String × Value) × Bool) :=
  fun (made, available) entry =>
    match entry with
    | .copy mapping => do
      match ← ctx.evaluateMappings context [mapping] with
      | some bindings => .ok (made ++ bindings, available)
      | none => .ok (made, false)
    | .allVariables scopeLocal => .ok (made ++ (all scopeLocal).reverse, available)

/-- `Ctx.evaluateMappingsWith`'s step where every mapping reads `context`. -/
private def mappingStep (ctx : Ctx) (context : EvalContext) :
    List (String × Value) × Bool → Mapping → Except Failure (List (String × Value) × Bool) :=
  fun (made, available) mapping =>
    match ctx.evaluateSource ((fun _ => context) made) mapping.source with
    | .value value => .ok (made ++ [(mapping.target, value)], available)
    | .unsupported code => .error (.unsupported code)
    | .request request => .error (.request request)
    | .failure code =>
      match mapping.dialect with
      | .dataAssociation => .ok (made, false)
      | .ioParameter => .error (.rolledBack code)
      | .callVariable => .ok (made ++ [(mapping.target, .null .untyped)], available)

/-- Over one context, a copy list's fold and its value copies' fold fail alike and end equally available: a
`variables="all"` entry is always available, and a value copy is evaluated as its mapping is. -/
private theorem splice_available (ctx : Ctx) (context : EvalContext) (all : Bool → List (String × Value)) :
    ∀ (copies : List VariableCopy) (made made' : List (String × Value)) (available : Bool),
      Prod.snd <$> copies.foldlM (spliceStep ctx context all) (made, available) =
        Prod.snd <$> (copiedMappings copies).foldlM (mappingStep ctx context) (made', available) := by
  intro copies
  induction copies with
  | nil => intro _ _ _; rw [Laws.IL.copiedMappings_nil]; rfl
  | cons head rest ih =>
    intro made made' available
    cases head with
    | allVariables scopeLocal =>
      rw [List.foldlM_cons, Laws.IL.copiedMappings_cons_all]
      exact ih _ _ _
    | copy mapping =>
      rw [List.foldlM_cons, Laws.IL.copiedMappings_cons_copy, List.foldlM_cons]
      simp only [spliceStep, mappingStep, Ctx.evaluateMappings, Ctx.evaluateMappingsWith, List.foldlM_cons,
        List.foldlM_nil]
      cases source : ctx.evaluateSource context mapping.source with
      | value value => simp only [bind, Except.bind, pure, Except.pure]; exact ih _ _ _
      | unsupported code => rfl
      | request request => rfl
      | failure code =>
        cases dialect : mapping.dialect with
        | dataAssociation => simp only [bind, Except.bind, pure, Except.pure]; exact ih _ _ _
        | ioParameter => rfl
        | callVariable => simp only [bind, Except.bind, pure, Except.pure]; exact ih _ _ _

/-- **A copy list whose value copies are available is available** (`Ctx.spliceCopies`): evaluated in one context, it
ends unavailable only where its copied mappings do (`Ctx.evaluateMappings` over `copiedMappings`), since a
`variables="all"` entry is always available. -/
theorem spliceCopies_none {ctx : Ctx} {context : EvalContext} {all : Bool → List (String × Value)}
    {copies : List VariableCopy} (unavailable : ctx.spliceCopies context all copies = .ok none) :
    ctx.evaluateMappings context (copiedMappings copies) = .ok none := by
  have spliced : ctx.spliceCopies context all copies = copies.foldlM (spliceStep ctx context all) ([], true) >>=
      fun (made, available) => pure (if available then some (lastWrites made) else none) := rfl
  have evaluated : ctx.evaluateMappings context (copiedMappings copies) =
      (copiedMappings copies).foldlM (mappingStep ctx context) ([], true) >>=
        fun (made, available) => pure (if available then some (lastWrites made) else none) := rfl
  have same := splice_available ctx context all copies [] [] true
  rw [spliced] at unavailable
  rw [evaluated]
  cases folded : copies.foldlM (spliceStep ctx context all) ([], true) with
  | error _ => rw [folded] at unavailable; cases unavailable
  | ok pair =>
    obtain ⟨made, available⟩ := pair
    rw [folded] at unavailable same
    cases available
    · cases mapped : (copiedMappings copies).foldlM (mappingStep ctx context) ([], true) with
      | error _ => rw [mapped] at same; cases same
      | ok pair' =>
        rw [mapped] at same
        obtain ⟨made', available'⟩ := pair'
        cases (Except.ok.inj same : false = available')
        rfl
    · cases unavailable

/-- An element runs as an instance only in a scope occurrence of its own: the first one of its identifier. -/
theorem runsAsInstance_entry {ctx : Ctx} {state : State} {element : ElementId} {scope : ScopeOccurrenceId}
    (runs : ctx.runsAsInstance state element scope = true) :
    ∃ entry, state.scopeOf? scope = some entry ∧ entry.element = some element := by
  unfold Ctx.runsAsInstance at runs
  have found := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp runs).1
  cases entry : state.scopeOf? scope with
  | none => simp [entry] at found
  | some entry' =>
    exact ⟨entry', rfl, by simpa [entry] using found⟩

/-! ## The size of a pending name

`Ctx.nameFits` decides from the `State.numberCeiling` numbering when its identifier fits: a counted issue is one of
the closure's (`provisional_le_ceiling`), and an identifier takes no fewer bytes when a number grows
(`textWith_size_mono`), so the exact identifier then fits too (`nameFits_eq`). -/

private theorem foldl_le_length {α : Type} (f : Nat → α → Nat) (step : ∀ count entry, f count entry ≤ count + 1) :
    ∀ (entries : List α) (init : Nat), entries.foldl f init ≤ init + entries.length
  | [], init => by simp
  | entry :: rest, init => by
    have later := foldl_le_length f step rest (f init entry)
    have first := step init entry
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- `Ctx.provisional` numbers no activation above `State.numberCeiling`: it counts issues of the closure, at most all. -/
theorem provisional_le_ceiling (ctx : Ctx) (state : State) (activation : Issue) :
    ctx.provisional state activation ≤ state.numberCeiling activation := by
  cases activation with
  | committed ordinal => simp only [Ctx.provisional, State.numberCeiling, State.pendingNumber, Nat.le_refl]
  | fresh unit index =>
    simp only [Ctx.provisional, State.numberCeiling, State.pendingNumber]
    split
    · apply Nat.add_le_add_left
      rw [Std.ExtTreeMap.foldl_eq_foldl_toList, ← Std.ExtTreeMap.length_toList]
      refine Nat.le_trans (foldl_le_length _ (fun count entry => ?_) _ 0) (by omega)
      split <;> omega
    all_goals exact Nat.le_refl _

/-- A number's decimal spelling takes one UTF-8 byte per digit. -/
theorem toString_nat_size (value : Nat) : (toString value).utf8ByteSize = (Nat.toDigits 10 value).length := by
  rw [Data.toString_nat_bytes, Data.digitBytes, Data.digitsWithin_eq (Nat.le_refl _)]
  simp

/-- A larger number has no fewer decimal digits. -/
theorem digits_mono {low high : Nat} (le : low ≤ high) :
    (Nat.toDigits 10 low).length ≤ (Nat.toDigits 10 high).length :=
  (Nat.length_toDigits_le_iff (by decide +kernel) Nat.length_toDigits_pos).mpr
    (Nat.lt_of_le_of_lt le ((Nat.length_toDigits_le_iff (by decide +kernel) Nat.length_toDigits_pos).mp (Nat.le_refl _)))

/-- A called identifier's bytes: its literal `call:` and four separators, then each part after its byte length. -/
theorem calledInstanceId_size (caller : String) (call : ElementId) (activation : Nat) :
    (State.calledInstanceId caller call activation).utf8ByteSize =
      9 + (Nat.toDigits 10 caller.utf8ByteSize).length + caller.utf8ByteSize +
        (Nat.toDigits 10 call.value.utf8ByteSize).length + call.value.utf8ByteSize + (Nat.toDigits 10 activation).length := by
  rw [Laws.State.calledInstanceId_eq]
  simp only [String.utf8ByteSize_append, toString_nat_size, show "call:".utf8ByteSize = 5 by decide +kernel,
    show ":".utf8ByteSize = 1 by decide +kernel, show ∀ text : String, toString text = text from fun _ => rfl]
  omega

/-- An identifier takes no fewer bytes when every pending activation's number grows. -/
theorem textWith_size_mono {low high : Issue → Nat} (le : ∀ activation, low activation ≤ high activation) :
    ∀ name : InstanceName, (name.textWith low).utf8ByteSize ≤ (name.textWith high).utf8ByteSize
  | .named id => by simp only [Laws.State.textWith_named, Nat.le_refl]
  | .called caller call activation => by
    have inner := textWith_size_mono le caller
    rw [Laws.State.textWith_called, Laws.State.textWith_called, calledInstanceId_size, calledInstanceId_size]
    have prefixed := digits_mono inner
    have numbered := digits_mono (le activation)
    omega

/-- **Where a name's numbers are not yet the commit's, `Ctx.nameFits` refuses none.** -/
theorem nameFits_open {ctx : Ctx} (open_ : ctx.numbersExact = false) (state : State) (name : InstanceName) (bound : Nat) :
    ctx.nameFits state name bound = true := by
  simp only [Ctx.nameFits, open_, Bool.not_false, Bool.true_or]

/-- **Where its numbers are the commit's, `Ctx.nameFits` is the exact measure**: whether the identifier `Ctx.nameText` gives
takes at most `bound` bytes. -/
theorem nameFits_eq {ctx : Ctx} (exact_ : ctx.numbersExact = true) (state : State) (name : InstanceName) (bound : Nat) :
    ctx.nameFits state name bound = decide ((ctx.nameText state name).utf8ByteSize ≤ bound) := by
  have le := textWith_size_mono (provisional_le_ceiling ctx state) name
  simp only [Ctx.nameFits, Ctx.nameText, exact_, Bool.not_true, Bool.false_or] at le ⊢
  by_cases fits : (name.textWith state.numberCeiling).utf8ByteSize ≤ bound
  · simp [fits, Nat.le_trans le fits]
  · simp [fits]

/-! ## An evaluation reads only the names its text declares -/

open Kernel.Laws.IL (SameAt)

theorem foldlM_congr {α β ε : Type} {f g : β → α → Except ε β} {members : List α}
    (same : ∀ member ∈ members, ∀ made, f made member = g made member) (init : β) :
    members.foldlM f init = members.foldlM g init := by
  induction members generalizing init with
  | nil => rfl
  | cons head tail ih =>
    rw [List.foldlM_cons, List.foldlM_cons, same head (.head _)]
    exact bind_congr fun made => ih (fun member inside => same member (.tail _ inside)) made

/-- Two steps that agree on every member of a list map it alike. -/
theorem mapM_members {α β ε : Type} {step other : α → Except ε β} {members : List α}
    (same : ∀ member ∈ members, step member = other member) : members.mapM step = members.mapM other := by
  induction members with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.mapM_cons, same head (List.mem_cons_self ..), ih fun member inside => same member (List.mem_cons_of_mem _ inside)]

/-- The context's evaluator and constructor depend on no name but those a text declares. -/
structure Declared (ctx : Ctx) : Prop where
  expression : ∀ {context : EvalContext} {variables : List (String × Value)} {expression : Expression},
    SameAt (expressionReads expression) context.variables variables →
      ctx.evaluate { context with variables } expression = ctx.evaluate context expression
  construct : ∀ {context : EvalContext} {variables : List (String × Value)} {nodes : List ParameterNode},
    SameAt (sourceReads (.structured nodes)) context.variables variables →
      ctx.construct { context with variables } nodes = ctx.construct context nodes

variable {ctx : Ctx} {context : EvalContext} {variables : List (String × Value)}

theorem evaluateSource_reads (declared : Declared ctx) {source : MappingSource}
    (same : SameAt (sourceReads source) context.variables variables) :
    ctx.evaluateSource { context with variables } source = ctx.evaluateSource context source := by
  cases source with
  | expression body => exact declared.expression same.source
  | structured nodes => exact declared.construct same

/-- **A mapping list evaluated in one context reads only `mappingReads`.** -/
theorem evaluateMappings_reads (declared : Declared ctx) {mappings : List Mapping}
    (same : SameAt (mappingReads mappings) context.variables variables) :
    ctx.evaluateMappings { context with variables } mappings = ctx.evaluateMappings context mappings := by
  have each : ∀ mapping ∈ mappings, ctx.evaluateSource { context with variables } mapping.source =
      ctx.evaluateSource context mapping.source := fun _ inside => evaluateSource_reads declared (same.mapping inside)
  simp only [Ctx.evaluateMappings, Ctx.evaluateMappingsWith]
  rw [foldlM_congr fun mapping inside made => by rw [each mapping inside]]

/-- **A copy list reads only `copyReads`**, the visible variables a `variables="all"` entry copies whole among them. -/
theorem spliceCopies_reads (declared : Declared ctx) {copies : List VariableCopy}
    (same : SameAt (copyReads copies) context.variables variables) :
    ctx.spliceCopies { context with variables } (fun _ => variables) copies =
      ctx.spliceCopies context (fun _ => context.variables) copies := by
  simp only [Ctx.spliceCopies]
  rw [foldlM_congr fun copy inside made => ?_]
  cases copy with
  | copy mapping =>
    have part := Laws.IL.copied_part same (part := [.copy mapping]) fun _ held => by
      rw [List.mem_singleton.mp held]; exact inside
    rw [Laws.IL.copiedMappings_copy] at part
    have read := evaluateMappings_reads declared part
    simp only [read]
  | allVariables scopeLocal => rw [Laws.IL.copied_whole same inside]

theorem requireMappings_nil {ctx : Ctx} {context : EvalContext} : ctx.requireMappings context [] = .ok (lastWrites []) := by rfl

theorem requireMappings_reads (declared : Declared ctx) {mappings : List Mapping}
    (same : SameAt (mappingReads mappings) context.variables variables) :
    ctx.requireMappings { context with variables } mappings = ctx.requireMappings context mappings := by
  have evaluated := evaluateMappings_reads declared same
  simp only [Ctx.evaluateMappings] at evaluated
  simp only [Ctx.requireMappings, Ctx.requireMappingsWith, evaluated]

/-- **A job's priority reads only its source's names** (R-43). -/
theorem jobPriority_reads (declared : Declared ctx) {source : Option ValueSource}
    (same : SameAt (valuesRead source.toList) context.variables variables) :
    jobPriority ctx { context with variables } source = jobPriority ctx context source := by
  cases found : source with
  | none => rfl
  | some value =>
    cases value with
    | literal => rfl
    | expression body =>
      have read : SameAt (valueReads (.expression body)) context.variables variables :=
        Laws.IL.valuesRead_member same (by simp [found])
      simp only [jobPriority, declared.expression read.computed]

/-- **A business key reads only its expression's names.** -/
theorem evaluateBusinessKey_reads (declared : Declared ctx) {code : String} {key : Option Expression}
    (same : ∀ expression, key = some expression → SameAt (expressionReads expression) context.variables variables) :
    ctx.evaluateBusinessKey { context with variables } code key = ctx.evaluateBusinessKey context code key := by
  cases key with
  | none => rfl
  | some expression => simp only [Ctx.evaluateBusinessKey, declared.expression (same expression rfl)]

/-- **A timeout listener's Timer has no retry cycle** (`DefaultJobRetryCmd.java:47-53`), whatever its User Task carries. -/
theorem retryCycleOf_timeout {ctx : Ctx} {state : State} {item : OpenItem} {task : OccurrenceId} {listener : String}
    (site : item.site = .timeout task listener) : retryCycleOf ctx state item = .ok none := by
  unfold retryCycleOf
  rw [site, Laws.State.retryCycle_timeout]
  rfl

/-- **A Signal delivery job has no retry cycle** (R-35): CIB's `event` job handler is outside
`DefaultJobRetryCmd.SUPPORTED_TYPES` (`DefaultJobRetryCmd.java:47-53`), whatever its catch carries. -/
theorem retryCycleOf_delivery {ctx : Ctx} {state : State} {item : OpenItem} {host : OccurrenceId}
    (site : item.site = .delivery host) : retryCycleOf ctx state item = .ok none := by
  unfold retryCycleOf
  rw [site, Laws.State.retryCycle_delivery]
  rfl

/-- **A priority's evaluation is never a semantic failure** (R-43): it rolls back, is unsupported or asks its host, so a
job's creation fails only as CIB's `ProcessEngineException` rolls its command back. -/
theorem jobPriority_unfailing {ctx : Ctx} {context : EvalContext} {source : Option ValueSource} {priority : Except Failure (Option Int)}
    (evaluated : jobPriority ctx context source = priority) {cause : SemanticCause} {code : String} :
    priority ≠ .error (.semanticFailure cause code) := by
  subst evaluated
  -- Each stop is read through its `Halt.failure?` view, as no reader outside `Step` matches the guarded `Halt`.
  have viewed : ∀ stop : Failure, jobPriority ctx context source = .error stop →
      stop.failure? ≠ some (none, .semanticFailure cause code) := by
    intro stop ran
    unfold jobPriority at ran
    split at ran
    · cases ran
    · split at ran <;> cases ran
      simp [Laws.State.failure?_failure]
    · split at ran <;> cases ran <;> simp [Laws.State.failure?_failure, Laws.State.failure?_request]
  exact fun failed => viewed _ failed (Laws.State.failure?_failure _)

theorem sameAt_append {names : NameSet} {a b c d : List (String × Value)} (front : SameAt names a b) (back : SameAt names c d) :
    SameAt names (a ++ c) (b ++ d) :=
  ⟨fun every => by rw [front.every every, back.every every],
    fun name held => by rw [List.find?_append, List.find?_append, front.named name held, back.named name held]⟩

/-- **Mappings read alike** where every context they read differs from another only in variables that agree at the
names their sources name. -/
theorem evaluateMappingsWith_reads (declared : Declared ctx) {mappings : List Mapping}
    {reads reads' : List (String × Value) → EvalContext}
    (same : ∀ made, reads' made = { reads made with variables := (reads' made).variables } ∧
      SameAt (mappingReads mappings) (reads made).variables (reads' made).variables) :
    ctx.evaluateMappingsWith reads' mappings = ctx.evaluateMappingsWith reads mappings := by
  unfold Ctx.evaluateMappingsWith
  rw [foldlM_congr fun mapping inside made => ?_]
  obtain ⟨made, available⟩ := made
  have source : ctx.evaluateSource (reads' made) mapping.source = ctx.evaluateSource (reads made) mapping.source := by
    rw [(same made).1]
    exact evaluateSource_reads declared ((same made).2.mapping inside)
  dsimp only
  rw [source]

/-- **Outputs read from a frame with nothing installed read alike** where the frame's own variables and the chain they
are written into agree at the names the outputs' sources name. -/
theorem requireMappingsWith_outputReads (declared : Declared ctx) {mappings : List Mapping} {nowMs : Nat}
    {own own' outer outer' : List (String × Value)} (sameOwn : SameAt (mappingReads mappings) own own')
    (sameOuter : SameAt (mappingReads mappings) outer outer') :
    ctx.requireMappingsWith (ctx.outputReads nowMs own' [] outer') mappings =
      ctx.requireMappingsWith (ctx.outputReads nowMs own [] outer) mappings := by
  unfold Ctx.requireMappingsWith
  rw [evaluateMappingsWith_reads declared fun made => ?_]
  unfold Ctx.outputReads
  cases ctx.program.options.outputContext with
  | submission => exact ⟨rfl, sameAt_append (sameAt_append (SameAt.refl _ _) sameOwn) sameOuter⟩
  | activityScope =>
    exact ⟨rfl, sameAt_append (sameAt_append (sameAt_append (sameAt_append (SameAt.refl _ _) sameOwn) (SameAt.refl _ _))
      (SameAt.refl _ _)) sameOuter⟩

end Kernel.Laws.Hooks
