module

public import Kernel.Hooks
public import Kernel.Laws.State.Crossing
public import Kernel.Laws.IL.Reads
public import Kernel.Laws.Data.Values
public import Kernel.Laws.State.Items
public import Kernel.Laws.State.Summarized
import Kernel.Laws.State.Tree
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
    (state.hold occurrence).slots.heldMap = state.slots.heldMap.insert occurrence.id occurrence.scope ∧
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

/-- How a boundary fires (`Boundary.fire`): an interrupting one cancels its host first, if it names one; then the
reservation completes, or a fresh occurrence occurs. -/
theorem fire_eq (boundary : Boundary) (host reserved : Option OccurrenceId) (scope : ScopeOccurrenceId)
    (writes : List (String × Value)) (state : State) : boundary.fire host reserved scope writes state =
      (if boundary.interrupting then host.elim state (state.signal <| .cancel ·) else state).signal
        (reserved.elim (.occur boundary.id scope (.flows boundary.outgoing) writes .outward)
          (.complete · (.flows boundary.outgoing) writes .outward)) := by
  unfold Boundary.fire
  cases boundary.interrupting <;> cases host <;> cases reserved <;> rfl

/-- No item is found where no item detail is. -/
theorem item?_none {α : Type} {ctx : Ctx} {state : State} {occurrence : OccurrenceRef} {detail : WaitView → Option α}
    (none_ : itemDetail? ctx state occurrence detail = none) : item? ctx state occurrence detail = none := by
  simp [item?, none_]

/-- Admitting command values fails only by rejecting a value outside the value domain. -/
theorem admitValues_error {bounds : Bounds} {values : List Value} {failure : Failure}
    (refused : admitValues bounds values = .error failure) :
    failure = .rejected "value-outside-domain" := by
  unfold admitValues at refused
  split at refused
  · cases refused
  · exact (Except.error.inj refused).symm

/-- A List's members are its items and a String List's are its texts as Strings, in order. -/
theorem collectionItems_lists {value : Value} {outputs : List Value}
    (lists : value = .list outputs ∨ ∃ texts, value = .stringList texts ∧ texts.map .string = outputs) :
    collectionItems value = some outputs := by
  rcases lists with rfl | ⟨texts, rfl, rfl⟩ <;> rfl

/-! ## The value domain and failed mapping sources

What `inValueDomain` and `Ctx.evaluateMappings` compute, against `Kernel.Laws.Data.Values`' statements of the portable
value domain and of a failed mapping source. -/

/-- A fold over a byte array folds its bytes in order. -/
private theorem foldl_data {β : Type} (f : β → UInt8 → β) (init : β) (bytes : ByteArray) :
    bytes.foldl f init = bytes.data.toList.foldl f init := by
  have loop : ∀ k j (b : β), j + k = bytes.size →
      ByteArray.foldlM.loop (m := Id) (pure <| f · ·) bytes bytes.size (Nat.le_refl _) k j b =
        pure ((bytes.data.toList.drop j).foldl f b) := by
    intro k
    induction k with
    | zero =>
      intro j b sum
      unfold ByteArray.foldlM.loop
      have : bytes.data.toList.length ≤ j := by rw [Array.length_toList, ByteArray.size_data]; omega
      simp [List.drop_eq_nil_of_le this]
    | succ k step =>
      intro j b sum
      unfold ByteArray.foldlM.loop
      have lt : j < bytes.size := by omega
      have lt' : j < bytes.data.toList.length := by rw [Array.length_toList, ByteArray.size_data]; exact lt
      simp only [lt, ↓reduceDIte, pure_bind]
      rw [step (j + 1) _ (by omega), List.drop_eq_getElem_cons lt']
      simp [ByteArray.getElem_eq_getElem_data]
  unfold ByteArray.foldl ByteArray.foldlM
  simp only [Nat.le_refl, ↓reduceDIte, Nat.sub_zero]
  exact congrArg Id.run (loop bytes.size 0 init (by simp))

private theorem foldl_bytes {β : Type} (f : β → UInt8 → β) (init : β) (bytes : List UInt8) :
    bytes.toByteArray.foldl f init = bytes.foldl f init := by
  rw [foldl_data]; simp

/-- Every byte of a character above ASCII's UTF-8 encoding is at least `0x80`: a lead or continuation byte. -/
private theorem encode_high {c : Char} (high : 0x7f < c.toNat) :
    ∀ byte ∈ String.utf8EncodeChar c, 0x80 ≤ byte.toNat := by
  intro byte mem
  unfold String.utf8EncodeChar at mem
  simp only [Char.toNat] at high
  dsimp only at mem
  split at mem
  · omega
  split at mem
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp <;> omega
  split at mem
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> simp <;> omega

/-- A per-byte census over the UTF-8 encoding of `chars` sums each character's own census. -/
private theorem foldl_census (g : UInt8 → Nat) (acc : Nat) (chars : List Char)
    (each : ∀ c, ((String.utf8EncodeChar c).map g).sum = Laws.Data.charBytes c) :
    (chars.flatMap String.utf8EncodeChar).foldl (fun total byte => total + g byte) acc =
      acc + (chars.map Laws.Data.charBytes).sum := by
  induction chars generalizing acc with
  | nil => simp
  | cons c rest step =>
    simp only [List.flatMap_cons, List.foldl_append, List.map_cons, List.sum_cons, step, ← each c]
    suffices ∀ (bytes : List UInt8) acc,
        bytes.foldl (fun total byte => total + g byte) acc = acc + (bytes.map g).sum by
      rw [this]; omega
    intro bytes
    induction bytes with
    | nil => simp
    | cons b bs ih => intro acc; simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega

/-- `stringBytes`' census over UTF-8 bytes counts what `Laws.Data.textBytes` counts over characters: an ASCII byte
is its own character, escaped or not, and every byte of a longer encoding is at least `0x80`, so it counts one. -/
theorem stringBytes_eq (text : String) : stringBytes text = Laws.Data.textBytes text := by
  unfold stringBytes Laws.Data.textBytes
  rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList, List.utf8Encode, foldl_bytes]
  refine foldl_census _ 2 _ fun c => ?_
  rw [Laws.Data.charBytes_eq]
  by_cases ascii : c.toNat ≤ 0x7f
  · rw [String.utf8EncodeChar_eq_singleton (Char.utf8Size_eq_one_iff.mpr ascii)]
    have one : c.utf8Size = 1 := Char.utf8Size_eq_one_iff.mpr ascii
    have same : c.val.toUInt8.toNat = c.toNat := by
      rw [UInt32.toNat_toUInt8]
      simp only [Char.toNat] at ascii ⊢
      omega
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, same, one]
    split <;> simp_all
  · refine (Laws.Data.sum_map_ones _ _ fun byte mem => ?_).trans ?_
    · have := encode_high (by omega) byte mem
      repeat' split
      all_goals omega
    · rw [String.length_utf8EncodeChar]
      repeat' split
      all_goals omega

private theorem bool_bytes (value : Bool) : (toString value).utf8ByteSize = if value then 4 else 5 := by
  cases value <;> decide +kernel

private theorem canonicalDecimal_sound {coefficient : Int} {scale : Nat}
    (canonical : canonicalDecimal coefficient scale = true) :
    Laws.Data.CanonicalDecimal coefficient scale := by
  unfold canonicalDecimal at canonical
  unfold Laws.Data.CanonicalDecimal
  split at canonical
  · rename_i zero
    simp at zero canonical
    omega
  · rename_i nonzero
    simp at nonzero canonical
    omega

private theorem keysInDomain_sound {bounds : Bounds} {entries : List (String × Value)}
    (keys : keysInDomain bounds entries = true) :
    entries.Pairwise (fun left right => left.1 < right.1) ∧ ∀ entry ∈ entries, entry.1.utf8ByteSize ≤ bounds.textBytes := by
  unfold keysInDomain at keys
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at keys
  refine ⟨?_, keys.1⟩
  have chain := keys.2
  clear keys
  induction entries with
  | nil => exact .nil
  | cons entry rest step =>
    cases rest with
    | nil => exact .cons (by simp) .nil
    | cons next rest =>
      have first : entry.1 < next.1 := chain (entry, next) (by simp)
      have later := step fun pair mem => chain pair (by
        simp only [List.tail_cons] at mem; simp [List.zip_cons_cons, mem])
      refine .cons (fun other mem => ?_) later
      rcases List.mem_cons.mp mem with rfl | mem
      · exact first
      · exact String.lt_trans first (List.rel_of_pairwise_cons later mem)

private theorem arrayBytes_eq (sizes : List Nat) : arrayBytes sizes = 2 + sizes.sum + (sizes.length - 1) := by
  simp only [arrayBytes, List.sum_eq_foldl]

mutual
/-- A value `valueBytes` measures takes `Laws.Data.jsonBytes` bytes: each template's bytes are checked here, not
counted by hand. -/
private theorem valueBytes_some : ∀ {value : Value} {bytes : Nat}, valueBytes value = some bytes →
    Laws.Data.jsonBytes value = bytes
  | .null type, _, made => by
    cases type <;> simp only [valueBytes, Option.some.injEq, reduceCtorEq] at made
    subst made
    unfold Laws.Data.jsonBytes
    decide +kernel
  | .bool value, _, made => by
    simp only [valueBytes, Option.some.injEq] at made
    subst made
    rw [bool_bytes]
    unfold Laws.Data.jsonBytes
    congr 1
  | .int value carrier, _, made => by
    simp only [valueBytes, Option.some.injEq] at made
    subst made
    rw [Laws.Data.toString_int_bytes]
    unfold Laws.Data.jsonBytes
    generalize carrier.wireName = name
    cases name <;> simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some] <;> congr 1 <;>
      try congr 1
  | .decimal coefficient scale, _, made => by
    simp only [valueBytes, Option.some.injEq] at made
    subst made
    rw [Laws.Data.toString_nat_bytes, stringBytes_eq, Laws.Data.textBytes_int]
    unfold Laws.Data.jsonBytes
    congr 2
  | .string text, _, made => by
    simp only [valueBytes, Option.some.injEq] at made
    subst made
    rw [stringBytes_eq]
    unfold Laws.Data.jsonBytes
    congr 2
  | .stringList _, _, made => by simp [valueBytes] at made
  | .list items, _, made => by
    simp only [valueBytes] at made
    cases measured : itemsBytes items with
    | none => simp [measured] at made
    | some sizes =>
      simp only [measured, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at made
      subst made
      obtain ⟨count, total⟩ := itemsBytes_some measured
      rw [arrayBytes_eq, count, total, show "{\"kind\":\"list\",\"value\":}".utf8ByteSize = 24 by decide +kernel]
      unfold Laws.Data.jsonBytes
      omega
  | .map entries, _, made => by
    simp only [valueBytes] at made
    cases measured : entriesBytes entries with
    | none => simp [measured] at made
    | some sizes =>
      simp only [measured, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at made
      subst made
      obtain ⟨count, total⟩ := entriesBytes_some measured
      rw [arrayBytes_eq, count, total, show "{\"kind\":\"map\",\"value\":}".utf8ByteSize = 23 by decide +kernel]
      unfold Laws.Data.jsonBytes
      omega

private theorem itemsBytes_some : ∀ {items : List Value} {sizes : List Nat}, itemsBytes items = some sizes →
    sizes.length = items.length ∧ sizes.sum = Laws.Data.itemBytes items
  | [], _, made => by simp only [itemsBytes, Option.some.injEq] at made; subst made; simp [Laws.Data.itemBytes]
  | item :: items, _, made => by
    simp only [itemsBytes] at made
    cases measured : valueBytes item with
    | none => simp [measured] at made
    | some size =>
      cases rest : itemsBytes items with
      | none => simp [measured, rest] at made
      | some sizes =>
        simp [measured, rest] at made
        subst made
        obtain ⟨count, total⟩ := itemsBytes_some rest
        refine ⟨by simp [count], ?_⟩
        rw [List.sum_cons, total, Laws.Data.itemBytes, valueBytes_some measured]

private theorem entriesBytes_some : ∀ {entries : List (String × Value)} {sizes : List Nat},
    entriesBytes entries = some sizes →
    sizes.length = entries.length ∧ sizes.sum = Laws.Data.entryBytes entries
  | [], _, made => by simp only [entriesBytes, Option.some.injEq] at made; subst made; simp [Laws.Data.entryBytes]
  | (name, value) :: entries, _, made => by
    simp only [entriesBytes] at made
    cases measured : valueBytes value with
    | none => simp [measured] at made
    | some size =>
      cases rest : entriesBytes entries with
      | none => simp [measured, rest] at made
      | some sizes =>
        simp [measured, rest] at made
        subst made
        obtain ⟨count, total⟩ := entriesBytes_some rest
        refine ⟨by simp [count], ?_⟩
        rw [List.sum_cons, total, Laws.Data.entryBytes, valueBytes_some measured, stringBytes_eq,
          show "{\"name\":,\"value\":}".utf8ByteSize = 18 by decide +kernel]
end

mutual
/-- A value `domainNodes` counts is portable at its depth, with `Laws.Data.nodes` nodes. -/
private theorem domainNodes_some {bounds : Bounds} : ∀ {depth : Nat} {value : Value} {count : Nat},
    domainNodes bounds depth value = some count →
    Laws.Data.Portable bounds depth value ∧ Laws.Data.nodes value = count
  | depth, .null type, _, made => by
    cases type <;> simp only [domainNodes, Option.some.injEq, reduceCtorEq] at made
    exact ⟨.null depth, by rw [← made]; rfl⟩
  | depth, .bool value, _, made => by
    simp only [domainNodes, Option.some.injEq] at made
    exact ⟨.bool depth value, by rw [← made]; rfl⟩
  | depth, .int value carrier, _, made => by
    simp only [domainNodes] at made
    split at made
    · rename_i bounded
      simp [integerBound] at bounded
      simp only [Option.some.injEq] at made
      exact ⟨.int depth value carrier bounded.1 (of_decide_eq_true bounded.2), by rw [← made]; rfl⟩
    · cases made
  | depth, .decimal coefficient scale, _, made => by
    simp only [domainNodes] at made
    split at made
    · simp only [Option.some.injEq] at made
      exact ⟨.decimal depth coefficient scale (canonicalDecimal_sound ‹_›), by rw [← made]; rfl⟩
    · cases made
  | depth, .string text, _, made => by
    simp only [domainNodes] at made
    split at made
    · rename_i bounded
      simp only [Option.some.injEq] at made
      exact ⟨.string depth text (by simpa using bounded), by rw [← made]; rfl⟩
    · cases made
  | _, .stringList _, _, made => by simp [domainNodes] at made
  | depth, .list items, _, made => by
    simp only [domainNodes] at made
    split at made
    · rename_i bounded
      simp only [Bool.and_eq_true, decide_eq_true_eq] at bounded
      cases measured : memberNodes bounds (depth + 1) items with
      | none => simp [measured] at made
      | some inner =>
        simp only [measured, Option.map_some, Option.some.injEq] at made
        obtain ⟨portable, counted⟩ := memberNodes_some measured
        exact ⟨.list depth items bounded.1 bounded.2 portable,
          by rw [← made, ← counted, Laws.Data.nodes]; omega⟩
    · cases made
  | depth, .map entries, _, made => by
    simp only [domainNodes] at made
    split at made
    · rename_i bounded
      simp only [Bool.and_eq_true, decide_eq_true_eq] at bounded
      obtain ⟨⟨shallow, few⟩, keys⟩ := bounded
      obtain ⟨ordered, short⟩ := keysInDomain_sound keys
      cases measured : entryNodes bounds (depth + 1) entries with
      | none => simp [measured] at made
      | some inner =>
        simp only [measured, Option.map_some, Option.some.injEq] at made
        obtain ⟨portable, counted⟩ := entryNodes_some measured
        exact ⟨.map depth entries shallow few ordered short portable,
          by rw [← made, ← counted, Laws.Data.nodes]; omega⟩
    · cases made

private theorem memberNodes_some {bounds : Bounds} : ∀ {depth : Nat} {items : List Value} {count : Nat},
    memberNodes bounds depth items = some count →
    (∀ item ∈ items, Laws.Data.Portable bounds depth item) ∧ Laws.Data.itemNodes items = count
  | _, [], _, made => by
    simp only [memberNodes, Option.some.injEq] at made
    exact ⟨nofun, by rw [← made]; rfl⟩
  | depth, item :: items, _, made => by
    simp only [memberNodes] at made
    cases measured : domainNodes bounds depth item with
    | none => simp [measured] at made
    | some size =>
      cases rest : memberNodes bounds depth items with
      | none => simp [measured, rest] at made
      | some sizes =>
        simp [measured, rest] at made
        obtain ⟨portable, counted⟩ := domainNodes_some measured
        obtain ⟨portables, total⟩ := memberNodes_some rest
        refine ⟨fun other mem => ?_, by rw [Laws.Data.itemNodes, counted, total, made]⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact portable
        · exact portables other mem

private theorem entryNodes_some {bounds : Bounds} : ∀ {depth : Nat} {entries : List (String × Value)} {count : Nat},
    entryNodes bounds depth entries = some count →
      (∀ entry ∈ entries, Laws.Data.Portable bounds depth entry.2) ∧ Laws.Data.entryNodes entries = count
  | _, [], _, made => by
    simp only [entryNodes, Option.some.injEq] at made
    exact ⟨nofun, by rw [← made]; rfl⟩
  | depth, (name, value) :: entries, _, made => by
    simp only [entryNodes] at made
    cases measured : domainNodes bounds depth value with
    | none => simp [measured] at made
    | some size =>
      cases rest : entryNodes bounds depth entries with
      | none => simp [measured, rest] at made
      | some sizes =>
        simp [measured, rest] at made
        obtain ⟨portable, counted⟩ := domainNodes_some measured
        obtain ⟨portables, total⟩ := entryNodes_some rest
        refine ⟨fun other mem => ?_, by rw [Laws.Data.entryNodes, counted, total, made]⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact portable
        · exact portables other mem
end

/-- Whatever `inValueDomain` admits lies in the value domain the data semantics states (`Laws.Data.InDomain`): the
executable node count, byte census and bounds are checked against the law's, constant by constant. -/
theorem inValueDomain_sound {bounds : Bounds} {value : Value} (admitted : inValueDomain bounds value = true) :
    Laws.Data.InDomain bounds value := by
  cases value with
  | stringList items =>
    simp only [inValueDomain, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at admitted
    exact .inr ⟨admitted.1, admitted.2⟩
  | _ =>
    simp only [inValueDomain] at admitted
    split at admitted
    · rename_i counted measured
      simp only [Bool.and_eq_true, decide_eq_true_eq] at admitted
      obtain ⟨portable, rfl⟩ := domainNodes_some counted
      exact .inl ⟨portable, admitted.1, (valueBytes_some measured).symm ▸ admitted.2⟩
    · cases admitted

/-- Admitting values rejects every list holding one value outside the value domain. -/
theorem admitValues_rejects {bounds : Bounds} {values : List Value}
    (outside : ∃ value ∈ values, ¬ Laws.Data.InDomain bounds value) :
    admitValues bounds values = .error (.rejected "value-outside-domain") := by
  obtain ⟨value, mem, notIn⟩ := outside
  have refused : values.all (inValueDomain bounds) = false := Bool.eq_false_iff.mpr fun all =>
    notIn (inValueDomain_sound (List.all_eq_true.mp all value mem))
  simp [admitValues, refused]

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

theorem requireMappings_nil {ctx : Ctx} {context : EvalContext} : ctx.requireMappings context [] = .ok (lastWrites []) := by rfl

theorem requireMappings_reads (declared : Declared ctx) {mappings : List Mapping}
    (same : SameAt (mappingReads mappings) context.variables variables) :
    ctx.requireMappings { context with variables } mappings = ctx.requireMappings context mappings := by
  have evaluated := evaluateMappings_reads declared same
  simp only [Ctx.evaluateMappings] at evaluated
  simp only [Ctx.requireMappings, Ctx.requireMappingsWith, evaluated]

/-- **A business key reads only its expression's names.** -/
theorem evaluateBusinessKey_reads (declared : Declared ctx) {code : String} {key : Option Expression}
    (same : ∀ expression, key = some expression → SameAt (expressionReads expression) context.variables variables) :
    ctx.evaluateBusinessKey { context with variables } code key = ctx.evaluateBusinessKey context code key := by
  cases key with
  | none => rfl
  | some expression => simp only [Ctx.evaluateBusinessKey, declared.expression (same expression rfl)]

/-- **A timeout listener's Timer has no retry cycle** (`DefaultJobRetryCmd.java:47-53`), whatever its User Task carries. -/
theorem retryCycleOf_timeout {program : Program} {item : OpenItem} {task : OccurrenceId} {listener : String}
    (site : item.site = .timeout task listener) : retryCycleOf program item = none := by
  unfold retryCycleOf
  rw [site, Laws.State.listener_timeout]
  rfl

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
