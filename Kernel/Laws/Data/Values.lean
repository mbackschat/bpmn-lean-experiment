module

public import Kernel.Hooks

/-! # Laws of Data: the value domain and failed mapping sources

The portable value domain of the [data semantics](../../../docs/kernel/semantics/DATA-SEMANTICS-SPEC.md#interpretation),
stated over `Value` alone: one value outside it rejects the whole input; and how a failed mapping source reads by its
dialect. Neither reads a state, so `Kernel.Laws.Hooks` states its helpers against them without importing the state laws
of `Kernel.Laws.Data`, which imports this module. Nothing executable imports this module.

Each law is followed by its non-vacuity witness: values that satisfy it and, where the law could otherwise hold of
everything, values that violate it.
-/

@[expose] public section

namespace Kernel.Laws.Data

open Kernel

/-! ## The value domain

The portable domain of the [data semantics](../../../docs/kernel/semantics/DATA-SEMANTICS-SPEC.md#interpretation)
("Values") and of the portable-values contract it cites, stated over `Value` alone and independent of
`Kernel.inValueDomain`. -/

/-- A Decimal in canonical spelling: zero only at scale 0, a signed 64-bit coefficient, scale `0..6`, and no trailing
zero at a positive scale, so `123450 × 10^-3` is outside rather than normalized. -/
def CanonicalDecimal (coefficient : Int) (scale : Nat) : Prop :=
  (coefficient = 0 → scale = 0) ∧ scale ≤ 6 ∧ -9223372036854775808 ≤ coefficient ∧
    coefficient ≤ 9223372036854775807 ∧ (0 < scale → coefficient % 10 ≠ 0)

/-- `value` is a portable value under `bounds` whose node lies `depth` containers below the root: an Integer
within ±(2^53 − 1), a canonical Decimal, a Date of the years 1 to 9999, a String of at most `bounds.textBytes` UTF-8
bytes, a null or Boolean, or a List or Map at most `bounds.containerLevels` containers deep with at most
`bounds.containerMembers` members, each a portable value; Map keys are at most `bounds.textBytes` UTF-8 bytes and
strictly increasing in Unicode-scalar order; an opaque value whose digest is at most `bounds.textBytes` UTF-8 bytes. A
String List is no portable value at any depth. -/
inductive Portable (bounds : Bounds) : Nat → Value → Prop where -- guard-exception(3): the portable domain over `Value`'s kinds, a law about values, not a copy of `JVal`.
  | null (depth : Nat) : Portable bounds depth (.null .untyped)
  | bool (depth : Nat) (value : Bool) : Portable bounds depth (.bool value)
  | int (depth : Nat) (value : Int) (carrier : IntClass) : -9007199254740991 ≤ value →
      value ≤ 9007199254740991 →
      Portable bounds depth (.int value carrier)
  | decimal (depth : Nat) (coefficient : Int) (scale : Nat) :
      CanonicalDecimal coefficient scale → Portable bounds depth (.decimal coefficient scale)
  | double (depth : Nat) (value : KeptDouble) : Portable bounds depth (.double value)
  | date (depth : Nat) (epochMs : Int) : -62135596800000 ≤ epochMs → epochMs ≤ 253402300799999 →
      Portable bounds depth (.date epochMs)
  | string (depth : Nat) (text : String) : text.utf8ByteSize ≤ bounds.textBytes → Portable bounds depth (.string text)
  | list (depth : Nat) (items : List Value) : depth < bounds.containerLevels → items.length ≤ bounds.containerMembers →
      (∀ item ∈ items, Portable bounds (depth + 1) item) → Portable bounds depth (.list items)
  | map (depth : Nat) (entries : List (String × Value)) : depth < bounds.containerLevels →
      entries.length ≤ bounds.containerMembers → entries.Pairwise (fun left right => left.1 < right.1) →
      (∀ entry ∈ entries, entry.1.utf8ByteSize ≤ bounds.textBytes) →
      (∀ entry ∈ entries, Portable bounds (depth + 1) entry.2) → Portable bounds depth (.map entries)
  | opaque (depth : Nat) (value : OpaqueValue) : value.digest.utf8ByteSize ≤ bounds.textBytes →
      Portable bounds depth (.opaque value)

mutual
/-- The tagged value nodes of a value, the root included; Map keys and entry wrappers are no nodes. -/
def nodes : Value → Nat
  | .list items => 1 + itemNodes items
  | .map entries => 1 + entryNodes entries
  | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .opaque _ => 1

def itemNodes : List Value → Nat
  | [] => 0
  | item :: items => nodes item + itemNodes items

def entryNodes : List (String × Value) → Nat
  | [] => 0
  | (_, value) :: entries => nodes value + entryNodes entries
end

/-- The bytes one character takes inside a JSON string literal: two for a quote, a backslash and the five named
controls, six (`\u00XX`) for every other control, its UTF-8 bytes otherwise. -/
def charBytes (character : Char) : Nat :=
  if character = '"' ∨ character = '\\' ∨ character = '\x08' ∨ character = '\t' ∨ character = '\n' ∨
      character = '\x0c' ∨ character = '\r' then 2
  else if character.toNat < 0x20 then 6 else character.utf8Size

/-- A JSON string literal's bytes, quotes included. -/
def textBytes (text : String) : Nat := 2 + (text.toList.map charBytes).sum

/-- The decimal digits of `value`, counted with `fuel` divisions to spare. -/
def digitsWithin : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, value => if value < 10 then 1 else 1 + digitsWithin fuel (value / 10)

/-- The decimal digits of an Integer's canonical spelling, a minus sign included; a number has fewer digits than its
value, so the value is fuel enough. -/
def digitBytes (value : Int) : Nat :=
  (if value < 0 then 1 else 0) + digitsWithin value.natAbs value.natAbs

mutual
/-- The bytes of a portable value's canonical JSON: no whitespace, each node `{"kind":…,"value":…}` (a Decimal's
coefficient a string beside its scale), each Map entry `{"name":…,"value":…}`; each constant is the bytes of the
template its comment shows. A String List has no measure here; `Portable` excludes it before it is read. -/
def jsonBytes : Value → Nat
  | .null _ => 15 -- {"kind":"null"}; a typed null is not `Portable`
  | .bool value => 27 + if value then 4 else 5 -- {"kind":"boolean","value":}
  | .int value carrier => 27 + digitBytes value + ((carrier.wireName.map (13 + ·.utf8ByteSize)).getD 0)
    -- {"kind":"integer","value":} and `,"carrier":""` around a known carrier
  | .decimal coefficient scale => 42 + (2 + digitBytes coefficient) + digitBytes scale
    -- {"coefficient":,"kind":"decimal","scale":}
  | .string text => 26 + textBytes text -- {"kind":"string","value":}
  | .double value => 25 + 2 + digitBytes value.bits.toNat -- {"bits":,"kind":"double"}
  | .date epochMs => 26 + 2 + digitBytes epochMs -- {"epochMs":,"kind":"date"}
  | .stringList _ => 0
  | .list items => 26 + itemBytes items + (items.length - 1) -- {"kind":"list","value":[]}
  | .map entries => 25 + entryBytes entries + (entries.length - 1) -- {"kind":"map","value":[]}
  | .opaque value => 43 + textBytes value.type.wireName + textBytes value.digest + digitBytes value.size
    -- {"kind":"opaque","type":,"digest":,"size":}; the content, which the host holds, nowhere

def itemBytes : List Value → Nat
  | [] => 0
  | item :: items => jsonBytes item + itemBytes items

def entryBytes : List (String × Value) → Nat
  | [] => 0
  | (name, value) :: entries => 18 + textBytes name + jsonBytes value + entryBytes entries -- {"name":,"value":}
end

/-- The `stringList` arm, admitted only as a whole variable value within its wire bounds: at most
`bounds.containerMembers` Strings of at most `bounds.textBytes` UTF-8 bytes. -/
def WholeStringList (bounds : Bounds) : Value → Prop
  | .stringList items => items.length ≤ bounds.containerMembers ∧ ∀ text ∈ items, text.utf8ByteSize ≤ bounds.textBytes
  | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .list _ | .map _ | .opaque _ =>
    False

/-- A value an input may carry under `bounds`: a portable root value of at most `bounds.valueNodes` nodes and
`bounds.canonicalBytes` canonical JSON bytes, or a `stringList` as a whole. -/
def InDomain (bounds : Bounds) (value : Value) : Prop :=
  (Portable bounds 0 value ∧ nodes value ≤ bounds.valueNodes ∧ jsonBytes value ≤ bounds.canonicalBytes) ∨
    WholeStringList bounds value

/-- One value outside the domain rejects the whole input (`value-outside-domain`), so nothing of it is written; an
input wholly inside is admitted (`PBV-BOUND-01`). -/
def AdmitsWhole (bounds : Bounds) (values : List Value) (result : Except Failure Unit) : Prop :=
  ((∃ value ∈ values, ¬ InDomain bounds value) → result = .error (.rejected "value-outside-domain")) ∧
  ((∀ value ∈ values, InDomain bounds value) → result = .ok ())

/-! ## The measures, character by character

What the measures above count for one character and for an Integer's spelling, read from the core library's UTF-8
encoding and decimal digits, so `Kernel.Laws.Hooks` checks the executable byte census against them by proof. -/

/-- `charBytes` by code point. -/
theorem charBytes_eq (character : Char) : charBytes character =
    if character.toNat = 0x22 ∨ character.toNat = 0x5c ∨ character.toNat = 0x08 ∨ character.toNat = 0x09 ∨
      character.toNat = 0x0a ∨ character.toNat = 0x0c ∨ character.toNat = 0x0d then 2
    else if character.toNat < 0x20 then 6 else character.utf8Size := by
  simp only [charBytes, ← Char.toNat_inj]
  rfl

/-- A String's UTF-8 bytes are its characters' UTF-8 sizes. -/
theorem utf8ByteSize_eq (text : String) : text.utf8ByteSize = (text.toList.map Char.utf8Size).sum := by
  rw [← String.size_toByteArray, ← String.utf8Encode_toList, List.utf8Encode, List.size_toByteArray,
    List.length_flatMap]
  simp

theorem sum_map_ones {α : Type} (items : List α) (measure : α → Nat)
    (ones : ∀ item ∈ items, measure item = 1) :
    (items.map measure).sum = items.length := by
  induction items with
  | nil => rfl
  | cons item rest step =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ones item (by simp),
      step fun other mem => ones other (by simp [mem])]
    omega

/-- With fuel at least the value, `digitsWithin` counts the core library's decimal digits. -/
theorem digitsWithin_eq {fuel value : Nat} (enough : value ≤ fuel) :
    digitsWithin fuel value = (Nat.toDigits 10 value).length := by
  induction fuel generalizing value with
  | zero => cases Nat.le_zero.mp enough; rw [Nat.toDigits_zero]; rfl
  | succ fuel step =>
    rw [Nat.toDigits_eq_ite (by decide +kernel)]
    unfold digitsWithin
    split
    · rfl
    · rw [step (by omega)]; simp; omega

/-- An Integer's spelling: a minus sign for a negative one, then the decimal digits of its magnitude. -/
theorem toString_int_toList (value : Int) :
    (toString value).toList = (if value < 0 then ['-'] else []) ++ Nat.toDigits 10 value.natAbs := by
  rw [Int.toString_eq_repr, Int.repr_eq_ite]
  split
  · rename_i nonnegative
    simp [Int.not_lt.mpr nonnegative, show value.toNat = value.natAbs by omega]
  · rename_i negative
    simp [Int.not_le.mp negative, show (-value).toNat = value.natAbs by omega]

theorem spelled_length (value : Int) : (toString value).toList.length = digitBytes value := by
  rw [toString_int_toList, digitBytes, digitsWithin_eq (Nat.le_refl _)]
  split <;> simp <;> omega

/-- Every character of an Integer's spelling, a digit or the minus sign, takes one byte in UTF-8 and in a JSON
string literal. -/
theorem spelled_chars (value : Int) :
    ∀ character ∈ (toString value).toList, charBytes character = 1 ∧ character.utf8Size = 1 := by
  intro character mem
  have bounds : 0x2d ≤ character.toNat ∧ character.toNat ≤ 0x39 ∧ character.toNat ≠ 0x2e ∧
      character.toNat ≠ 0x2f := by
    rw [toString_int_toList] at mem
    have digit : character ∈ Nat.toDigits 10 value.natAbs → 0x30 ≤ character.toNat ∧ character.toNat ≤ 0x39 :=
      fun digits => by
        have spelled := Nat.isDigit_of_mem_toDigits (b := 10) (by decide +kernel) (by decide +kernel) digits
        simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at spelled
        exact ⟨spelled.1, spelled.2⟩
    split at mem
    · simp only [List.cons_append, List.nil_append, List.mem_cons] at mem
      rcases mem with rfl | digits
      · decide +kernel
      · have := digit digits; omega
    · have := digit (by simpa using mem); omega
  have one : character.utf8Size = 1 := Char.utf8Size_eq_one_iff.mpr (show character.toNat ≤ 0x7f by omega)
  refine ⟨?_, one⟩
  rw [charBytes_eq, one]
  split
  · omega
  · split <;> omega

/-- An Integer's spelling takes `digitBytes` UTF-8 bytes. -/
theorem toString_int_bytes (value : Int) : (toString value).utf8ByteSize = digitBytes value := by
  rw [utf8ByteSize_eq, sum_map_ones _ _ fun character mem => (spelled_chars value character mem).2, spelled_length]

theorem toString_nat_bytes (value : Nat) : (toString value).utf8ByteSize = digitBytes value := by
  have spelled := toString_int_bytes value
  rw [Int.toString_eq_repr, Int.repr_eq_ite] at spelled
  simpa using spelled

/-- An Integer's spelling as a JSON string literal takes its digits and two quotes. -/
theorem textBytes_int (value : Int) : textBytes (toString value) = 2 + digitBytes value := by
  rw [textBytes, sum_map_ones _ _ fun character mem => (spelled_chars value character mem).1, spelled_length]

/-! ## Mapping sources -/

/-- How a mapping whose source fails to evaluate with `code` reads, by its dialect: a Data Association's source is
unavailable, which neither ends the list nor yields a value; an input or output parameter rolls the command back with
the code (CIB-EXT-0024); a Call variable copies a present null (`CVM-IN-01`, `CVM-OUT-01`). -/
def FailedSource (dialect : MappingDialect) (code : String) (reading : Except Failure (Option Value)) : Prop :=
  (dialect = .dataAssociation → reading = .ok none) ∧
  (dialect = .ioParameter → reading = .error (.rolledBack code)) ∧
  (dialect = .callVariable → reading = .ok (some (.null .untyped)))

/-! ## Non-vacuity -/

def sampleMap : Value := .map [("a", .bool true), ("b", .decimal (-125) 2)]

theorem sample_map_portable : Portable {} 0 sampleMap :=
  .map 0 _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) fun entry mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .bool _ _
    · exact .decimal _ _ _ (by unfold CanonicalDecimal; decide +kernel)

theorem sample_map_in_domain : InDomain {} sampleMap :=
  .inl ⟨sample_map_portable, by simp [sampleMap, nodes, entryNodes],
    by simp [sampleMap, jsonBytes, entryBytes, textBytes, charBytes, digitBytes,
      show 'a'.utf8Size = 1 by decide +kernel, show 'b'.utf8Size = 1 by decide +kernel,
      show digitsWithin 125 125 = 3 by decide +kernel, show digitsWithin 2 2 = 1 by decide +kernel]⟩

theorem string_list_in_domain : InDomain {} (.stringList ["x"]) := .inr ⟨by decide +kernel, by decide +kernel⟩

/-- A value that is neither a whole `stringList` nor a portable root value is outside the domain. -/
theorem outside_of_portable {bounds : Bounds} {value : Value} (notWhole : ¬ WholeStringList bounds value)
    (outside : ¬ Portable bounds 0 value) : ¬ InDomain bounds value := fun inside => by
  rcases inside with ⟨portable, _⟩ | whole
  · exact outside portable
  · exact notWhole whole

theorem below_safe_integer_outside : ¬ InDomain {} (.int (-9007199254740992) .unknown) :=
  outside_of_portable nofun fun portable => by cases portable; omega

/-- The least portable Integer is inside, so a statement of the domain that starts at zero is refused. -/
theorem least_integer_portable : Portable {} 0 (.int (-9007199254740991) .unknown) :=
  .int 0 _ _ (by omega) (by omega)

theorem unsafe_integer_outside : ¬ InDomain {} (.int 9007199254740992 .unknown) :=
  outside_of_portable nofun fun portable => by cases portable; omega

/-- The first and the last instant of the domain, and the instant after the last. -/
theorem first_date_portable : Portable {} 0 (.date (-62135596800000)) := .date 0 _ (by omega) (by omega)

theorem last_date_portable : Portable {} 0 (.date 253402300799999) := .date 0 _ (by omega) (by omega)

theorem year_ten_thousand_outside : ¬ InDomain {} (.date 253402300800000) :=
  outside_of_portable nofun fun portable => by cases portable; omega

theorem trailing_zero_outside : ¬ InDomain {} (.decimal 10 1) :=
  outside_of_portable nofun fun portable => by
    cases portable
    rename_i canonical
    exact canonical.2.2.2.2 (by decide +kernel) (by decide +kernel)

theorem unordered_keys_outside : ¬ InDomain {} (.map [("b", .null .untyped), ("a", .null .untyped)]) :=
  outside_of_portable nofun fun portable => by
    cases portable
    rename_i ordered _ _
    simp at ordered

theorem nested_string_list_outside : ¬ InDomain {} (.list [.stringList ["x"]]) :=
  outside_of_portable nofun fun portable => by
    cases portable
    rename_i members
    nomatch members (.stringList ["x"]) (by simp)

/-- Five containers along one path. -/
def fiveDeep : Value := .list [.list [.list [.list [.list []]]]]

theorem five_deep_outside : ¬ InDomain {} fiveDeep :=
  outside_of_portable nofun fun portable => by
    cases portable with | list _ _ _ _ first => ?_
    cases first (.list [.list [.list [.list []]]]) (by simp) with | list _ _ _ _ second => ?_
    cases second (.list [.list [.list []]]) (by simp) with | list _ _ _ _ third => ?_
    cases third (.list [.list []]) (by simp) with | list _ _ _ _ fourth => ?_
    cases fourth (.list []) (by simp) with | list _ _ shallow _ _ => ?_
    dsimp only at shallow
    omega

theorem text_bytes_replicate (count : Nat) (character : Char) :
    textBytes (String.ofList (List.replicate count character)) = 2 + count * charBytes character := by
  simp only [textBytes, String.toList_ofList, List.map_replicate]
  induction count with
  | zero => simp
  | succ count step =>
    simp only [List.replicate_succ, List.sum_cons, Nat.succ_mul] at step ⊢
    omega

theorem list_bytes (items : List Value) : jsonBytes (.list items) = 26 + itemBytes items + (items.length - 1) := by
  simp only [jsonBytes]

/-- Three Strings whose JSON literals take 6,002 bytes each exceed the byte bound. The text stays a variable here:
a proof over the concrete String makes the kernel decode its UTF-8 bytes and exhausts the memory ceiling. -/
theorem oversized_of (text : String) (long : textBytes text = 6002) :
    ¬ InDomain {} (.list [.string text, .string text, .string text]) := fun inside => by
  rcases inside with ⟨_, _, bytes⟩ | whole
  · rw [list_bytes] at bytes
    simp only [itemBytes, jsonBytes, long, List.length_cons, List.length_nil] at bytes
    omega
  · exact whole

/-- 1,000 control characters: 1,000 UTF-8 bytes, within the String bound, and 6,002 JSON bytes. -/
def controls : String := String.ofList (List.replicate 1000 '\x01')

theorem controls_bytes : textBytes controls = 6002 :=
  (text_bytes_replicate 1000 '\x01').trans (by simp [charBytes])

theorem oversized_outside : ¬ InDomain {} (.list [.string controls, .string controls, .string controls]) :=
  oversized_of controls controls_bytes

theorem admits_inside : AdmitsWhole {} [sampleMap, .stringList ["x"]] (.ok ()) :=
  ⟨fun found => by
      obtain ⟨value, mem, outside⟩ := found
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact absurd sample_map_in_domain outside
      · exact absurd string_list_in_domain outside,
    fun _ => rfl⟩

theorem one_outside_rejects : AdmitsWhole {} [sampleMap, .int 9007199254740992 .unknown] (.error (.rejected "value-outside-domain")) :=
  ⟨fun _ => rfl, fun inside => absurd (inside (.int 9007199254740992 .unknown) (by simp)) unsafe_integer_outside⟩

/-- Admitting the inside part of an input with one value outside is rejected. -/
theorem partial_admission_rejected : ¬ AdmitsWhole {} [sampleMap, .int 9007199254740992 .unknown] (.ok ()) := fun law => by
  simpa using law.1 ⟨.int 9007199254740992 .unknown, by simp, unsafe_integer_outside⟩

/-- Rejecting an input wholly inside is rejected. -/
theorem inside_rejected_rejected : ¬ AdmitsWhole {} [sampleMap] (.error (.rejected "value-outside-domain")) := fun law => by
  simpa using law.2 fun value mem => by simp at mem; subst mem; exact sample_map_in_domain

theorem association_unavailable : FailedSource .dataAssociation "unknown-variable" (.ok none) :=
  ⟨fun _ => rfl, nofun, nofun⟩

theorem parameter_rolls_back : FailedSource .ioParameter "unknown-variable" (.error (.rolledBack "unknown-variable")) :=
  ⟨nofun, fun _ => rfl, nofun⟩

theorem call_copies_null : FailedSource .callVariable "unknown-variable" (.ok (some (.null .untyped))) :=
  ⟨nofun, nofun, fun _ => rfl⟩

/-- A parameter that reads its failed source as unavailable, a wait, is rejected. -/
theorem parameter_waits_rejected : ¬ FailedSource .ioParameter "unknown-variable" (.ok none) := fun law => by
  simpa using law.2.1 rfl

end Kernel.Laws.Data
