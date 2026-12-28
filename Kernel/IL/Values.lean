module

public import Kernel.IL.Moment
public import Kernel.IL.Types

/-! # The portable value domain

What a variable may hold
([DATA-SEMANTICS-SPEC "Values"](../../docs/kernel/semantics/DATA-SEMANTICS-SPEC.md#values)), part of the IL so that
admission refuses a literal outside it, as it refuses every static shape (`Kernel.Admission.Data.literal`).
`Kernel.State.Values` checks every input's values against it and features measure submissions by it, through
`Kernel.Hooks`, which re-exports both.
-/

public section

namespace Kernel

/-- Bytes `JSON.stringify` emits for `text` as a JSON string, quotes included: a quote, a backslash and the five
named controls take two bytes, every other control six (`\u00XX`). Every escaped byte is ASCII, so the census runs
over the UTF-8 bytes. -/
def stringBytes (text : String) : Nat :=
  text.toUTF8.foldl (fun total byte =>
    total + match byte.toNat with
      | 0x08 | 0x09 | 0x0a | 0x0c | 0x0d | 0x22 | 0x5c => 2
      | code => if code < 0x20 then 6 else 1) 2

/-- Bytes of a JSON array whose members take `sizes`, brackets and separators included. -/
def arrayBytes (sizes : List Nat) : Nat :=
  2 + sizes.foldl (· + ·) 0 + (sizes.length - 1)

mutual
/-- The canonical JSON bytes of a portable value: no whitespace, `kind` before `value` (or `coefficient` and
`scale`), Map entries `name` before `value`; the field order changes no count. A String List is outside the portable
value arms and has no measure. -/
def valueBytes : Value → Option Nat
  -- A typed null is outside the portable arms (`NullType`).
  | .null type =>
    match type with
    | .untyped => some "{\"kind\":\"null\"}".utf8ByteSize
    | .boolean | .int _ | .double | .string | .date => none
  | .bool value => some ("{\"kind\":\"boolean\",\"value\":}".utf8ByteSize + (toString value).utf8ByteSize)
  | .int value carrier =>
    some ("{\"kind\":\"integer\",\"value\":}".utf8ByteSize + (toString value).utf8ByteSize +
      (carrier.wireName.map (",\"carrier\":\"\"".utf8ByteSize + ·.utf8ByteSize)).getD 0)
  | .decimal coefficient scale =>
    some ("{\"kind\":\"decimal\",\"coefficient\":,\"scale\":}".utf8ByteSize + stringBytes (toString coefficient) +
      (toString scale).utf8ByteSize)
  | .string value => some ("{\"kind\":\"string\",\"value\":}".utf8ByteSize + stringBytes value)
  | .double value => some ("{\"kind\":\"double\",\"bits\":}".utf8ByteSize + 2 + (toString value.bits.toNat).utf8ByteSize)
  | .date epochMs => some ("{\"kind\":\"date\",\"epochMs\":}".utf8ByteSize + 2 + (toString epochMs).utf8ByteSize)
  | .stringList _ => none
  | .list items => do some ("{\"kind\":\"list\",\"value\":}".utf8ByteSize + arrayBytes (← itemsBytes items))
  | .map entries => do some ("{\"kind\":\"map\",\"value\":}".utf8ByteSize + arrayBytes (← entriesBytes entries))
  -- The digest and size, never the content, which the host holds and bounds (CIB stores a value of any size).
  | .opaque value =>
    some ("{\"kind\":\"opaque\",\"type\":,\"digest\":,\"size\":}".utf8ByteSize + stringBytes value.type.wireName +
      stringBytes value.digest + (toString value.size).utf8ByteSize)

def itemsBytes : List Value → Option (List Nat)
  | [] => some []
  | item :: items => do some ((← valueBytes item) :: (← itemsBytes items))

/-- Each entry as `{"name":…,"value":…}`. -/
def entriesBytes : List (String × Value) → Option (List Nat)
  | [] => some []
  | (name, value) :: entries => do
    some (("{\"name\":,\"value\":}".utf8ByteSize + stringBytes name + (← valueBytes value)) :: (← entriesBytes entries))
end

/-- A Decimal in canonical form: zero at scale 0; else scale `0..6`, a signed 64-bit coefficient, no trailing zero at
a positive scale. -/
def canonicalDecimal (coefficient scale : Int) : Bool :=
  if coefficient == 0 then scale == 0
  else 0 ≤ scale && scale ≤ 6 && -9223372036854775808 ≤ coefficient && coefficient ≤ 9223372036854775807 &&
    (scale == 0 || coefficient % 10 != 0)

/-- The largest portable Integer, 2^53 − 1, the one owner of that bound. -/
def integerBound : Int := 9007199254740991

/-- Whether an Integer lies in the portable range ±(2^53 − 1), the one owner of the range for a stored and a computed
one. -/
def portableInteger (value : Int) : Bool := -integerBound ≤ value && value ≤ integerBound

/-- Map keys of at most `bounds.textBytes` UTF-8 bytes, in strictly increasing Unicode-scalar order. -/
def keysInDomain (bounds : Bounds) (entries : List (String × Value)) : Bool :=
  entries.all (·.1.utf8ByteSize ≤ bounds.textBytes) &&
    (entries.zip entries.tail).all fun (left, right) => decide (left.1 < right.1)

mutual
/-- The value nodes of `value`, the root included, when every node lies in the portable domain under `bounds` and no
container is nested deeper than `bounds.containerLevels` counting from `depth` containers above it; `none` otherwise.
Integers stay within ±(2^53 − 1), of any class, a Double is every one its type can hold (`KeptDouble`), a Date lies in
the years 1 to 9999, which its text can name (`Moment.withinYears`), and an opaque value's digest stays within
`bounds.textBytes`. A String List is outside the portable arms at every depth, and so is a typed null until Product 2's
forms deliver one, so every input carrying one is rejected (`value-outside-domain`). -/
def domainNodes (bounds : Bounds) (depth : Nat) : Value → Option Nat
  | .null type =>
    match type with
    | .untyped => some 1
    | .boolean | .int _ | .double | .string | .date => none
  | .bool _ => some 1
  | .int value _ => if portableInteger value then some 1 else none
  | .decimal coefficient scale => if canonicalDecimal coefficient scale then some 1 else none
  | .string value => if value.utf8ByteSize ≤ bounds.textBytes then some 1 else none
  | .double _ => some 1
  | .date epochMs => if Moment.withinYears epochMs then some 1 else none
  | .stringList _ => none
  | .list items =>
    if depth < bounds.containerLevels && items.length ≤ bounds.containerMembers then
      (memberNodes bounds (depth + 1) items).map (· + 1)
    else none
  | .map entries =>
    if depth < bounds.containerLevels && entries.length ≤ bounds.containerMembers && keysInDomain bounds entries then
      (entryNodes bounds (depth + 1) entries).map (· + 1)
    else none
  | .opaque value => if value.digest.utf8ByteSize ≤ bounds.textBytes then some 1 else none

def memberNodes (bounds : Bounds) (depth : Nat) : List Value → Option Nat
  | [] => some 0
  | item :: items => do some ((← domainNodes bounds depth item) + (← memberNodes bounds depth items))

def entryNodes (bounds : Bounds) (depth : Nat) : List (String × Value) → Option Nat
  | [] => some 0
  | (_, value) :: entries => do some ((← domainNodes bounds depth value) + (← entryNodes bounds depth entries))
end

/-- Whether `value` may be a variable's value under `bounds`: a portable value within every bound, or a `stringList` as
a whole variable value with at most `containerMembers` Strings of at most `textBytes` bytes, the bounds its wire form
has (DATA-SEMANTICS-SPEC "Values"). -/
def inValueDomain (bounds : Bounds) (value : Value) : Bool :=
  match value with
  | .stringList items => items.length ≤ bounds.containerMembers && items.all (·.utf8ByteSize ≤ bounds.textBytes)
  | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .list _ | .map _ | .opaque _ =>
    match domainNodes bounds 0 value, valueBytes value with
    | some nodes, some bytes => nodes ≤ bounds.valueNodes && bytes ≤ bounds.canonicalBytes
    | _, _ => false

end Kernel
