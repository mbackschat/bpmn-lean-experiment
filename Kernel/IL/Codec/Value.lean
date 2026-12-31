module

public import Kernel.IL.Types
public import Lean.Data.Json

/-! # Identifier and value codecs

Element and flow identifiers travel as plain strings, and a `Value` in the scenario contract's `variableValue`
form, and one compiled copy of the derived decoders' error wrapping (`mapErrorOnce`). Part of `Kernel.Codec`, which
re-exports it.
-/

public section

namespace Kernel.Codec

open Lean (Json FromJson ToJson fromJson? toJson)

universe u v w

/-- `Except.mapError` as compiled code runs it. A derived decoder names the field in the refusal of each field it reads
through `Except.mapError` (`Lean/Elab/Deriving/FromToJson.lean:103` of v4.34.1), which is always inlined, so each field of
each decoder held its own copy: on 2026-12-25 the decoder of `ProfileOptions` alone was 12,448 lines of generated C. -/
@[noinline] def mapErrorOnce {ε : Type u} {ε' : Type v} {α : Type w} (f : ε → ε') : Except ε α → Except ε' α
  | .error refusal => .error (f refusal)
  | .ok value => .ok value

-- guard-exception(6): the compiler takes a replacement only with its proof, and applies it only where it is imported
@[csimp] theorem mapError_eq_mapErrorOnce : @Except.mapError = @mapErrorOnce := by
  funext ε ε' α f result
  cases result <;> rfl

instance : ToJson ElementId := ⟨fun id => Json.str id.value⟩
instance : FromJson ElementId := ⟨fun json => (ElementId.mk ·) <$> json.getStr?⟩
instance : ToJson FlowId := ⟨fun id => Json.str id.value⟩
instance : FromJson FlowId := ⟨fun json => (FlowId.mk ·) <$> json.getStr?⟩

/-- An Integer's optional `carrier` member: absent is `unknown`, and `unknown` itself has no name, so the wire spells
each class one way. -/
def intClassOf (json : Json) : Except String IntClass :=
  match json.getObjVal? "carrier" with
  | .error _ => pure .unknown
  | .ok name => do
    match ← name.getStr? with
    | "integer" => pure .integer
    | "long" => pure .long
    | "short" => pure .short
    | other => throw s!"unknown integer carrier {other}"

/-- A null's optional `type` member and, for an Integer type, its optional `carrier`: absent is the untyped null. A
member the type does not take is refused by strict decoding, which re-encodes the value. -/
def nullTypeOf (json : Json) : Except String NullType :=
  match json.getObjVal? "type" with
  | .error _ => pure .untyped
  | .ok name => do
    match ← name.getStr? with
    | "boolean" => pure .boolean
    | "integer" => .int <$> intClassOf json
    | "double" => pure .double
    | "string" => pure .string
    | "date" => pure .date
    | other => throw s!"unknown null type {other}"

/-- The members a typed null adds: `type`, then an Integer type's `carrier`. -/
def nullTypeMembers (type : NullType) : List (String × Json) :=
  match type.wireName with
  | none => []
  | some (name, carrier) => ("type", Json.str name) :: carrier.toList.map fun carrier => ("carrier", Json.str carrier)

/-- An opaque value's `type` member. -/
def opaqueTypeOf (json : Json) : Except String OpaqueType := do
  match ← json.getObjValAs? String "type" with
  | "file" => pure .file
  | "bytes" => pure .bytes
  | "json" => pure .json
  | "xml" => pure .xml
  | other => throw s!"unknown opaque type {other}"

partial def valueToJson : Value → Json
  | .null type => Json.mkObj ([("kind", Json.str "null")] ++ nullTypeMembers type)
  | .bool value => Json.mkObj [("kind", "boolean"), ("value", toJson value)]
  | .int value carrier =>
    Json.mkObj ([("kind", Json.str "integer"), ("value", toJson value)] ++
      carrier.wireName.toList.map fun name => ("carrier", Json.str name))
  | .decimal coefficient scale =>
    Json.mkObj [("kind", "decimal"), ("coefficient", toString coefficient), ("scale", toJson scale)]
  | .double value => Json.mkObj [("kind", "double"), ("bits", toString value.bits)]
  | .date epochMs => Json.mkObj [("kind", "date"), ("epochMs", toString epochMs)]
  | .string value => Json.mkObj [("kind", "string"), ("value", Json.str value)]
  | .stringList items => Json.mkObj [("kind", "stringList"), ("value", toJson items)]
  | .list items => Json.mkObj [("kind", "list"), ("value", Json.arr (items.map valueToJson).toArray)]
  | .map entries =>
    Json.mkObj [("kind", "map"), ("value", Json.arr (entries.map fun (name, value) =>
      Json.mkObj [("name", Json.str name), ("value", valueToJson value)]).toArray)]
  | .opaque value =>
    Json.mkObj [("kind", "opaque"), ("type", Json.str value.type.wireName), ("digest", Json.str value.digest),
      ("size", toJson value.size)]

/-- The bound of a wire number: TypeScript reads a JSON number as a double, exact only up to `2^53 − 1`, and its
decoders refuse a larger magnitude. These instances outrank Lean's own `FromJson Nat` and `FromJson Int`, so every
decode that reaches a number through `FromJson` (the derived IL decoders, `getObjValAs?` and `fromJson?`) refuses it
too and both kernels decode the same wire; a raw `Json.getNat?` or `Json.getInt?` would bypass them, which guard 11 refuses. -/
def maxSafeInteger : Nat := 9007199254740991

instance (priority := high) boundedNat : FromJson Nat := ⟨fun json => do
  -- guard-exception(11): the bounded decoder itself reads the raw number.
  let value ← json.getNat?
  if value ≤ maxSafeInteger then pure value else throw s!"Natural number expected, got {value}"⟩

instance (priority := high) boundedInt : FromJson Int := ⟨fun json => do
  -- guard-exception(11): the bounded decoder itself reads the raw number.
  let value ← json.getInt?
  if value.natAbs ≤ maxSafeInteger then pure value else throw s!"Integer expected, got {value}"⟩

/-- The refusal of a name-value list, a binding list or a Map value's entries, that repeats a name or breaks the wire
contract's canonical order, strictly ascending by Unicode scalar value, which is `String`'s order (`contracts/README.md`,
#152). Strict decoding cannot see it: such a list re-encodes to its own text. -/
def bindingOrder : String := "codec.bindingOrder"

/-- The refusal of a Double no `Value` can hold (`KeptDouble`). The value is unreadable input like any other a decoder
refuses; its own code and text only say that sending it again fails again. -/
def valueOutsideDomain : String := "codec.valueOutsideDomain"

/-- Whether a JSON number lies beyond ±`maxSafeInteger`. A scale above the mantissa's binary logarithm leaves less than one,
so `10 ^ exponent` is computed only where the number's own text is about as long. -/
def beyondSafeInteger (number : Lean.JsonNumber) : Bool :=
  let magnitude := number.mantissa.natAbs
  decide (number.exponent ≤ magnitude.log2) && decide (magnitude > maxSafeInteger * 10 ^ number.exponent)

/-- An Integer value's number: one beyond the range a value may hold is refused as such, apart from the malformed, with
or without a fraction, since the TypeScript reader sees it rounded. For the same reason the text names no number. -/
def integerNumber (json : Json) : Except String Int := do
  if let .num number := json then
    if beyondSafeInteger number then
      throw s!"{valueOutsideDomain}: the integer cannot be represented; sending it again fails again"
  -- guard-exception(11): the bounded decoder of an Integer value reads the raw number.
  json.getInt?

/-- Whether `names` strictly ascend. -/
def namesAscend : List String → Bool
  | first :: second :: rest => decide (first < second) && namesAscend (second :: rest)
  | _ => true

/-- `entries`, refused under `bindingOrder` unless their names strictly ascend. -/
def canonicalEntries {α : Type} (entries : List (String × α)) : Except String (List (String × α)) :=
  if namesAscend (entries.map (·.1)) then pure entries
  else throw s!"{bindingOrder}: a name-value list repeats a name or breaks canonical order"

/-- The Int a wire text spells in its one spelling, the contract's pattern `^(0|-?[1-9][0-9]*)$`, as `toString` writes it.
`String.toInt?` alone also reads `007`, `-0` and `1_0`, and two spellings of one value would give one document two
digests. -/
def canonicalInt? (text : String) : Option Int :=
  text.toInt?.filter fun value => toString value == text

partial def valueFromJson (json : Json) : Except String Value := do
  match ← json.getObjValAs? String "kind" with
  | "null" => .null <$> nullTypeOf json
  | "boolean" => .bool <$> json.getObjValAs? Bool "value"
  | "integer" => do
    let value ← integerNumber (← json.getObjVal? "value")
    let carrier ← intClassOf json
    if carrier.inRange value then pure (.int value carrier) else throw s!"integer {value} outside its carrier's range"
  | "decimal" =>
    let coefficient ← json.getObjValAs? String "coefficient"
    match canonicalInt? coefficient with
    | some value => .decimal value <$> json.getObjValAs? Nat "scale"
    | none => throw s!"invalid decimal coefficient {coefficient}"
  | "double" =>
    let bits ← json.getObjValAs? String "bits"
    match canonicalInt? bits with
    | some value =>
      if 0 ≤ value && value < 2 ^ 64 then
        match KeptDouble.of? value.toNat.toUInt64 with
        | some kept => pure (.double kept)
        | none => throw s!"{valueOutsideDomain}: the number with the bits {bits} cannot be represented; sending it again fails again"
      else throw s!"invalid double bits {bits}"
    | none => throw s!"invalid double bits {bits}"
  | "date" =>
    let epochMs ← json.getObjValAs? String "epochMs"
    match canonicalInt? epochMs with
    | some value => if -2 ^ 63 ≤ value && value < 2 ^ 63 then pure (.date value) else throw s!"invalid date {epochMs}"
    | none => throw s!"invalid date {epochMs}"
  | "string" => .string <$> json.getObjValAs? String "value"
  | "stringList" => .stringList <$> json.getObjValAs? (List String) "value"
  | "list" => do
    let items ← json.getObjValAs? (Array Json) "value"
    .list <$> (items.toList.mapM valueFromJson)
  | "map" => do
    let entries ← json.getObjValAs? (Array Json) "value"
    .map <$> (canonicalEntries (← entries.toList.mapM fun entry => do
      pure (← entry.getObjValAs? String "name", ← valueFromJson (← entry.getObjVal? "value"))))
  | "opaque" => do
    let type ← opaqueTypeOf json
    pure (.opaque { type, digest := ← json.getObjValAs? String "digest", size := ← json.getObjValAs? Nat "size" })
  | other => throw s!"unknown value kind {other}"

instance : ToJson Value := ⟨valueToJson⟩
instance : FromJson Value := ⟨valueFromJson⟩

end Kernel.Codec
