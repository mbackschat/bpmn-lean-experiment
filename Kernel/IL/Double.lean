module

public import Kernel.IL.Types

/-! # Java's `double`

What Java computes with a `double` and how it writes and reads one: the arithmetic JUEL applies to a `Double`
(`NumberOperations`), its conversions from and to a `BigDecimal`, `Double.valueOf(String)` and `Double.toString`. A
double is its IEEE 754 binary64 bit pattern, as `Value.double` holds it, and every rule computes the exact result over
integers and rounds it once, in `ofRatio`. Lean's `Float` would compute the same numbers, but it is opaque: that both
kernels agree would be an assumption, and no proof could evaluate a result.

The rules are Java 21's, which the profile pins: arithmetic is IEEE 754 with ties to even (JLS 21 §15.4, strict since
Java 17, JEP 306), and `Double.toString` writes the shortest decimal since JDK 19 (JDK-4511638), so an older JVM writes
some doubles differently. Every NaN result is the one pattern `nan`, as `Double.doubleToLongBits` gives it, because a
processor chooses the bits of its own.
-/

public section

namespace Kernel.Double

/-- The pattern `Double.doubleToLongBits` gives every NaN. -/
def nan : UInt64 := 0x7ff8000000000000

/-- The magnitude bits of an infinity, one above the largest finite double's. -/
def infinityBits : Nat := 0x7ff0000000000000

/-- A Decimal or a Double read from a text of more digits, or a Decimal at a scale beyond this, is a kernel limit: exact
arithmetic on it is unbounded work. -/
def decimalBound : Int := 4096

/-- Whether the double is a number, neither an infinity nor a NaN. -/
def finiteDouble (bits : UInt64) : Bool := bits &&& 0x7fffffffffffffff < 0x7ff0000000000000

/-- `± significand × 2^exponent`. -/
structure Finite where
  negative : Bool
  significand : Nat
  exponent : Int

inductive Decoded where
  | nan
  | infinite (negative : Bool)
  | finite (value : Finite)

def encode (negative : Bool) (magnitude : Nat) : UInt64 :=
  (if negative then 2 ^ 63 + magnitude else magnitude).toUInt64

def infinity (negative : Bool) : UInt64 := encode negative infinityBits

/-- The double `bits` spell. A subnormal has the exponent of the smallest normal and no implicit bit. -/
def decode (bits : UInt64) : Decoded :=
  let negative := bits.toNat ≥ 2 ^ 63
  let magnitude := bits.toNat % 2 ^ 63
  let field : Nat := magnitude / 2 ^ 52
  let fraction := magnitude % 2 ^ 52
  if field == 2047 then (if fraction == 0 then .infinite negative else .nan)
  else if field == 0 then .finite { negative, significand := fraction, exponent := -1074 }
  else .finite { negative, significand := 2 ^ 52 + fraction, exponent := (field : Int) - 1075 }

/-- `value × 2^places`, for `places` that are not negative; otherwise `value`. -/
def raised (value : Nat) (places : Int) : Nat := value <<< places.toNat

/-- The double nearest `numerator / denominator` (`denominator > 0`), of two equally near the one with an even
significand: the one rounding of this module. A quotient below half the smallest double gives a zero of its sign, and one
from half a step above the largest double an infinity. -/
def ofRatio (negative : Bool) (numerator denominator : Nat) : UInt64 :=
  if numerator == 0 then encode negative 0
  else
    let estimate : Int := (numerator.log2 : Int) - denominator.log2
    let leading := if raised numerator (-estimate) ≥ raised denominator estimate then estimate else estimate - 1
    -- 53 bits from the leading one, but never below the one exponent every subnormal has.
    let exponent := max (leading - 52) (-1074)
    let dividend := raised numerator (-exponent)
    let divisor := raised denominator exponent
    let quotient := dividend / divisor
    let doubledRest := 2 * (dividend % divisor)
    let significand :=
      if doubledRest > divisor || (doubledRest == divisor && quotient % 2 == 1) then quotient + 1 else quotient
    -- The implicit bit of a normal significand raises the exponent field by one, and so does a carry out of 53 bits.
    encode negative (min infinityBits ((exponent + 1074).toNat * 2 ^ 52 + significand))

/-- The double nearest `significand × 2^exponent`. -/
def ofDyadic (negative : Bool) (significand : Nat) (exponent : Int) : UInt64 :=
  ofRatio negative (raised significand exponent) (raised 1 (-exponent))

/-- The double nearest `coefficient × base^exponent`, for the bases 2 and 10. A text may name any exponent, so one that
settles the answer does so before its power is built. `leading` rounds both logarithms down, so it bounds the number from
one side only, by the exponent's sign: at least `2^leading` for one that is not negative, which can prove an infinity,
and below `2^(leading + 1)` for a negative one, which can prove a zero. Past both exits the power is short: its exponent
is at most 1100, or its bits are at most a constant more than 4/3 of the coefficient's. -/
def ofPower (negative : Bool) (coefficient base : Nat) (exponent : Int) : UInt64 :=
  let leading : Int := coefficient.log2 + base.log2 * exponent
  if coefficient == 0 || (exponent < 0 && leading < -1100) then encode negative 0
  else if exponent ≥ 0 && leading > 1100 then infinity negative
  else ofRatio negative (coefficient * base ^ exponent.toNat) (base ^ (-exponent).toNat)

/-! ## Arithmetic (`NumberOperations`; JLS 21 §15.15.4, §15.17, §15.18.2) -/

def negateDouble (bits : UInt64) : UInt64 :=
  match decode bits with
  | .nan => nan
  | .infinite negative => infinity !negative
  | .finite _ => bits ^^^ 0x8000000000000000

/-- `value` in units of `2^exponent`, for an exponent no greater than its own. -/
def inUnits (value : Finite) (exponent : Int) : Int :=
  let magnitude : Int := raised value.significand (value.exponent - exponent)
  if value.negative then -magnitude else magnitude

/-- An exact zero sum is `-0.0` only of two negative zeros. -/
def addDoubles (left right : UInt64) : UInt64 :=
  match decode left, decode right with
  | .nan, _ | _, .nan => nan
  | .infinite a, .infinite b => if a == b then infinity a else nan
  | .infinite a, .finite _ => infinity a
  | .finite _, .infinite b => infinity b
  | .finite a, .finite b =>
    let exponent := min a.exponent b.exponent
    let sum := inUnits a exponent + inUnits b exponent
    if sum == 0 then encode (a.negative && b.negative) 0 else ofDyadic (sum < 0) sum.natAbs exponent

def subtractDoubles (left right : UInt64) : UInt64 := addDoubles left (negateDouble right)

def multiplyDoubles (left right : UInt64) : UInt64 :=
  match decode left, decode right with
  | .nan, _ | _, .nan => nan
  | .infinite a, .infinite b => infinity (a != b)
  | .infinite a, .finite b => if b.significand == 0 then nan else infinity (a != b.negative)
  | .finite a, .infinite b => if a.significand == 0 then nan else infinity (a.negative != b)
  | .finite a, .finite b =>
    ofDyadic (a.negative != b.negative) (a.significand * b.significand) (a.exponent + b.exponent)

def divideDoubles (left right : UInt64) : UInt64 :=
  match decode left, decode right with
  | .nan, _ | _, .nan => nan
  | .infinite _, .infinite _ => nan
  | .infinite a, .finite b => infinity (a != b.negative)
  | .finite a, .infinite b => encode (a.negative != b) 0
  | .finite a, .finite b =>
    let negative := a.negative != b.negative
    if b.significand == 0 then (if a.significand == 0 then nan else infinity negative)
    else
      let exponent := a.exponent - b.exponent
      ofRatio negative (raised a.significand exponent) (raised b.significand (-exponent))

/-- Java's `%`: the exact remainder of the quotient truncated toward zero, with the dividend's sign, a zero included
(JLS 21 §15.17.3); not IEEE 754's `remainder`, whose quotient is rounded to nearest. -/
def remainderDoubles (left right : UInt64) : UInt64 :=
  match decode left, decode right with
  | .nan, _ | _, .nan | .infinite _, _ => nan
  | .finite _, .infinite _ => left
  | .finite a, .finite b =>
    if b.significand == 0 then nan
    else
      let exponent := min a.exponent b.exponent
      let rest := raised a.significand (a.exponent - exponent) % raised b.significand (b.exponent - exponent)
      ofDyadic a.negative rest exponent

/-- The order of Java's `<` and `>`: none beside a NaN, and the two zeros are equal, which `Double.equals`, equality of
bits, tells apart. -/
def orderDoubles? (left right : UInt64) : Option Ordering :=
  match decode left, decode right with
  | .nan, _ | _, .nan => none
  | .infinite a, .infinite b => some (if a == b then .eq else if a then .lt else .gt)
  | .infinite a, .finite _ => some (if a then .lt else .gt)
  | .finite _, .infinite b => some (if b then .gt else .lt)
  | .finite a, .finite b =>
    let exponent := min a.exponent b.exponent
    some (compare (inUnits a exponent) (inUnits b exponent))

/-! ## `BigDecimal` -/

/-- `BigDecimal.doubleValue`, and `Long.doubleValue` at scale 0. A `BigDecimal` has no negative zero. -/
def doubleOfDecimal (coefficient scale : Int) : UInt64 :=
  ofPower (coefficient < 0) coefficient.natAbs 10 (-scale)

/-- `significand × 2^-places` with factors of two cancelled while `places` last. -/
def cancelled (significand : Nat) : Nat → Nat × Nat
  | 0 => (significand, 0)
  | places + 1 => if significand % 2 == 0 then cancelled (significand / 2) places else (significand, places + 1)

/-- `new BigDecimal(double)` as coefficient and scale: the double's exact value, at the least scale that holds it, or
none for an infinity or a NaN, on which Java throws `NumberFormatException`. -/
def decimalOfDouble? (bits : UInt64) : Option (Int × Int) :=
  match decode bits with
  | .nan | .infinite _ => none
  | .finite value =>
    let (significand, scale) := cancelled (raised value.significand value.exponent) (-value.exponent).toNat
    let coefficient : Int := significand * 5 ^ scale
    some (if value.negative then -coefficient else coefficient, scale)

/-- The double as a whole number of a signed Java type whose least value is `-bound`, as `longValue` (`2^63`) and
`intValue` (`2^31`) give it: cut toward zero and held at the type's bounds, a NaN 0. -/
def wholeOfDouble (bits : UInt64) (bound : Nat) : Int :=
  match decode bits with
  | .nan => 0
  | .infinite negative => if negative then -(bound : Int) else (bound : Int) - 1
  | .finite value =>
    let magnitude := raised value.significand value.exponent / raised 1 (-value.exponent)
    if value.negative then -((min magnitude bound : Nat) : Int) else ((min magnitude (bound - 1) : Nat) : Int)

/-! ## `Double.valueOf(String)` -/

def isHex (char : Char) : Bool := char.isDigit || ('a' ≤ char && char ≤ 'f') || ('A' ≤ char && char ≤ 'F')

def hexDigit (char : Char) : Nat :=
  if char.isDigit then char.toNat - '0'.toNat else 10 + (char.toNat - (if 'a' ≤ char then 'a' else 'A').toNat)

/-- A hexadecimal floating literal as its digits and a power of two; its binary exponent is required. -/
def hexNumeral? : List Char → Option (List Char × Int)
  | '0' :: marker :: chars =>
    let (whole, afterWhole) := digitRun chars isHex
    let (fraction, rest) := fractionRun afterWhole isHex
    if (marker != 'x' && marker != 'X') || (whole.isEmpty && fraction.isEmpty) then none
    else match rest with
      | power :: tail =>
        if power != 'p' && power != 'P' then none
        else (signedDigits? tail).map fun exponent => (whole ++ fraction, exponent - 4 * fraction.length)
      | [] => none
  | _ => none

/-- A text `Double.valueOf` accepts, read but not converted: a NaN, an infinity, or digits, as written, before a power of
ten or of two. -/
inductive DoubleNumeral where
  | nan
  | infinite (negative : Bool)
  | decimal (negative : Bool) (digits : List Char) (exponent : Int)
  | hexadecimal (negative : Bool) (digits : List Char) (exponent : Int)

/-- What `Double.valueOf(String)` reads: the text between blanks, an optional sign, then `NaN`, `Infinity`, or a decimal
or hexadecimal floating literal that may end in a type suffix; none where Java throws `NumberFormatException`. Unlike
`Long.valueOf` it reads ASCII digits only. -/
def doubleNumeral? (text : String) : Option DoubleNumeral :=
  let (negative, body) := unsign (javaTrim text.toList)
  if body == "NaN".toList then some .nan
  else if body == "Infinity".toList then some (.infinite negative)
  else
    let numeral := match body.getLast? with
      | some suffix => if ['f', 'F', 'd', 'D'].contains suffix then body.dropLast else body
      | none => body
    match decimalNumeral? numeral, hexNumeral? numeral with
    | some (digits, exponent), _ => some (.decimal negative digits exponent)
    | none, some (digits, exponent) => some (.hexadecimal negative digits exponent)
    | none, none => none

/-- How many digits the text writes before its exponent, every zero included: the work of `DoubleNumeral.nearest` grows
with them. -/
def DoubleNumeral.digitCount : DoubleNumeral → Nat
  | .nan | .infinite _ => 0
  | .decimal _ digits _ | .hexadecimal _ digits _ => digits.length

/-- The double nearest the number the text spells. -/
def DoubleNumeral.nearest : DoubleNumeral → UInt64
  | .nan => Double.nan
  | .infinite negative => infinity negative
  | .decimal negative digits exponent => ofPower negative (decimalNumber digits) 10 exponent
  | .hexadecimal negative digits exponent =>
    ofPower negative (digits.foldl (fun total char => total * 16 + hexDigit char) 0) 2 exponent

/-- `Double.valueOf(String)`, or none where Java throws `NumberFormatException`. -/
def doubleOfText? (text : String) : Option UInt64 := (doubleNumeral? text).map (·.nearest)

/-! ## `Double.toString` -/

/-- The multiple of `10^exponent`, as a count of that power, that lies nearest the double `value`, of two equally near
the even one, and whether a multiple beside `value` rounds to it: then the first component is the nearest that does. The
decimals that round to `value` reach half a step to either side, both ends included when the significand is even; below a
power of two the step is half as long. Everything is counted in quarters of the step above `value`. -/
def multiple (value : Finite) (exponent : Int) : Nat × Bool :=
  let quarter := value.exponent - 2
  let scaled (quarters : Nat) : Nat := raised quarters quarter * 10 ^ (-exponent).toNat
  let unit := raised 1 (-quarter) * 10 ^ exponent.toNat
  let middle := scaled (4 * value.significand)
  let low := scaled (4 * value.significand - if value.significand == 2 ^ 52 && value.exponent > -1074 then 1 else 2)
  let high := scaled (4 * value.significand + 2)
  let below := middle / unit
  let rounds (count : Nat) : Bool :=
    if value.significand % 2 == 0 then low ≤ count * unit && count * unit ≤ high
    else low < count * unit && count * unit < high
  let nearest := match compare (2 * middle) ((2 * below + 1) * unit) with
    | .lt => below
    | .gt => below + 1
    | .eq => below + below % 2
  match rounds below, rounds (below + 1) with
  | true, true => (nearest, true)
  | true, false => (below, true)
  | false, true => (below + 1, true)
  | false, false => (nearest, false)

/-- The first multiple that rounds to `value` (`multiple`), from `10^exponent` down over at most `further` finer
powers, as its count and its power of ten. -/
def shortest (value : Finite) (exponent : Int) : Nat → Nat × Int
  | 0 => ((multiple value exponent).1, exponent)
  | further + 1 =>
    let (count, rounds) := multiple value exponent
    if rounds then (count, exponent) else shortest value (exponent - 1) further

/-- The power of ten `10^n ≤ numerator / denominator < 10^(n + 1)`, for a positive quotient. -/
def decimalMagnitude (numerator denominator : Nat) : Int :=
  let estimate : Int := ((toString numerator).length : Int) - (toString denominator).length
  if numerator * 10 ^ (-estimate).toNat ≥ denominator * 10 ^ estimate.toNat then estimate else estimate - 1

/-- `count × 10^exponent` in Java's form: plain with a digit on both sides of the point from `10^-3` to below `10^7`,
else one digit before the point, at least one after it, and the exponent. -/
def layout (count : Nat) (exponent : Int) : String :=
  let digits := (toString count).toList
  -- The point stands after this many digits.
  let point := digits.length + exponent
  let kept := (digits.reverse.dropWhile (· == '0')).reverse
  let after (rest : List Char) : List Char := if rest.isEmpty then ['0'] else rest
  String.ofList (
    if point ≤ -3 || point > 7 then
      kept.take 1 ++ '.' :: after (kept.drop 1) ++ 'E' :: (toString (point - 1)).toList
    else if point ≤ 0 then '0' :: '.' :: List.replicate (-point).toNat '0' ++ kept
    else
      kept.take point.toNat ++ List.replicate (point.toNat - kept.length) '0' ++ '.' :: after (kept.drop point.toNat))

/-- The decimal `Double.toString` writes for a `value` other than zero, as a count of a power of ten: of the decimals
that round to it, the shortest one, where one digit counts as two, so that a second digit is spent on coming nearer; of
several the nearest. Seventeen digits always suffice: at `10^n ≤ value` their half step, `10^(n - 16) / 2`, is below a
quarter of the step above a power of two, `2^-54` of it, and below half of any other step, more than `2^-54` of the
number. -/
def writtenCount (value : Finite) : Nat × Int :=
  shortest value (decimalMagnitude (raised value.significand value.exponent) (raised 1 (-value.exponent)) - 1) 15

/-- The number `Double.toString` writes, as `count × 10^exponent`, or none for an infinity or a NaN: what Scala's
`BigDecimal(double)` holds, where `new BigDecimal(double)` holds `decimalOfDouble?`. -/
def writtenDecimal? (bits : UInt64) : Option (Int × Int) :=
  match decode bits with
  | .nan | .infinite _ => none
  | .finite value =>
    if value.significand == 0 then some (0, 0)
    else
      let (count, exponent) := writtenCount value
      some (if value.negative then -(count : Int) else (count : Int), exponent)

/-- `Double.toString`. -/
def textOfDouble (bits : UInt64) : String :=
  match decode bits with
  | .nan => "NaN"
  | .infinite negative => if negative then "-Infinity" else "Infinity"
  | .finite value =>
    let sign := if value.negative then "-" else ""
    if value.significand == 0 then sign ++ "0.0"
    else
      let (count, exponent) := writtenCount value
      sign ++ layout count exponent

end Kernel.Double
