module

/-! # Java's lexical rules for text

The one place each Java text rule the kernel reproduces is stated, so the sites that read text as a number or
a list share one reading: expressions, Multi-Instance counts, decisions and User Task fields, both where admission
checks a literal and where a step reads an evaluated value. Every rule covers ASCII text only: Java reads digits
through `Character.digit`, which also accepts other Unicode digits, so a caller first refuses non-ASCII text with
`isAscii` and its own stable code. Part of `Kernel.IL.Types`, which re-exports it.
-/

public section

namespace Kernel

/-- Java `int` (`Integer.MIN_VALUE` to `Integer.MAX_VALUE`): the range of `Integer.parseInt`, of a DMN `integer` value
(`IntegerDataTypeTransformer.java:32-44`) and of a Multi-Instance count CIB reads through `intValue`. -/
def withinJavaInt (value : Int) : Bool := decide (-2147483648 ≤ value) && decide (value ≤ 2147483647)

def isAscii (text : String) : Bool := text.toList.all fun char => decide (char.toNat < 128)

/-- The sign of `Integer.parseInt`, `Long.parseLong` and `new BigDecimal(String)`: at most one leading `-` or `+`,
reported as whether the value is negative, then the rest. -/
def unsign : List Char → Bool × List Char
  | '-' :: rest => (true, rest)
  | '+' :: rest => (false, rest)
  | rest => (false, rest)

/-- The grammar `Integer.parseInt` and `Long.parseLong` share, before their range: an optional sign and at least one
ASCII digit. -/
def signedDigits? (chars : List Char) : Option Int :=
  let (negative, body) := unsign chars
  if body.isEmpty || !body.all Char.isDigit then none
  else
    let magnitude : Int := body.foldl (fun total char => total * 10 + (char.toNat - '0'.toNat)) 0
    some (if negative then -magnitude else magnitude)

/-- `Integer.parseInt` over ASCII text: `signedDigits?` within Java's `int`. -/
def parseJavaInt? (text : String) : Option Int :=
  (signedDigits? text.toList).filter withinJavaInt

/-- `Long.parseLong` over ASCII text: `signedDigits?` within Java's `long`. -/
def parseJavaLong? (text : String) : Option Int :=
  (signedDigits? text.toList).filter fun value => decide (-9223372036854775808 ≤ value) && decide (value ≤ 9223372036854775807)

/-- A JUEL integer literal: digits only, since a leading minus is the unary operator, within `Long.valueOf`'s range
(`Parser.java:140`); unlike `signedDigits?` it refuses a sign. -/
def integerLexeme? (digits : String) : Option Int :=
  if digits.isEmpty || !digits.all Char.isDigit then none
  else
    let value : Int := digits.foldl (fun total char => total * 10 + (char.toNat - '0'.toNat)) 0
    if value ≤ 9223372036854775807 then some value else none

/-- Java `String.trim`: strip characters up to U+0020 at both ends. -/
def javaTrim (chars : List Char) : List Char :=
  let blank (char : Char) : Bool := char.toNat ≤ 0x20
  ((chars.dropWhile blank).reverse.dropWhile blank).reverse

/-- Digits, then the rest. -/
def digitRun (chars : List Char) (digit : Char → Bool) : List Char × List Char :=
  (chars.takeWhile digit, chars.dropWhile digit)

/-- An optional point and its digits, then the rest. -/
def fractionRun (chars : List Char) (digit : Char → Bool) : List Char × List Char :=
  match chars with
  | '.' :: rest => digitRun rest digit
  | rest => ([], rest)

/-- The unsigned number `new BigDecimal(String)` and `Double.valueOf` share, as its digits and a power of ten: ASCII
digits with at most one point and at least one digit, then an optional exponent. The digits are as written, every zero
included, so that a caller can refuse a long text before it computes their number. -/
def decimalNumeral? (chars : List Char) : Option (List Char × Int) :=
  let (whole, afterWhole) := digitRun chars Char.isDigit
  let (fraction, rest) := fractionRun afterWhole Char.isDigit
  let exponent? : Option Int := match rest with
    | [] => some 0
    | marker :: tail => if marker == 'e' || marker == 'E' then signedDigits? tail else none
  if whole.isEmpty && fraction.isEmpty then none
  else exponent?.map fun exponent => (whole ++ fraction, exponent - fraction.length)

/-- The number ASCII digits spell in base ten. -/
def decimalNumber (digits : List Char) : Nat :=
  digits.foldl (fun total char => total * 10 + (char.toNat - '0'.toNat)) 0

/-- A User Task priority's text as the kernel reads it: `Integer.parseInt` (`TaskDecorator#initializeTaskPriority`)
without the leading `+` Java also reads, which the kernel refuses rather than carries, for a literal and an evaluated
text alike. -/
def taskPriority? (text : String) : Option Int :=
  if text.startsWith "+" then none else parseJavaInt? text

/-- Java regex `\s`: space, tab, line feed, vertical tab, form feed and carriage return; Java reads no other
whitespace there without `UNICODE_CHARACTER_CLASS`. -/
def regexSpace (char : Char) : Bool :=
  char == ' ' || char == '\t' || char == '\n' || char == '\x0B' || char == '\x0C' || char == '\r'

/-- `String.split("[\\s]*,[\\s]*")`, which CIB applies to a candidate's String value (`TaskDecorator.java:204-206`):
every comma separates, taking the `regexSpace` run on each side with it; a text without a comma is its one entry, the
empty text included; trailing empty entries are dropped and a leading one kept, since no match is empty. -/
def candidateSplit (text : String) : List String :=
  match text.toList.splitOn ',' with
  | [whole] => [String.ofList whole]
  | pieces =>
    let last := pieces.length - 1
    let entries := pieces.zipIdx.map fun (piece, index) =>
      let piece := if index == 0 then piece else piece.dropWhile regexSpace
      String.ofList (if index == last then piece else (piece.reverse.dropWhile regexSpace).reverse)
    (entries.reverse.dropWhile String.isEmpty).reverse

end Kernel
