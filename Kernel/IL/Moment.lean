module

/-! # Instants and the calendar

Instants as milliseconds after `1970-01-01T00:00:00Z`, the calendar steps that move them, and the ISO 8601 texts that name
them. Every computation is over UTC: no time-zone data enters the kernel, and no function here reads a clock, so a caller
that counts from now passes the input's logical time (CIB-CFG-0013). `Kernel.IL.Timer` classifies a Timer's lexeme with
these readers; a User Task's due and follow-up date has its own reading here, because CIB resolves it through Joda
(`DueDateBusinessCalendar.java:42-60`) and a Timer's duration through the JDK.
-/

public section

namespace Kernel.Moment

/-- Java's `Integer.MAX_VALUE`. -/
def maxComponent : Nat := 2147483647

def msPerDay : Nat := 86400000

/-! ## Calendar -/

def leap (year : Nat) : Bool := year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)

def daysInMonth (year month : Nat) : Nat :=
  match month with
  | 2 => if leap year then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- Days from the epoch to a proleptic Gregorian date of a year from 1 (H. Hinnant's `days_from_civil`). -/
def daysFromCivil (year month day : Nat) : Int :=
  let y := if month ≤ 2 then year - 1 else year
  let era := y / 400
  let yoe := y - era * 400
  let mp := if month > 2 then month - 3 else month + 9
  let doy := (153 * mp + 2) / 5 + day - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  (era * 146097 + doe : Nat) - 719468

/-- The date of a day counted from the epoch (H. Hinnant's `civil_from_days`). -/
def civilFromDays (days : Nat) : Nat × Nat × Nat :=
  let z := days + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let day := doy - (153 * mp + 2) / 5 + 1
  let month := if mp < 10 then mp + 3 else mp - 9
  (if month ≤ 2 then yoe + era * 400 + 1 else yoe + era * 400, month, day)

/-! ## Lexical helpers -/

def digitsValue (digits : List Char) : Nat :=
  digits.foldl (fun value char => value * 10 + (char.toNat - '0'.toNat)) 0

/-- The leading digits and the rest. -/
def spanDigits (chars : List Char) : List Char × List Char :=
  (chars.takeWhile Char.isDigit, chars.dropWhile Char.isDigit)

/-- The milliseconds a fraction of at most three digits names. -/
def fractionMillis (fraction : List Char) : Nat :=
  digitsValue (fraction ++ List.replicate (3 - fraction.length) '0')

/-! ## Instants -/

/-- Whether an instant's UTC year has the four digits its text needs, from 1 to 9999. -/
def withinYears (ms : Int) : Bool := -62135596800000 ≤ ms && ms ≤ 253402300799999

/-- Whole days of 400-year cycles, 2,000 years, which make the day number of every year from 1 a natural one. -/
def shiftDays : Int := 730485

/-- The date an instant falls on, its year counted 2,000 too high (`shiftDays`), and the milliseconds after midnight. -/
def shiftedDate (ms : Int) : (Nat × Nat × Nat) × Int :=
  (civilFromDays (ms / msPerDay + shiftDays).toNat, ms % msPerDay)

/-- `count` calendar months added, the day clamped to the month it reaches; `none` outside the years 1 to 9999. -/
def addMonths (ms count : Int) : Option Int :=
  let ((year, month, day), rest) := shiftedDate ms
  let total := ((year * 12 + (month - 1) : Nat) : Int) + count
  if total < 2001 * 12 || total ≥ 12000 * 12 then none
  else
    let year := total.toNat / 12
    let month := total.toNat % 12 + 1
    some ((daysFromCivil year month (min day (daysInMonth year month)) - shiftDays) * msPerDay + rest)

/-- A field of a period, as Joda's `DateTime#plusYears` to `#plusMillis` name them. -/
inductive MomentUnit where
  | years | months | weeks | days | hours | minutes | seconds | millis
  deriving DecidableEq, Repr

/-- `count` of `unit` added to an instant, `none` outside the years 1 to 9999. In UTC every unit below a month is exact. A
sequence of steps is applied one by one, never summed first, since each step of months clamps its own day. -/
def stepMoment (ms : Int) (unit : MomentUnit) (count : Int) : Option Int :=
  let fixed (length : Int) : Option Int :=
    let moved := ms + count * length
    if withinYears moved then some moved else none
  match unit with
  | .years => addMonths ms (12 * count)
  | .months => addMonths ms count
  | .weeks => fixed (7 * msPerDay)
  | .days => fixed msPerDay
  | .hours => fixed 3600000
  | .minutes => fixed 60000
  | .seconds => fixed 1000
  | .millis => fixed 1

def zeroPadded (width value : Nat) : String :=
  let digits := toString value
  String.ofList (List.replicate (width - digits.length) '0') ++ digits

/-- An instant of a year from 1 to 9999 as Java's `Instant.toString` writes it: `YYYY-MM-DDTHH:MM:SSZ`, with three digits
of a fraction exactly when it has milliseconds. -/
def instantText (ms : Int) : String :=
  let ((year, month, day), rest) := shiftedDate ms
  let rest := rest.toNat
  let fraction := if rest % 1000 == 0 then "" else "." ++ zeroPadded 3 (rest % 1000)
  s!"{zeroPadded 4 (year - 2000)}-{zeroPadded 2 month}-{zeroPadded 2 day}T{zeroPadded 2 (rest / 3600000)}:" ++
    s!"{zeroPadded 2 (rest / 60000 % 60)}:{zeroPadded 2 (rest / 1000 % 60)}{fraction}Z"

/-! ## Date texts -/

/-- The characters an ISO 8601 date lexeme can contain. -/
def dateAlphabet (char : Char) : Bool := char.isDigit || "+-:.,TtZzWw".toList.contains char

/-- `chars` against `template`, where `d` is a digit and `T` either case of the designator. -/
def shaped (template : String) (chars : List Char) : Bool :=
  template.length == chars.length && (template.toList.zip chars).all fun (expected, char) =>
    match expected with
    | 'd' => char.isDigit
    | 'T' => char == 'T' || char == 't'
    | other => other == char

def fieldDigits (chars : List Char) (start count : Nat) : Nat := digitsValue ((chars.drop start).take count)

/-- The offset in minutes east of UTC, `none` when the zone designator is not `Z` or `±hh:mm`; malformed ranges
answer `some (none)`. -/
def offsetMinutes : List Char → Option (Option Int)
  | ['Z'] | ['z'] => some (some 0)
  | zone@(sign :: _ :: _ :: ':' :: _ :: _ :: []) =>
    if (sign == '+' || sign == '-') && shaped "+dd:dd" ('+' :: zone.drop 1) then
      let hours := fieldDigits zone 1 2
      let minutes := fieldDigits zone 4 2
      if hours > 23 || minutes > 59 then some none
      else some (some ((if sign == '-' then -1 else 1) * ((hours * 60 + minutes : Nat) : Int)))
    else none
  | _ => none

/-- What a date text says: an instant, a form outside the subset (conforming ISO 8601 or read by Joda, but refused; a
text without a zone is one, since its instant depends on the engine's zone), or one Joda's parser certainly refuses. -/
inductive DateReading where
  | instant (ms : Int)
  | unread
  | malformed

/-- `YYYY-MM-DDTHH:MM:SS`, a fraction of at most three digits, and `Z` or an offset. -/
def readDate (chars : List Char) : DateReading :=
  match chars with
  | [] => .malformed
  | 'P' :: _ => .unread
  | _ =>
    if !chars.all dateAlphabet then .malformed
    else if !shaped "dddd-dd-ddTdd:dd:dd" (chars.take 19) then .unread
    else
      let rest := chars.drop 19
      let (fraction, zone) := match rest with
        | '.' :: more => spanDigits more
        | _ => ([], rest)
      let fractionOk := match rest with
        | '.' :: _ => !fraction.isEmpty
        | _ => true
      match fractionOk, offsetMinutes zone with
      | true, some (some offset) =>
        let (year, month, day) := (fieldDigits chars 0 4, fieldDigits chars 5 2, fieldDigits chars 8 2)
        let (hour, minute, second) := (fieldDigits chars 11 2, fieldDigits chars 14 2, fieldDigits chars 17 2)
        if month < 1 || month > 12 || day < 1 || day > daysInMonth year month || hour > 23 || minute > 59 ||
            second > 59 then .malformed
        else if fraction.length > 3 || year < 1 then .unread
        else
          .instant (daysFromCivil year month day * (msPerDay : Int) +
            ((hour * 3600000 + minute * 60000 + second * 1000 + fractionMillis fraction : Nat) : Int) - offset * 60000)
      | true, some none => .malformed
      | _, _ => .unread

/-! ## The dates of a decision table -/

/-- A small `t` or `z`, which `readDate` takes for Joda and neither FEEL nor `SimpleDateFormat` reads. -/
def smallDesignator (chars : List Char) : Bool := chars.any fun char => char == 't' || char == 'z'

/-- A FEEL `date and time` without a zone, read as UTC: `YYYY-MM-DDTHH:MM:SS` and a fraction of at most three digits.
feel-scala takes one without seconds and a date alone too (`FeelParser.scala`, `parseDateTime`); no table editor writes
them, and they are refused. -/
def localDateTime? (chars : List Char) : Option Int :=
  if smallDesignator chars then none
  else match readDate (chars ++ ['Z']) with
    | .instant ms => if withinYears ms then some ms else none
    | .unread | .malformed => none

/-- Whether the zone a text ends in is `Z` or an offset of at most 18 hours, Java's bound (`java.time.ZoneOffset`). -/
def javaOffset (chars : List Char) : Bool :=
  chars.getLast? == some 'Z' || fieldDigits chars (chars.length - 5) 2 * 60 + fieldDigits chars (chars.length - 2) 2 ≤ 1080

/-- A FEEL `date and time` with `Z` or an offset. -/
def zonedDateTime? (chars : List Char) : Option Int :=
  if smallDesignator chars then none
  else match readDate chars with
    | .instant ms => if javaOffset chars && withinYears ms then some ms else none
    | .unread | .malformed => none

/-- The first instant `SimpleDateFormat` counts in the Gregorian calendar, 1582-10-15T00:00:00Z. -/
def gregorianStart : Int := -12219292800000

/-- A text without the `Z` it ends in. -/
def withoutZ (chars : List Char) : List Char := if chars.getLast? == some 'Z' then chars.dropLast else chars

/-- A text a `date` column reads: the date and time of `SimpleDateFormat`'s pattern `yyyy-MM-dd'T'HH:mm:ss`
(`DateDataTypeTransformer.java:42`) in UTC. That parser ignores what follows the seconds, so only a `Z` and a fraction
of zeros may, which name the same instant. -/
def columnDateTime? (chars : List Char) : Option Int :=
  match localDateTime? (withoutZ chars) with
  | some ms => if ms % 1000 == 0 && gregorianStart ≤ ms then some ms else none
  | none => none

/-! ## The dates of a User Task -/

/-- A whole number within Java's `int`, negative by a leading `-`, and the rest. Joda reads at most ten digits. -/
def signedCount? (chars : List Char) : Option (Int × List Char) :=
  let (negative, unsigned) := match chars with
    | '-' :: rest => (true, rest)
    | _ => (false, chars)
  let (digits, rest) := spanDigits unsigned
  if digits.isEmpty || digits.length > 10 || digitsValue digits > maxComponent then none
  else some (if negative then -(digitsValue digits : Int) else digitsValue digits, rest)

/-- The period fields of `units` in their order, each optional, and the rest, which starts with whatever they left. -/
def periodFields : List (Char × MomentUnit) → List Char → List (MomentUnit × Int) × List Char
  | [], chars => ([], chars)
  | (designator, unit) :: units, chars =>
    match signedCount? chars with
    | some (count, found :: rest) =>
      if found == designator then
        let (fields, rest) := periodFields units rest
        ((unit, count) :: fields, rest)
      else periodFields units chars
    | _ => periodFields units chars

/-- The seconds of a period, whole or with a fraction of at most three digits, or nothing. A negative one with a fraction
is unread: which sign Joda gives the milliseconds then is not established. -/
def periodSeconds? (chars : List Char) : Option (List (MomentUnit × Int)) :=
  if chars.isEmpty then some []
  else
    match signedCount? chars with
    | some (count, ['S']) => some [(.seconds, count)]
    | some (count, '.' :: more) =>
      let (fraction, rest) := spanDigits more
      if rest == ['S'] && !fraction.isEmpty && fraction.length ≤ 3 && chars.head? != some '-' then
        some [(.seconds, count), (.millis, fractionMillis fraction)]
      else none
    | _ => none

/-- The fields of a period after `P`: years, months, weeks and days, then `T` and hours, minutes and seconds, at least one
field after each designator. -/
def periodSteps? (chars : List Char) : Option (List (MomentUnit × Int)) :=
  let (date, rest) := periodFields [('Y', .years), ('M', .months), ('W', .weeks), ('D', .days)] chars
  match rest with
  | [] => if date.isEmpty then none else some date
  | 'T' :: time =>
    let (clock, rest) := periodFields [('H', .hours), ('M', .minutes)] time
    match periodSeconds? rest with
    | some seconds => if (clock ++ seconds).isEmpty then none else some (date ++ clock ++ seconds)
    | none => none
  | _ => none

/-- A User Task's due or follow-up date as its text states it, before the task opens. -/
inductive TaskDate where
  | instant (ms : Int)
  | after (steps : List (MomentUnit × Int))

/-- The texts the kernel reads of those `DueDateBusinessCalendar#resolveDuedate` does: a period from now, whose fields
Joda adds one by one from the largest, and a date with a zone. Every other text is `none`, whether CIB reads it or not. -/
def taskDate? (text : String) : Option TaskDate :=
  match text.toList with
  | 'P' :: fields => (periodSteps? fields).map .after
  | chars =>
    match readDate chars with
    | .instant ms => if withinYears ms then some (.instant ms) else none
    | .unread | .malformed => none

/-- The instant of a date of a task that opens at `nowMs`; `none` outside the years 1 to 9999. -/
def resolveTaskDate (nowMs : Int) : TaskDate → Option Int
  | .instant ms => some ms
  | .after steps => steps.foldlM (fun ms (unit, count) => stepMoment ms unit count) nowMs

end Kernel.Moment
