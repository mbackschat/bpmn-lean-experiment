/**
 * Java's lexical rules for text, transcribed from `Kernel/IL/Types/Lexical.lean`: the one place each Java text rule the
 * kernel reproduces is stated, so the sites that read text as a number, an instant or a list share one reading:
 * expressions, Multi-Instance counts, decisions and User Task fields. Every number rule covers ASCII text only: Java reads digits through
 * `Character.digit`, which also accepts other Unicode digits, so a caller first refuses non-ASCII text with `isAscii`
 * and its own stable code. Part of `il/types.ts`, which re-exports it.
 */
/**
 * Java `int` (`Integer.MIN_VALUE` to `Integer.MAX_VALUE`): the range of `Integer.parseInt`, of a DMN `integer` value
 * (`IntegerDataTypeTransformer.java:32-44`) and of a Multi-Instance count CIB reads through `intValue`.
 */
export function withinJavaInt(value: number | bigint): boolean {
  const n = BigInt(value);
  return n >= -2147483648n && n <= 2147483647n;
}

export const isAscii = (text: string): boolean => /^[\u0000-\u007f]*$/u.test(text);

/**
 * The grammar `Integer.parseInt` and `Long.parseLong` share, before their range: an optional sign (at most one leading
 * `-` or `+`) and at least one ASCII digit.
 */
export function signedDigits(text: string): bigint | null {
  return /^[+-]?[0-9]+$/u.test(text) ? BigInt(text.startsWith("+") ? text.slice(1) : text) : null;
}

/** `Integer.parseInt` over ASCII text: `signedDigits` within Java's `int`. */
export function parseJavaInt(text: string): bigint | null {
  const parsed = signedDigits(text);
  return parsed !== null && withinJavaInt(parsed) ? parsed : null;
}

/** `Long.parseLong` over ASCII text: `signedDigits` within Java's `long`. */
export function parseJavaLong(text: string): bigint | null {
  const parsed = signedDigits(text);
  return parsed !== null && BigInt.asIntN(64, parsed) === parsed ? parsed : null;
}

/**
 * A JUEL integer literal: digits only, since a leading minus is the unary operator, within `Long.valueOf`'s range
 * (`Parser.java:140`); unlike `signedDigits` it refuses a sign.
 */
export function integerLexeme(digits: string): bigint | null {
  if (!/^[0-9]+$/u.test(digits)) return null;
  const value = BigInt(digits);
  return value <= 9223372036854775807n ? value : null;
}

/** Java `String.trim`: strip characters up to U+0020 at both ends. */
export function javaTrim(value: string): string {
  let start = 0;
  let end = value.length;
  while (start < end && value.charCodeAt(start) <= 0x20) start += 1;
  while (end > start && value.charCodeAt(end - 1) <= 0x20) end -= 1;
  return value.slice(start, end);
}

/**
 * The exponent a number's text writes, an optional sign and digits, or ±10^10 for a greater one, so that no long exponent
 * is converted: a million digits took 65 ms (Node 26.14, 2026-12-27). Every reader answers alike for either value. It is
 * outside a `BigDecimal`'s scale, and a Double's zero or infinity, by more than any digits a JavaScript string can hold
 * before it could move the point back, which is why Lean states the reading without this step.
 */
export function numeralExponent(text: string): bigint {
  const [, sign = "", digits = ""] = /^([+-]?)0*([0-9]*)$/u.exec(text) ?? [];
  const magnitude = digits.length > 10 ? 10n ** 10n : BigInt(digits);
  return sign === "-" ? -magnitude : magnitude;
}

/**
 * The unsigned number `new BigDecimal(String)` and `Double.valueOf` share, as its digits and a power of ten: ASCII digits
 * with at most one point and at least one digit, then an optional exponent. The digits are as written, every zero
 * included, so that a caller can refuse a long text before it computes their number.
 */
export function decimalNumeral(text: string): readonly [digits: string, exponent: bigint] | null {
  const match = /^([0-9]*)(?:\.([0-9]*))?(?:[eE]([+-]?[0-9]+))?$/u.exec(text);
  if (match === null) return null;
  const [, whole = "", fraction = "", exponent = "0"] = match;
  return whole.length + fraction.length === 0 ? null : [whole + fraction, numeralExponent(exponent) - BigInt(fraction.length)];
}

/** The number the `count` ASCII digits of `chars` from `start` spell, when they are all digits. */
function digitsAt(chars: readonly string[], start: number, count: number): number | null {
  const part = chars.slice(start, start + count);
  if (part.length !== count || !part.every((char) => char >= "0" && char <= "9")) return null;
  return part.reduce((number, char) => number * 10 + (char.charCodeAt(0) - 48), 0);
}

function daysIn(year: number, month: number): number {
  if (month === 2) return year % 4 === 0 && (year % 100 !== 0 || year % 400 === 0) ? 29 : 28;
  return month === 4 || month === 6 || month === 9 || month === 11 ? 30 : 31;
}

/**
 * `YYYY-MM-DDTHH:MM:SSZ`, a calendar instant in UTC: the one date form CIB reads as the same instant on every engine,
 * since it reads a form without offset in the JVM's zone and one starting with `P` as a duration from now
 * (`DueDateBusinessCalendar#resolveDuedate`, `DateTimeUtil#parseDate`), and its projection prints it back unchanged.
 */
export function utcInstant(value: string): boolean {
  const chars = [...value];
  const charAt = (index: number, char: string): boolean => chars[index] === char;
  const [year, month, day, hour, minute, second] = [[0, 4], [5, 2], [8, 2], [11, 2], [14, 2], [17, 2]]
    .map(([start, count]) => digitsAt(chars, start!, count!));
  if (year == null || month == null || day == null || hour == null || minute == null || second == null) return false;
  return chars.length === 20 && charAt(4, "-") && charAt(7, "-") && charAt(10, "T") && charAt(13, ":") && charAt(16, ":") &&
    charAt(19, "Z") && 0 < year && 0 < month && month <= 12 && 0 < day && day <= daysIn(year, month) && hour < 24 &&
    minute < 60 && second < 60;
}

/**
 * A User Task priority's text as the kernel reads it: `Integer.parseInt` (`TaskDecorator#initializeTaskPriority`)
 * without the leading `+` Java also reads, which the kernel refuses rather than carries, for a literal and an evaluated
 * text alike.
 */
export function taskPriority(text: string): bigint | null {
  return text.startsWith("+") ? null : parseJavaInt(text);
}

/**
 * Java regex `\s`: space, tab, line feed, vertical tab, form feed and carriage return; Java reads no other whitespace
 * there without `UNICODE_CHARACTER_CLASS`.
 */
const regexSpace = (char: string): boolean =>
  char === " " || char === "\t" || char === "\n" || char === "\u000b" || char === "\f" || char === "\r";

/** `chars` without its leading `regexSpace` run. */
function dropSpace(chars: readonly string[]): string[] {
  const first = chars.findIndex((char) => !regexSpace(char));
  return first < 0 ? [] : chars.slice(first);
}

/**
 * `String.split("[\\s]*,[\\s]*")`, which CIB applies to a candidate's String value (`TaskDecorator.java:204-206`): every
 * comma separates, taking the `regexSpace` run on each side with it; a text without a comma is its one entry, the empty
 * text included; trailing empty entries are dropped and a leading one kept, since no match is empty.
 */
export function candidateSplit(text: string): string[] {
  const pieces = text.split(",");
  if (pieces.length === 1) return [text];
  const last = pieces.length - 1;
  const entries = pieces.map((piece, index) => {
    const head = index === 0 ? [...piece] : dropSpace([...piece]);
    return (index === last ? head : dropSpace(head.reverse()).reverse()).join("");
  });
  while (entries.length > 0 && entries.at(-1) === "") entries.pop();
  return entries;
}
