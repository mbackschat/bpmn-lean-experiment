/**
 * Instants and the calendar, transcribed from `Kernel/IL/Moment.lean`: instants as milliseconds after
 * `1970-01-01T00:00:00Z`, the calendar steps that move them, and the ISO 8601 texts that name them. Every computation is
 * over UTC: no time-zone data enters the kernel, and no function here reads a clock, so a caller that counts from now
 * passes the input's logical time (CIB-CFG-0013). `il/timer.ts` classifies a Timer's lexeme with these readers; a User
 * Task's due and follow-up date has its own reading here, because CIB resolves it through Joda
 * (`DueDateBusinessCalendar.java:42-60`) and a Timer's duration through the JDK.
 *
 * Instants are `bigint`, as Lean's `Int` is unbounded, so a result is refused by its range rather than rounded.
 */
import { assertNever } from "./types.js";

/** Java's `Integer.MAX_VALUE`. */
export const maxComponent = 2_147_483_647;

export const msPerDay = 86_400_000;

const dayMs = BigInt(msPerDay);

// Calendar

function leap(year: number): boolean {
  return year % 4 === 0 && (year % 100 !== 0 || year % 400 === 0);
}

export function daysInMonth(year: number, month: number): number {
  switch (month) {
    case 2:
      return leap(year) ? 29 : 28;
    case 4: case 6: case 9: case 11:
      return 30;
    default:
      return 31;
  }
}

/** Days from the epoch to a proleptic Gregorian date of a year from 1 (H. Hinnant's `days_from_civil`). */
export function daysFromCivil(year: bigint, month: bigint, day: bigint): bigint {
  const y = month <= 2n ? year - 1n : year;
  const era = y / 400n;
  const yoe = y - era * 400n;
  const mp = month > 2n ? month - 3n : month + 9n;
  const doy = (153n * mp + 2n) / 5n + day - 1n;
  const doe = yoe * 365n + yoe / 4n - yoe / 100n + doy;
  return era * 146_097n + doe - 719_468n;
}

/** The date of a day counted from the epoch (H. Hinnant's `civil_from_days`). */
export function civilFromDays(days: number): readonly [number, number, number] {
  const z = days + 719_468;
  const era = Math.floor(z / 146_097);
  const doe = z - era * 146_097;
  const yoe = Math.floor((doe - Math.floor(doe / 1460) + Math.floor(doe / 36_524) - Math.floor(doe / 146_096)) / 365);
  const doy = doe - (365 * yoe + Math.floor(yoe / 4) - Math.floor(yoe / 100));
  const mp = Math.floor((5 * doy + 2) / 153);
  const day = doy - Math.floor((153 * mp + 2) / 5) + 1;
  const month = mp < 10 ? mp + 3 : mp - 9;
  return [month <= 2 ? yoe + era * 400 + 1 : yoe + era * 400, month, day];
}

// Lexical helpers

export const isDigit = (char: string): boolean => char >= "0" && char <= "9";

/** The number `digits` spell, at most `2^53 - 1`; a caller that must tell a larger one apart asks `above` first. */
export function digitsValue(digits: readonly string[]): number {
  if (digits.length === 0) return 0;
  const value = BigInt(digits.join(""));
  return value > BigInt(Number.MAX_SAFE_INTEGER) ? Number.MAX_SAFE_INTEGER : Number(value);
}

/** Whether the digits name a value above `bound`, without rounding. */
export function above(digits: readonly string[], bound: number): boolean {
  return digits.length > 0 && BigInt(digits.join("")) > BigInt(bound);
}

export function spanDigits(chars: readonly string[]): readonly [string[], string[]] {
  let count = 0;
  while (count < chars.length && isDigit(chars[count] ?? "")) count += 1;
  return [chars.slice(0, count), chars.slice(count)];
}

/** The milliseconds a fraction of at most three digits names. */
export function fractionMillis(fraction: readonly string[]): number {
  return digitsValue([...fraction, ..."000".slice(fraction.length)]);
}

// Instants

/** Whether an instant's UTC year has the four digits its text needs, from 1 to 9999. */
export function withinYears(ms: bigint): boolean {
  return -62_135_596_800_000n <= ms && ms <= 253_402_300_799_999n;
}

/** Whole days of 400-year cycles, 2,000 years, which make the day number of every year from 1 a natural one. */
const shiftDays = 730_485n;

/**
 * The date an instant from year 1 falls on, its year counted 2,000 too high (`shiftDays`), and the milliseconds after
 * midnight.
 */
function shiftedDate(ms: bigint): readonly [readonly [number, number, number], bigint] {
  const shifted = ms + shiftDays * dayMs;
  return [civilFromDays(Number(shifted / dayMs)), shifted % dayMs];
}

/** `count` calendar months added, the day clamped to the month it reaches; `null` outside the years 1 to 9999. */
function addMonths(ms: bigint, count: bigint): bigint | null {
  const [[startYear, startMonth, day], rest] = shiftedDate(ms);
  const total = BigInt(startYear * 12 + (startMonth - 1)) + count;
  if (total < 2001n * 12n || total >= 12_000n * 12n) return null;
  const year = total / 12n;
  const month = total % 12n + 1n;
  const clamped = Math.min(day, daysInMonth(Number(year), Number(month)));
  return (daysFromCivil(year, month, BigInt(clamped)) - shiftDays) * dayMs + rest;
}

/** A field of a period, as Joda's `DateTime#plusYears` to `#plusMillis` name them. */
export enum MomentUnit {
  Years = "years", Months = "months", Weeks = "weeks", Days = "days", Hours = "hours", Minutes = "minutes", Seconds = "seconds",
  Millis = "millis",
}

/**
 * `count` of `unit` added to an instant, `null` outside the years 1 to 9999. In UTC every unit below a month is exact. A
 * sequence of steps is applied one by one, never summed first, since each step of months clamps its own day.
 */
export function stepMoment(ms: bigint, unit: MomentUnit, count: bigint): bigint | null {
  const fixed = (length: bigint): bigint | null => {
    const moved = ms + count * length;
    return withinYears(moved) ? moved : null;
  };
  switch (unit) {
    case MomentUnit.Years:
      return addMonths(ms, 12n * count);
    case MomentUnit.Months:
      return addMonths(ms, count);
    case MomentUnit.Weeks:
      return fixed(7n * dayMs);
    case MomentUnit.Days:
      return fixed(dayMs);
    case MomentUnit.Hours:
      return fixed(3_600_000n);
    case MomentUnit.Minutes:
      return fixed(60_000n);
    case MomentUnit.Seconds:
      return fixed(1000n);
    case MomentUnit.Millis:
      return fixed(1n);
  }
  return assertNever(unit);
}

function zeroPadded(width: number, value: number): string {
  return String(value).padStart(width, "0");
}

/**
 * An instant of a year from 1 to 9999 as Java's `Instant.toString` writes it: `YYYY-MM-DDTHH:MM:SSZ`, with three digits
 * of a fraction exactly when it has milliseconds.
 */
export function instantText(ms: bigint): string {
  const [[year, month, day], afterMidnight] = shiftedDate(ms);
  const rest = Number(afterMidnight);
  const fraction = rest % 1000 === 0 ? "" : `.${zeroPadded(3, rest % 1000)}`;
  return `${zeroPadded(4, year - 2000)}-${zeroPadded(2, month)}-${zeroPadded(2, day)}T${zeroPadded(2, Math.floor(rest / 3_600_000))}:` +
    `${zeroPadded(2, Math.floor(rest / 60_000) % 60)}:${zeroPadded(2, Math.floor(rest / 1000) % 60)}${fraction}Z`;
}

// Date texts

const dateAlphabet = (char: string): boolean => isDigit(char) || "+-:.,TtZzWw".includes(char);

/** `chars` against `template`, where `d` is a digit and `T` either case of the designator. */
function shaped(template: string, chars: readonly string[]): boolean {
  return template.length === chars.length && Array.from(template).every((expected, index) => {
    const char = chars[index] ?? "";
    return expected === "d" ? isDigit(char) : expected === "T" ? char === "T" || char === "t" : expected === char;
  });
}

function fieldDigits(chars: readonly string[], start: number, count: number): number {
  return digitsValue(chars.slice(start, start + count));
}

/** The offset in minutes east of UTC: `undefined` when not `Z` or `±hh:mm`, `null` when out of range. */
function offsetMinutes(zone: readonly string[]): number | null | undefined {
  if (zone.length === 1 && (zone[0] === "Z" || zone[0] === "z")) return 0;
  if (zone.length === 6 && (zone[0] === "+" || zone[0] === "-") && shaped("+dd:dd", ["+", ...zone.slice(1)])) {
    const hours = fieldDigits(zone, 1, 2);
    const minutes = fieldDigits(zone, 4, 2);
    if (hours > 23 || minutes > 59) return null;
    return (zone[0] === "-" ? -1 : 1) * (hours * 60 + minutes);
  }
  return undefined;
}

export enum DateReadingTag { Instant = "instant", Unread = "unread", Malformed = "malformed" }

/**
 * What a date text says: an instant, a form outside the subset (conforming ISO 8601 or read by Joda, but refused; a text
 * without a zone is one, since its instant depends on the engine's zone), or one Joda's parser certainly refuses.
 */
export type DateReading =
  | { readonly tag: DateReadingTag.Instant; readonly ms: bigint }
  | { readonly tag: DateReadingTag.Unread }
  | { readonly tag: DateReadingTag.Malformed };

const unread: DateReading = { tag: DateReadingTag.Unread };
const misread: DateReading = { tag: DateReadingTag.Malformed };

/** `YYYY-MM-DDTHH:MM:SS`, a fraction of at most three digits, and `Z` or an offset. */
export function readDate(chars: readonly string[]): DateReading {
  if (chars.length === 0) return misread;
  if (chars[0] === "P") return unread;
  if (!chars.every(dateAlphabet)) return misread;
  if (!shaped("dddd-dd-ddTdd:dd:dd", chars.slice(0, 19))) return unread;
  const rest = chars.slice(19);
  const [fraction, zone] = rest[0] === "." ? spanDigits(rest.slice(1)) : [[], rest];
  const fractionOk = rest[0] !== "." || fraction.length > 0;
  const offset = offsetMinutes(zone);
  if (!fractionOk || offset === undefined) return unread;
  if (offset === null) return misread;
  const [year, month, day] = [fieldDigits(chars, 0, 4), fieldDigits(chars, 5, 2), fieldDigits(chars, 8, 2)];
  const [hour, minute, second] = [fieldDigits(chars, 11, 2), fieldDigits(chars, 14, 2), fieldDigits(chars, 17, 2)];
  if (month < 1 || month > 12 || day < 1 || day > daysInMonth(year, month) || hour > 23 || minute > 59 || second > 59) return misread;
  if (fraction.length > 3 || year < 1) return unread;
  return {
    tag: DateReadingTag.Instant,
    ms: daysFromCivil(BigInt(year), BigInt(month), BigInt(day)) * dayMs +
      BigInt(hour * 3_600_000 + minute * 60_000 + second * 1000 + fractionMillis(fraction)) - BigInt(offset) * 60_000n,
  };
}

// The dates of a decision table

/** A small `t` or `z`, which `readDate` takes for Joda and neither FEEL nor `SimpleDateFormat` reads. */
const smallDesignator = (chars: readonly string[]): boolean => chars.some((char) => char === "t" || char === "z");

/** The instant `readDate` reads in `chars`, within the years a value may name. */
function capitalDate(chars: readonly string[]): bigint | null {
  if (smallDesignator(chars)) return null;
  const reading = readDate(chars);
  switch (reading.tag) {
    case DateReadingTag.Instant:
      return withinYears(reading.ms) ? reading.ms : null;
    case DateReadingTag.Unread:
    case DateReadingTag.Malformed:
      return null;
  }
  return assertNever(reading);
}

/**
 * A FEEL `date and time` without a zone, read as UTC: `YYYY-MM-DDTHH:MM:SS` and a fraction of at most three digits.
 * feel-scala takes one without seconds and a date alone too (`FeelParser.scala`, `parseDateTime`); no table editor writes
 * them, and they are refused.
 */
export const localDateTime = (text: string): bigint | null => capitalDate([...text, "Z"]);

/** Whether the zone a text ends in is `Z` or an offset of at most 18 hours, Java's bound (`java.time.ZoneOffset`). */
const javaOffset = (chars: readonly string[]): boolean =>
  chars.at(-1) === "Z" || fieldDigits(chars, chars.length - 5, 2) * 60 + fieldDigits(chars, chars.length - 2, 2) <= 1080;

/** A FEEL `date and time` with `Z` or an offset. */
export function zonedDateTime(text: string): bigint | null {
  const chars = Array.from(text);
  const instant = capitalDate(chars);
  return instant !== null && javaOffset(chars) ? instant : null;
}

/** The first instant `SimpleDateFormat` counts in the Gregorian calendar, 1582-10-15T00:00:00Z. */
const gregorianStart = -12_219_292_800_000n;

const withoutZ = (text: string): string => text.endsWith("Z") ? text.slice(0, -1) : text;

/**
 * A text a `date` column reads: the date and time of `SimpleDateFormat`'s pattern `yyyy-MM-dd'T'HH:mm:ss`
 * (`DateDataTypeTransformer.java:42`) in UTC. That parser ignores what follows the seconds, so only a `Z` and a fraction of
 * zeros may, which name the same instant.
 */
export function columnDateTime(text: string): bigint | null {
  const instant = localDateTime(withoutZ(text));
  return instant !== null && instant % 1000n === 0n && instant >= gregorianStart ? instant : null;
}

// The dates of a User Task

/** One field of a period: so many of a unit, added in one step. */
type MomentStep = readonly [MomentUnit, bigint];

/** A whole number within Java's `int`, negative by a leading `-`, and the rest. Joda reads at most ten digits. */
function signedCount(chars: readonly string[]): readonly [bigint, string[]] | null {
  const negative = chars[0] === "-";
  const [digits, rest] = spanDigits(negative ? chars.slice(1) : chars);
  if (digits.length === 0 || digits.length > 10 || above(digits, maxComponent)) return null;
  const value = BigInt(digitsValue(digits));
  return [negative ? -value : value, rest];
}

/** The period fields of `units` in their order, each optional, and the rest, which starts with whatever they left. */
function periodFields(units: ReadonlyArray<readonly [string, MomentUnit]>, input: readonly string[]): readonly [MomentStep[], readonly string[]] {
  let chars = input;
  const fields: MomentStep[] = [];
  for (const [designator, unit] of units) {
    const read = signedCount(chars);
    if (read === null || read[1][0] !== designator) continue;
    fields.push([unit, read[0]]);
    chars = read[1].slice(1);
  }
  return [fields, chars];
}

/**
 * The seconds of a period, whole or with a fraction of at most three digits, or nothing. A negative one with a fraction is
 * unread: which sign Joda gives the milliseconds then is not established.
 */
function periodSeconds(chars: readonly string[]): readonly MomentStep[] | null {
  if (chars.length === 0) return [];
  const read = signedCount(chars);
  if (read === null) return null;
  const [count, rest] = read;
  if (rest.length === 1 && rest[0] === "S") return [[MomentUnit.Seconds, count]];
  if (rest[0] !== ".") return null;
  const [fraction, after] = spanDigits(rest.slice(1));
  return after.length === 1 && after[0] === "S" && fraction.length > 0 && fraction.length <= 3 && chars[0] !== "-"
    ? [[MomentUnit.Seconds, count], [MomentUnit.Millis, BigInt(fractionMillis(fraction))]]
    : null;
}

/**
 * The fields of a period after `P`: years, months, weeks and days, then `T` and hours, minutes and seconds, at least one
 * field after each designator.
 */
function periodSteps(chars: readonly string[]): readonly MomentStep[] | null {
  const [date, rest] = periodFields(
    [["Y", MomentUnit.Years], ["M", MomentUnit.Months], ["W", MomentUnit.Weeks], ["D", MomentUnit.Days]], chars);
  if (rest.length === 0) return date.length === 0 ? null : date;
  if (rest[0] !== "T") return null;
  const [clock, afterClock] = periodFields([["H", MomentUnit.Hours], ["M", MomentUnit.Minutes]], rest.slice(1));
  const seconds = periodSeconds(afterClock);
  return seconds === null || clock.length + seconds.length === 0 ? null : [...date, ...clock, ...seconds];
}

export enum TaskDateTag { Instant = "instant", After = "after" }

/** A User Task's due or follow-up date as its text states it, before the task opens. */
export type TaskDate =
  | { readonly tag: TaskDateTag.Instant; readonly ms: bigint }
  | { readonly tag: TaskDateTag.After; readonly steps: readonly MomentStep[] };

/**
 * The texts the kernel reads of those `DueDateBusinessCalendar#resolveDuedate` does: a period from now, whose fields Joda
 * adds one by one from the largest, and a date with a zone. Every other text is `null`, whether CIB reads it or not.
 */
export function taskDate(text: string): TaskDate | null {
  const chars = Array.from(text);
  if (chars[0] === "P") {
    const steps = periodSteps(chars.slice(1));
    return steps === null ? null : { tag: TaskDateTag.After, steps };
  }
  const reading = readDate(chars);
  switch (reading.tag) {
    case DateReadingTag.Instant:
      return withinYears(reading.ms) ? { tag: TaskDateTag.Instant, ms: reading.ms } : null;
    case DateReadingTag.Unread:
    case DateReadingTag.Malformed:
      return null;
  }
  return assertNever(reading);
}

/** The instant of a date of a task that opens at `nowMs`; `null` outside the years 1 to 9999. */
export function resolveTaskDate(nowMs: bigint, date: TaskDate): bigint | null {
  switch (date.tag) {
    case TaskDateTag.Instant:
      return date.ms;
    case TaskDateTag.After:
      return date.steps.reduce<bigint | null>((ms, [unit, count]) => ms === null ? null : stepMoment(ms, unit, count), nowMs);
  }
  return assertNever(date);
}
