/**
 * Java's `double`, transcribed from `Kernel/IL/Double.lean`: the arithmetic JUEL applies to a `Double`
 * (`NumberOperations`), its conversions from and to a `BigDecimal`, `Double.valueOf(String)` and `Double.toString`. A
 * double is its IEEE 754 binary64 bit pattern, as a Double `Value` holds it, and every rule computes the exact result
 * over integers and rounds it once, in `doubleOfRatio`, as the Lean kernel does; JavaScript's own operators would give
 * the same numbers, but not from the rules Lean states.
 *
 * The rules are Java 21's, which the profile pins: arithmetic is IEEE 754 with ties to even (JLS 21 §15.4, strict since
 * Java 17, JEP 306), and `Double.toString` writes the shortest decimal since JDK 19 (JDK-4511638), so an older JVM
 * writes some doubles differently. Every NaN result is the one pattern `nanBits`, as `Double.doubleToLongBits` gives it,
 * because a processor chooses the bits of its own.
 */
import { assertNever, decimalNumeral, javaTrim, numeralExponent } from "./types.js";

/** The pattern `Double.doubleToLongBits` gives every NaN. */
export const nanBits = 0x7ff8000000000000n;

/** The magnitude bits of an infinity, one above the largest finite double's. */
const infinityBits = 0x7ff0000000000000n;
const signBit = 1n << 63n;
const implicitBit = 1n << 52n;

/**
 * A Decimal or a Double read from a text of more digits, or a Decimal at a scale beyond this, is a kernel limit: exact
 * arithmetic on it is unbounded work.
 */
export const decimalBound = 4096n;

/** Whether the double is a number, neither an infinity nor a NaN. */
export function finiteDouble(bits: bigint): boolean {
  return (bits & ~signBit) < infinityBits;
}

/** `± significand × 2^exponent`. */
type Finite = { readonly negative: boolean; readonly significand: bigint; readonly exponent: number };

enum DecodedTag { Nan = "nan", Infinite = "infinite", Finite = "finite" }

type Decoded =
  | { readonly tag: DecodedTag.Nan }
  | { readonly tag: DecodedTag.Infinite; readonly negative: boolean }
  | { readonly tag: DecodedTag.Finite; readonly value: Finite };

const encode = (negative: boolean, magnitude: bigint): bigint => (negative ? signBit | magnitude : magnitude);
const infinity = (negative: boolean): bigint => encode(negative, infinityBits);

/** The double `bits` spell. A subnormal has the exponent of the smallest normal and no implicit bit. */
function decode(bits: bigint): Decoded {
  const negative = bits >= signBit;
  const field = Number((bits >> 52n) & 0x7ffn);
  const fraction = bits & (implicitBit - 1n);
  if (field === 2047) return fraction === 0n ? { tag: DecodedTag.Infinite, negative } : { tag: DecodedTag.Nan };
  return {
    tag: DecodedTag.Finite,
    value: field === 0
      ? { negative, significand: fraction, exponent: -1074 }
      : { negative, significand: implicitBit + fraction, exponent: field - 1075 },
  };
}

/** `value × 2^places`, for `places` that are not negative; otherwise `value`. */
const raised = (value: bigint, places: number): bigint => (places > 0 ? value << BigInt(places) : value);

/** `10^places`, for `places` that are not negative; otherwise 1. */
const powerOfTen = (places: number): bigint => (places > 0 ? 10n ** BigInt(places) : 1n);

/** The exponent of the leading bit of a positive integer. */
function log2(value: bigint): number {
  const digits = value.toString(16);
  return 4 * digits.length - 1 - (Math.clz32(Number.parseInt(digits.charAt(0), 16)) - 28);
}

/**
 * The double nearest `numerator / denominator` (`denominator > 0`), of two equally near the one with an even significand:
 * the one rounding of this module. A quotient below half the smallest double gives a zero of its sign, and one from half
 * a step above the largest double an infinity.
 */
function doubleOfRatio(negative: boolean, numerator: bigint, denominator: bigint): bigint {
  if (numerator === 0n) return encode(negative, 0n);
  const estimate = log2(numerator) - log2(denominator);
  const leading = raised(numerator, -estimate) >= raised(denominator, estimate) ? estimate : estimate - 1;
  // 53 bits from the leading one, but never below the one exponent every subnormal has.
  const exponent = Math.max(leading - 52, -1074);
  const dividend = raised(numerator, -exponent);
  const divisor = raised(denominator, exponent);
  const quotient = dividend / divisor;
  const doubledRest = 2n * (dividend % divisor);
  const significand = doubledRest > divisor || (doubledRest === divisor && quotient % 2n === 1n) ? quotient + 1n : quotient;
  // The implicit bit of a normal significand raises the exponent field by one, and so does a carry out of 53 bits.
  const magnitude = BigInt(exponent + 1074) * implicitBit + significand;
  return encode(negative, magnitude < infinityBits ? magnitude : infinityBits);
}

/** The double nearest `significand × 2^exponent`. */
const doubleOfDyadic = (negative: boolean, significand: bigint, exponent: number): bigint =>
  doubleOfRatio(negative, raised(significand, exponent), raised(1n, -exponent));

/**
 * The double nearest `coefficient × base^exponent`, for the bases 2 and 10. A text may name any exponent, so one that
 * settles the answer does so before its power is built. `leading` rounds both logarithms down, so it bounds the number
 * from one side only, by the exponent's sign: at least `2^leading` for one that is not negative, which can prove an
 * infinity, and below `2^(leading + 1)` for a negative one, which can prove a zero. Past both exits the power is short:
 * its exponent is at most 1100, or its bits are at most a constant more than 4/3 of the coefficient's.
 */
function doubleOfPower(negative: boolean, coefficient: bigint, base: 2n | 10n, exponent: bigint): bigint {
  if (coefficient === 0n) return encode(negative, 0n);
  const leading = BigInt(log2(coefficient)) + BigInt(log2(base)) * exponent;
  if (exponent < 0n) return leading < -1100n ? encode(negative, 0n) : doubleOfRatio(negative, coefficient, base ** -exponent);
  return leading > 1100n ? infinity(negative) : doubleOfRatio(negative, coefficient * base ** exponent, 1n);
}

// Arithmetic (`NumberOperations`; JLS 21 §15.15.4, §15.17, §15.18.2)

export function negateDouble(bits: bigint): bigint {
  const value = decode(bits);
  switch (value.tag) {
    case DecodedTag.Nan:
      return nanBits;
    case DecodedTag.Infinite:
    case DecodedTag.Finite:
      return bits ^ signBit;
  }
  return assertNever(value);
}

/** `value` in units of `2^exponent`, for an exponent no greater than its own. */
function inUnits(value: Finite, exponent: number): bigint {
  const magnitude = raised(value.significand, value.exponent - exponent);
  return value.negative ? -magnitude : magnitude;
}

/** An exact zero sum is `-0.0` only of two negative zeros. */
export function addDoubles(left: bigint, right: bigint): bigint {
  const a = decode(left);
  const b = decode(right);
  if (a.tag === DecodedTag.Nan || b.tag === DecodedTag.Nan) return nanBits;
  if (a.tag === DecodedTag.Infinite) return b.tag === DecodedTag.Infinite && a.negative !== b.negative ? nanBits : left;
  if (b.tag === DecodedTag.Infinite) return right;
  const exponent = Math.min(a.value.exponent, b.value.exponent);
  const sum = inUnits(a.value, exponent) + inUnits(b.value, exponent);
  return sum === 0n
    ? encode(a.value.negative && b.value.negative, 0n)
    : doubleOfDyadic(sum < 0n, sum < 0n ? -sum : sum, exponent);
}

export const subtractDoubles = (left: bigint, right: bigint): bigint => addDoubles(left, negateDouble(right));

export function multiplyDoubles(left: bigint, right: bigint): bigint {
  const a = decode(left);
  const b = decode(right);
  if (a.tag === DecodedTag.Nan || b.tag === DecodedTag.Nan) return nanBits;
  const negative = (left >= signBit) !== (right >= signBit);
  if (a.tag === DecodedTag.Infinite) {
    return b.tag === DecodedTag.Finite && b.value.significand === 0n ? nanBits : infinity(negative);
  }
  if (b.tag === DecodedTag.Infinite) return a.value.significand === 0n ? nanBits : infinity(negative);
  return doubleOfDyadic(negative, a.value.significand * b.value.significand, a.value.exponent + b.value.exponent);
}

export function divideDoubles(left: bigint, right: bigint): bigint {
  const a = decode(left);
  const b = decode(right);
  if (a.tag === DecodedTag.Nan || b.tag === DecodedTag.Nan) return nanBits;
  const negative = (left >= signBit) !== (right >= signBit);
  if (a.tag === DecodedTag.Infinite) return b.tag === DecodedTag.Infinite ? nanBits : infinity(negative);
  if (b.tag === DecodedTag.Infinite) return encode(negative, 0n);
  if (b.value.significand === 0n) return a.value.significand === 0n ? nanBits : infinity(negative);
  const exponent = a.value.exponent - b.value.exponent;
  return doubleOfRatio(negative, raised(a.value.significand, exponent), raised(b.value.significand, -exponent));
}

/**
 * Java's `%`: the exact remainder of the quotient truncated toward zero, with the dividend's sign, a zero included
 * (JLS 21 §15.17.3); not IEEE 754's `remainder`, whose quotient is rounded to nearest.
 */
export function remainderDoubles(left: bigint, right: bigint): bigint {
  const a = decode(left);
  const b = decode(right);
  if (a.tag !== DecodedTag.Finite || b.tag === DecodedTag.Nan) return nanBits;
  if (b.tag === DecodedTag.Infinite) return left;
  if (b.value.significand === 0n) return nanBits;
  const exponent = Math.min(a.value.exponent, b.value.exponent);
  const rest = raised(a.value.significand, a.value.exponent - exponent) % raised(b.value.significand, b.value.exponent - exponent);
  return doubleOfDyadic(a.value.negative, rest, exponent);
}

/**
 * The order of Java's `<` and `>`, −1, 0 or 1: none beside a NaN, and the two zeros are equal, which
 * `Double.equals`, equality of bits, tells apart.
 */
export function orderDoubles(left: bigint, right: bigint): number | null {
  const a = decode(left);
  const b = decode(right);
  if (a.tag === DecodedTag.Nan || b.tag === DecodedTag.Nan) return null;
  if (a.tag === DecodedTag.Infinite) return b.tag === DecodedTag.Infinite && a.negative === b.negative ? 0 : a.negative ? -1 : 1;
  if (b.tag === DecodedTag.Infinite) return b.negative ? 1 : -1;
  const exponent = Math.min(a.value.exponent, b.value.exponent);
  const x = inUnits(a.value, exponent);
  const y = inUnits(b.value, exponent);
  return x < y ? -1 : x > y ? 1 : 0;
}

// `BigDecimal`

/** `BigDecimal.doubleValue`, and `Long.doubleValue` at scale 0. A `BigDecimal` has no negative zero. */
export const doubleOfDecimal = (coefficient: bigint, scale: bigint): bigint =>
  doubleOfPower(coefficient < 0n, coefficient < 0n ? -coefficient : coefficient, 10n, -scale);

/**
 * `new BigDecimal(double)` as coefficient and scale: the double's exact value, at the least scale that holds it, or null
 * for an infinity or a NaN, on which Java throws `NumberFormatException`.
 */
export function decimalOfDouble(bits: bigint): readonly [coefficient: bigint, scale: bigint] | null {
  const decoded = decode(bits);
  if (decoded.tag !== DecodedTag.Finite) return null;
  const { negative, exponent } = decoded.value;
  let significand = raised(decoded.value.significand, exponent);
  let scale = Math.max(-exponent, 0);
  while (scale > 0 && significand % 2n === 0n) {
    significand /= 2n;
    scale -= 1;
  }
  const coefficient = significand * 5n ** BigInt(scale);
  return [negative ? -coefficient : coefficient, BigInt(scale)];
}

/**
 * The double as a whole number of a signed Java type whose least value is `-bound`, as `longValue` (`2^63`) and `intValue`
 * (`2^31`) give it: cut toward zero and held at the type's bounds, a NaN 0.
 */
export function wholeOfDouble(bits: bigint, bound: bigint): bigint {
  const decoded = decode(bits);
  switch (decoded.tag) {
    case DecodedTag.Nan:
      return 0n;
    case DecodedTag.Infinite:
      return decoded.negative ? -bound : bound - 1n;
    case DecodedTag.Finite: {
      const { negative, significand, exponent } = decoded.value;
      const magnitude = raised(significand, exponent) / raised(1n, -exponent);
      if (negative) return magnitude > bound ? -bound : -magnitude;
      return magnitude >= bound ? bound - 1n : magnitude;
    }
  }
  return assertNever(decoded);
}

// `Double.valueOf(String)`

/** A hexadecimal floating literal as its digits and a power of two; its binary exponent is required. */
function hexNumeral(text: string): readonly [digits: string, exponent: bigint] | null {
  const match = /^0[xX]([0-9a-fA-F]*)(?:\.([0-9a-fA-F]*))?[pP]([+-]?[0-9]+)$/u.exec(text);
  if (match === null) return null;
  const [, whole = "", fraction = "", exponent = "0"] = match;
  return whole.length + fraction.length === 0 ? null : [whole + fraction, numeralExponent(exponent) - 4n * BigInt(fraction.length)];
}

export enum DoubleNumeralTag { Nan = "nan", Infinite = "infinite", Decimal = "decimal", Hexadecimal = "hexadecimal" }

/**
 * A text `Double.valueOf` accepts, read but not converted: a NaN, an infinity, or digits, as written, before a power of
 * ten or of two.
 */
export type DoubleNumeral =
  | { readonly tag: DoubleNumeralTag.Nan }
  | { readonly tag: DoubleNumeralTag.Infinite; readonly negative: boolean }
  | {
    readonly tag: DoubleNumeralTag.Decimal | DoubleNumeralTag.Hexadecimal;
    readonly negative: boolean; readonly digits: string; readonly exponent: bigint;
  };

/**
 * What `Double.valueOf(String)` reads: the text between blanks, an optional sign, then `NaN`, `Infinity`, or a decimal or
 * hexadecimal floating literal that may end in a type suffix; null where Java throws `NumberFormatException`. Unlike
 * `Long.valueOf` it reads ASCII digits only.
 */
export function doubleNumeral(text: string): DoubleNumeral | null {
  const trimmed = javaTrim(text);
  const negative = trimmed.startsWith("-");
  const body = trimmed.replace(/^[+-]/u, "");
  if (body === "NaN") return { tag: DoubleNumeralTag.Nan };
  if (body === "Infinity") return { tag: DoubleNumeralTag.Infinite, negative };
  const numeral = body.replace(/[fFdD]$/u, "");
  const decimal = decimalNumeral(numeral);
  if (decimal !== null) return { tag: DoubleNumeralTag.Decimal, negative, digits: decimal[0], exponent: decimal[1] };
  const hexadecimal = hexNumeral(numeral);
  return hexadecimal === null
    ? null
    : { tag: DoubleNumeralTag.Hexadecimal, negative, digits: hexadecimal[0], exponent: hexadecimal[1] };
}

/**
 * How many digits the text writes before its exponent, every zero included: the work of `nearestDouble` grows with them.
 */
export function digitCount(numeral: DoubleNumeral): number {
  switch (numeral.tag) {
    case DoubleNumeralTag.Nan:
    case DoubleNumeralTag.Infinite:
      return 0;
    case DoubleNumeralTag.Decimal:
    case DoubleNumeralTag.Hexadecimal:
      return numeral.digits.length;
  }
  return assertNever(numeral);
}

/** The double nearest the number the text spells. */
export function nearestDouble(numeral: DoubleNumeral): bigint {
  switch (numeral.tag) {
    case DoubleNumeralTag.Nan:
      return nanBits;
    case DoubleNumeralTag.Infinite:
      return infinity(numeral.negative);
    case DoubleNumeralTag.Decimal:
      return doubleOfPower(numeral.negative, BigInt(numeral.digits), 10n, numeral.exponent);
    case DoubleNumeralTag.Hexadecimal:
      return doubleOfPower(numeral.negative, BigInt(`0x${numeral.digits}`), 2n, numeral.exponent);
  }
  return assertNever(numeral);
}

/** `Double.valueOf(String)`, or null where Java throws `NumberFormatException`. */
export function doubleOfText(text: string): bigint | null {
  const numeral = doubleNumeral(text);
  return numeral === null ? null : nearestDouble(numeral);
}

// `Double.toString`

/**
 * The multiple of `10^exponent`, as a count of that power, that lies nearest the double `value`, of two equally near the
 * even one, and whether a multiple beside `value` rounds to it: then the first component is the nearest that does. The
 * decimals that round to `value` reach half a step to either side, both ends included when the significand is even; below
 * a power of two the step is half as long. Everything is counted in quarters of the step above `value`.
 */
function multiple(value: Finite, exponent: number): readonly [count: bigint, rounds: boolean] {
  const quarter = value.exponent - 2;
  const scale = powerOfTen(-exponent);
  const scaled = (quarters: bigint): bigint => raised(quarters, quarter) * scale;
  const unit = raised(1n, -quarter) * powerOfTen(exponent);
  const middle = scaled(4n * value.significand);
  const low = scaled(4n * value.significand - (value.significand === implicitBit && value.exponent > -1074 ? 1n : 2n));
  const high = scaled(4n * value.significand + 2n);
  const below = middle / unit;
  const even = value.significand % 2n === 0n;
  const rounds = (count: bigint): boolean =>
    even ? low <= count * unit && count * unit <= high : low < count * unit && count * unit < high;
  const belowRounds = rounds(below);
  const aboveRounds = rounds(below + 1n);
  if (belowRounds !== aboveRounds) return [belowRounds ? below : below + 1n, true];
  const rest = 2n * middle - (2n * below + 1n) * unit;
  return [rest < 0n ? below : rest > 0n ? below + 1n : below + below % 2n, belowRounds];
}

/** The first multiple that rounds to `value` (`multiple`), from `10^exponent` down over at most `further` finer powers. */
function shortest(value: Finite, exponent: number, further: number): readonly [count: bigint, exponent: number] {
  const [count, rounds] = multiple(value, exponent);
  return rounds || further === 0 ? [count, exponent] : shortest(value, exponent - 1, further - 1);
}

/** The power of ten `10^n ≤ numerator / denominator < 10^(n + 1)`, for a positive quotient. */
function decimalMagnitude(numerator: bigint, denominator: bigint): number {
  const estimate = numerator.toString().length - denominator.toString().length;
  return numerator * powerOfTen(-estimate) >= denominator * powerOfTen(estimate) ? estimate : estimate - 1;
}

/**
 * `count × 10^exponent` in Java's form: plain with a digit on both sides of the point from `10^-3` to below `10^7`, else
 * one digit before the point, at least one after it, and the exponent.
 */
function layout(count: bigint, exponent: number): string {
  const digits = count.toString();
  // The point stands after this many digits.
  const point = digits.length + exponent;
  const kept = digits.replace(/0+$/u, "");
  const after = (rest: string): string => (rest === "" ? "0" : rest);
  if (point <= -3 || point > 7) return `${kept.slice(0, 1)}.${after(kept.slice(1))}E${String(point - 1)}`;
  if (point <= 0) return `0.${"0".repeat(-point)}${kept}`;
  return `${kept.slice(0, point).padEnd(point, "0")}.${after(kept.slice(point))}`;
}

/**
 * The decimal `Double.toString` writes for a `value` other than zero, as a count of a power of ten: of the decimals that
 * round to it, the shortest one, where one digit counts as two, so that a second digit is spent on coming nearer; of
 * several the nearest. Seventeen digits always suffice: at `10^n ≤ value` their half step, `10^(n - 16) / 2`, is below a
 * quarter of the step above a power of two, `2^-54` of it, and below half of any other step, more than `2^-54` of the
 * number.
 */
function writtenCount(value: Finite): readonly [count: bigint, exponent: number] {
  return shortest(value, decimalMagnitude(raised(value.significand, value.exponent), raised(1n, -value.exponent)) - 1, 15);
}

/**
 * The number `Double.toString` writes, as `count × 10^exponent`, or null for an infinity or a NaN: what Scala's
 * `BigDecimal(double)` holds, where `new BigDecimal(double)` holds `decimalOfDouble`.
 */
export function writtenDecimal(bits: bigint): readonly [count: bigint, exponent: number] | null {
  const decoded = decode(bits);
  if (decoded.tag !== DecodedTag.Finite) return null;
  if (decoded.value.significand === 0n) return [0n, 0];
  const [count, exponent] = writtenCount(decoded.value);
  return [decoded.value.negative ? -count : count, exponent];
}

/** `Double.toString`. */
export function textOfDouble(bits: bigint): string {
  const decoded = decode(bits);
  switch (decoded.tag) {
    case DecodedTag.Nan:
      return "NaN";
    case DecodedTag.Infinite:
      return decoded.negative ? "-Infinity" : "Infinity";
    case DecodedTag.Finite: {
      const { value } = decoded;
      const sign = value.negative ? "-" : "";
      if (value.significand === 0n) return `${sign}0.0`;
      return sign + layout(...writtenCount(value));
    }
  }
  return assertNever(decoded);
}
