/**
 * Data: Java's carriers for portable values and the EL coercions between them (`TypeConverterImpl`, EL §1.18), for
 * the Core JUEL evaluator; transcribed from `Kernel/Feature/Data/Juel/Coercion.lean`.
 */
import { IntClass, ValueTag, assertNever, carrierOf, decimalNumeral, intValue, isAscii, keptDouble, parseJavaLong, untypedNull, utf8ByteSize, type Bounds, type Value } from "../../../il/types.js";
import {
  canonicalDecimal, decimalBound, decimalOfDouble, digitCount, doubleNumeral, doubleOfDecimal, finiteDouble, nearestDouble, portableInteger,
  textOfDouble, wholeOfDouble,
} from "../../../hooks.js";

export enum JValTag {
  Null = "null",
  Bool = "bool",
  Int = "int",
  Decimal = "decimal",
  Double = "double",
  Date = "date",
  String = "string",
  List = "list",
  Map = "map",
}

/**
 * A value during evaluation: a portable value with Java's class of an Integer (`IntClass`), a Decimal at any scale, a
 * Double of any bits, `-0.0` included, which no portable value has.
 * Java's `null` carries no type, so a typed null evaluates as `null`. A `Date` is a Java `Date`; a Joda `DateTime` is one
 * here too: admission lets a `dateTime()` chain only reach its next call, and its end only through `toDate()`
 * (`expression.juel.dateTime`), so no rule below ever meets one.
 */
export type JVal =
  | { readonly tag: JValTag.Null }
  | { readonly tag: JValTag.Bool; readonly value: boolean }
  | { readonly tag: JValTag.Int; readonly value: bigint; readonly carrier: IntClass }
  | { readonly tag: JValTag.Decimal; readonly coefficient: bigint; readonly scale: bigint }
  | { readonly tag: JValTag.Double; readonly bits: bigint }
  | { readonly tag: JValTag.Date; readonly epochMs: bigint }
  | { readonly tag: JValTag.String; readonly value: string }
  | { readonly tag: JValTag.List; readonly items: readonly Value[] }
  | { readonly tag: JValTag.Map; readonly entries: readonly (readonly [string, Value])[] };

/** Why an evaluation stopped: an EL error the site decides on, or a surface the kernel does not represent. */
export type Stop = { readonly unsupported: boolean; readonly code: string };
export type Eval<T> = { readonly ok: true; readonly value: T } | { readonly ok: false; readonly stop: Stop };

export const ok = <T>(value: T): Eval<T> => ({ ok: true, value });
export const fail = <T>(code: string): Eval<T> => ({ ok: false, stop: { unsupported: false, code } });
// dynamic-only(via unsupported): each caller names its code, marked where it calls
export const unsupported = <T>(code: string): Eval<T> => ({ ok: false, stop: { unsupported: true, code } });
export const stopped = <T>(result: { readonly ok: false; readonly stop: Stop }): Eval<T> => result;

/** `ELException` and every other Java exception but the two below (`JuelExpression.java:62-76`). */
export const elError = "juel.error";
export const nullValue: JVal = { tag: JValTag.Null };
export const bool = (value: boolean): JVal => ({ tag: JValTag.Bool, value });
export const long = (value: bigint): JVal => ({ tag: JValTag.Int, value: BigInt.asIntN(64, value), carrier: IntClass.Long });
export const integer = (value: number): JVal => ({ tag: JValTag.Int, value: BigInt(value), carrier: IntClass.Integer });
export const double = (bits: bigint): JVal => ({ tag: JValTag.Double, bits });
export const date = (epochMs: bigint): JVal => ({ tag: JValTag.Date, epochMs });
export const text = (value: string): JVal => ({ tag: JValTag.String, value });

/**
 * The portable value of a result, or `null` outside the domain (DATA-SEMANTICS-SPEC "Values"). An Integer keeps the
 * Java class the evaluation computed, as CIB keeps it at every store site (EXPRESSION-SEMANTICS-SPEC "Values during
 * evaluation"): it evaluates to `Object` and stores that object, an input parameter through `setVariableLocal`
 * (`InputParameter.java:46,51`) and an output parameter through `setVariable` (`OutputParameter.java:47,52`), whose
 * serializer is chosen by its class (`PrimitiveValueSerializer.java:52-56`).
 */
export function portable(bounds: Bounds, value: JVal): Value | null {
  switch (value.tag) {
    case JValTag.Null:
      return untypedNull;
    case JValTag.Bool:
      return { tag: ValueTag.Bool, value: value.value };
    case JValTag.Int:
      return portableInteger(value.value) ? intValue(Number(value.value), value.carrier) : null;
    case JValTag.Decimal:
      return canonicalDecimal(value.coefficient, value.scale)
        ? { tag: ValueTag.Decimal, coefficient: value.coefficient, scale: Number(value.scale) }
        : null;
    case JValTag.Double: {
      // `-0.0` alone has no kept form here, as every computed NaN is Java's canonical one (CIB-LIM-0014).
      const bits = keptDouble(value.bits);
      return bits === null ? null : { tag: ValueTag.Double, bits };
    }
    case JValTag.Date:
      return { tag: ValueTag.Date, epochMs: value.epochMs };
    case JValTag.String:
      return utf8ByteSize(value.value) <= bounds.textBytes ? { tag: ValueTag.String, value: value.value } : null;
    case JValTag.List:
      return { tag: ValueTag.List, items: value.items };
    case JValTag.Map:
      return { tag: ValueTag.Map, entries: value.entries };
  }
  return assertNever(value);
}


/**
 * A context value as Java sees it: an Integer of the class it was stored with, a typed null as Java's `null`, a
 * `stringList` as the ArrayList of Strings it is in CIB.
 */
export function fromValue(value: Value): Eval<JVal> {
  switch (value.tag) {
    case ValueTag.Null:
      return ok(nullValue);
    case ValueTag.Bool:
      return ok(bool(value.value));
    case ValueTag.Int:
      return ok({ tag: JValTag.Int, value: BigInt(value.value), carrier: carrierOf(value) });
    case ValueTag.Decimal:
      return ok({ tag: JValTag.Decimal, coefficient: value.coefficient, scale: BigInt(value.scale) });
    case ValueTag.Double:
      return ok(double(value.bits));
    case ValueTag.Date:
      return ok(date(value.epochMs));
    case ValueTag.String:
      return ok(text(value.value));
    case ValueTag.StringList:
      return ok({ tag: JValTag.List, items: value.items.map((item) => ({ tag: ValueTag.String, value: item })) });
    case ValueTag.List:
      // dynamic-only(mechanism CIB-LIM-0196): the kernel never holds an opaque value's content
      return value.items.some(holdsOpaque) ? unsupported("value-opaque") : ok({ tag: JValTag.List, items: value.items });
    case ValueTag.Map:
      // dynamic-only(mechanism CIB-LIM-0196): the kernel never holds an opaque value's content
      return value.entries.some(([, item]) => holdsOpaque(item)) ? unsupported("value-opaque") : ok({ tag: JValTag.Map, entries: value.entries });
    case ValueTag.Opaque:
      // dynamic-only(mechanism CIB-LIM-0196): the kernel never holds an opaque value's content
      return unsupported("value-opaque");
  }
  return assertNever(value);
}

/** Whether `value` is or holds an opaque value at any depth (Lean's `holdsOpaque`). */
export function holdsOpaque(value: Value): boolean {
  switch (value.tag) {
    case ValueTag.Opaque:
      return true;
    case ValueTag.List:
      return value.items.some(holdsOpaque);
    case ValueTag.Map:
      return value.entries.some(([, item]) => holdsOpaque(item));
    case ValueTag.Null:
    case ValueTag.Bool:
    case ValueTag.Int:
    case ValueTag.Decimal:
    case ValueTag.Double:
    case ValueTag.Date:
    case ValueTag.String:
    case ValueTag.StringList:
      return false;
  }
  return assertNever(value);
}

/**
 * A result as the Multi-Instance count and collection sites read it, before the domain predicate: any Integer within
 * ±(2^53−1), of the class it evaluated to as `portable` keeps it, and a Decimal at any scale, a negative one rescaled
 * to 0. A Double is its exact Decimal: a count reads the same number, negative zero as 0, and no Decimal is a collection
 * either. An infinity or a NaN has none.
 */
export function siteValue(value: JVal): Value | null {
  switch (value.tag) {
    case JValTag.Null:
      return untypedNull;
    case JValTag.Bool:
      return { tag: ValueTag.Bool, value: value.value };
    case JValTag.Int:
      return portableInteger(value.value) ? intValue(Number(value.value), value.carrier) : null;
    case JValTag.Decimal:
      return value.scale < 0n
        ? { tag: ValueTag.Decimal, coefficient: value.coefficient * 10n ** -value.scale, scale: 0 }
        : { tag: ValueTag.Decimal, coefficient: value.coefficient, scale: Number(value.scale) };
    case JValTag.Double: {
      const exact = decimalOfDouble(value.bits);
      return exact === null ? null : { tag: ValueTag.Decimal, coefficient: exact[0], scale: Number(exact[1]) };
    }
    case JValTag.Date:
      return { tag: ValueTag.Date, epochMs: value.epochMs };
    case JValTag.String:
      return { tag: ValueTag.String, value: value.value };
    case JValTag.List:
      return { tag: ValueTag.List, items: value.items };
    case JValTag.Map:
      return { tag: ValueTag.Map, entries: value.entries };
  }
  return assertNever(value);
}

/**
 * `Number.intValue` of a Double whose whole part is an `int`, `null` for every other: Java makes 0 of a NaN and an
 * `int`'s bound of a number beyond it, so the index or argument would be another number than the model computed.
 */
export function intOfDouble(bits: bigint): number | null {
  const whole = wholeOfDouble(bits, 2n ** 63n);
  return finiteDouble(bits) && BigInt.asIntN(32, whole) === whole ? Number(whole) : null;
}

function isBlank(value: JVal): boolean {
  switch (value.tag) {
    case JValTag.Null:
      return true;
    case JValTag.String:
      return value.value === "";
    case JValTag.Bool:
    case JValTag.Int:
    case JValTag.Decimal:
    case JValTag.Double:
    case JValTag.Date:
    case JValTag.List:
    case JValTag.Map:
      return false;
  }
  return assertNever(value);
}

export function toBool(value: JVal): Eval<boolean> {
  if (isBlank(value)) return ok(false);
  switch (value.tag) {
    case JValTag.Bool:
      return ok(value.value);
    case JValTag.String:
      return ok(value.value.length === 4 && value.value.toLowerCase() === "true" && /^[\x00-\x7f]*$/u.test(value.value));
    case JValTag.Null:
    case JValTag.Int:
    case JValTag.Decimal:
    case JValTag.Double:
    case JValTag.Date:
    case JValTag.List:
    case JValTag.Map:
      return fail(elError);
  }
  return assertNever(value);
}

export function toLong(value: JVal): Eval<bigint> {
  if (isBlank(value)) return ok(0n);
  switch (value.tag) {
    case JValTag.Int:
      return ok(value.value);
    case JValTag.Decimal:
      return ok(BigInt.asIntN(64, truncated(value.coefficient, value.scale)));
    case JValTag.Double:
      return ok(wholeOfDouble(value.bits, 2n ** 63n));
    case JValTag.String: {
      // dynamic-only(extension CIB-LIM-0010): `Long.valueOf` reads Unicode digits the kernel does not model.
      if (!isAscii(value.value)) return unsupported("juel.nonAsciiText");
      const parsed = parseJavaLong(value.value);
      return parsed === null ? fail(elError) : ok(parsed);
    }
    case JValTag.Null:
    case JValTag.Bool:
    case JValTag.Date:
    case JValTag.List:
    case JValTag.Map:
      return fail(elError);
  }
  return assertNever(value);
}

/** `coefficient × 10^-scale` truncated toward zero. */
function truncated(coefficient: bigint, scale: bigint): bigint {
  return scale >= 0n ? coefficient / 10n ** scale : coefficient * 10n ** -scale;
}

export type Decimal = readonly [bigint, bigint];

export function toDecimal(value: JVal): Eval<Decimal> {
  if (isBlank(value)) return ok([0n, 0n]);
  switch (value.tag) {
    case JValTag.Decimal:
      return ok([value.coefficient, value.scale]);
    case JValTag.Int:
      // `new BigDecimal(value.doubleValue())` rounds an Integer beyond 2^53 first (`TypeConverterImpl.java:69-71`).
      return exactDecimal(doubleOfDecimal(value.value, 0n));
    case JValTag.Double:
      return exactDecimal(value.bits);
    case JValTag.String: {
      // dynamic-only(extension CIB-LIM-0010): `new BigDecimal(String)` reads Unicode digits the kernel does not model.
      if (!isAscii(value.value)) return unsupported("juel.nonAsciiText");
      return decimalText(value.value);
    }
    case JValTag.Null:
    case JValTag.Bool:
    case JValTag.Date:
    case JValTag.List:
    case JValTag.Map:
      return fail(elError);
  }
  return assertNever(value);
}

/** `new BigDecimal(double)`; an infinity or a NaN is a `NumberFormatException`. */
function exactDecimal(bits: bigint): Eval<Decimal> {
  const exact = decimalOfDouble(bits);
  return exact === null ? fail(elError) : ok(exact);
}

/** `new BigDecimal(String)`: sign, digits with at most one point and at least one digit, an optional exponent. */
function decimalText(source: string): Eval<Decimal> {
  const numeral = decimalNumeral(source.replace(/^[+-]/u, ""));
  if (numeral === null) return fail(elError);
  const [digits, exponent] = numeral;
  // dynamic-only(capacity CIB-LIM-0209): counted as written, before the conversion, whose work grows with them.
  if (digits.length > decimalBound) return unsupported("juel.decimalRange");
  const scale = -exponent;
  if (scale < -2147483648n || scale > 2147483647n) return fail(elError);
  // dynamic-only(capacity CIB-LIM-0010): a scale this large is exact in Java but unbounded work here.
  if (scale > decimalBound || scale < -decimalBound) return unsupported("juel.decimalRange");
  const magnitude = BigInt(digits);
  return ok([source.startsWith("-") ? -magnitude : magnitude, scale]);
}

/** The bits of `value` as a Double (`TypeConverterImpl.coerceToDouble`). */
export function toDouble(value: JVal): Eval<bigint> {
  if (isBlank(value)) return ok(0n);
  switch (value.tag) {
    case JValTag.Int:
      return ok(doubleOfDecimal(value.value, 0n));
    case JValTag.Decimal:
      return ok(doubleOfDecimal(value.coefficient, value.scale));
    case JValTag.Double:
      return ok(value.bits);
    case JValTag.String: {
      const numeral = doubleNumeral(value.value);
      if (numeral === null) return fail(elError);
      // dynamic-only(capacity CIB-LIM-0209): counted as written, before the conversion, whose work grows with them.
      return digitCount(numeral) > decimalBound ? unsupported("juel.decimalRange") : ok(nearestDouble(numeral));
    }
    case JValTag.Null:
    case JValTag.Bool:
    case JValTag.Date:
    case JValTag.List:
    case JValTag.Map:
      return fail(elError);
  }
  return assertNever(value);
}

export function toText(value: JVal): Eval<string> {
  switch (value.tag) {
    case JValTag.Null:
      return ok("");
    case JValTag.Bool:
      return ok(value.value ? "true" : "false");
    case JValTag.Int:
      return ok(value.value.toString());
    case JValTag.Decimal:
      return ok(decimalString(value.coefficient, value.scale));
    case JValTag.Double:
      return ok(textOfDouble(value.bits));
    case JValTag.String:
      return ok(value.value);
    case JValTag.Date:
      // dynamic-only(interpretation CIB-LIM-0211): `Date.toString` reads the JVM's zone and drops the milliseconds.
      return unsupported("juel.dateText");
    case JValTag.List:
    case JValTag.Map:
      // dynamic-only(extension CIB-LIM-0010): Java renders a collection by its host class.
      return unsupported("juel.collectionText");
  }
  return assertNever(value);
}

/** `BigDecimal.toString`: plain notation unless the scale is negative or the adjusted exponent is below −6. */
function decimalString(coefficient: bigint, scale: bigint): string {
  const sign = coefficient < 0n ? "-" : "";
  const digits = (coefficient < 0n ? -coefficient : coefficient).toString();
  const adjusted = -scale + BigInt(digits.length - 1);
  if (scale >= 0n && adjusted >= -6n) {
    if (scale === 0n) return sign + digits;
    const point = digits.length - Number(scale);
    return point > 0
      ? `${sign}${digits.slice(0, point)}.${digits.slice(point)}`
      : `${sign}0.${"0".repeat(-point)}${digits}`;
  }
  const mantissa = digits.length > 1 ? `${digits.slice(0, 1)}.${digits.slice(1)}` : digits;
  return `${sign}${mantissa}E${adjusted > 0n ? "+" : ""}${adjusted.toString()}`;
}

/** A String with `.`, `e` or `E` (`NumberOperations.isDotEe`). */
export function dotEe(value: JVal): boolean {
  switch (value.tag) {
    case JValTag.String:
      return /[.eE]/u.test(value.value);
    case JValTag.Null:
    case JValTag.Bool:
    case JValTag.Int:
    case JValTag.Decimal:
    case JValTag.Double:
    case JValTag.Date:
    case JValTag.List:
    case JValTag.Map:
      return false;
  }
  return assertNever(value);
}

// UTF-16
//
// The searches Java's `String` methods make, by code unit, in time linear in both texts (Knuth, Morris, Pratt). The
// built-in `replaceAll`, `includes`, `indexOf` and `lastIndexOf` are not used: V8 compares again from every place where a
// long part of the needle matched. With a needle of one letter but for its middle, in 1,050,624 of that letter, a
// `replaceAll` took 214 ms for 1,024 letters, 985 ms for 4,096 and more than 18 s for 525,312 (Node 26.14, 2026-12-27),
// and a Workflow activation has 5 s.

/**
 * Calls `found` with the start of each match of the nonempty `needle`, ascending, until it answers `false`. The match after
 * one begins behind it, or, where `overlapping`, at any later unit.
 */
function eachMatch(needle: string, haystack: string, overlapping: boolean, found: (start: number) => boolean): void {
  if (needle.length > haystack.length) return;
  // Per unit of the needle, the length of the longest proper prefix of it that ends there: a typed array, as a needle can
  // be as long as any computed text.
  const borders = new Int32Array(needle.length);
  const extended = (matched: number, unit: number): number => {
    let length = matched;
    while (length > 0 && needle.charCodeAt(length) !== unit) length = borders[length - 1] as number;
    return needle.charCodeAt(length) === unit ? length + 1 : length;
  };
  for (let at = 1, border = 0; at < needle.length; at += 1) {
    border = extended(border, needle.charCodeAt(at));
    borders[at] = border;
  }
  for (let at = 0, matched = 0; at < haystack.length; at += 1) {
    matched = extended(matched, haystack.charCodeAt(at));
    if (matched < needle.length) continue;
    if (!found(at + 1 - needle.length)) return;
    matched = overlapping ? borders[needle.length - 1] as number : 0;
  }
}

/** Java `String.indexOf`: the first start of `needle`, or -1; an empty one starts at 0. */
export function firstIndex(needle: string, haystack: string): number {
  let first = needle.length === 0 ? 0 : -1;
  if (first < 0) eachMatch(needle, haystack, false, (start) => { first = start; return false; });
  return first;
}

/** Java `String.lastIndexOf`: the last start of `needle`, or -1; an empty one starts at the end. */
export function lastIndex(needle: string, haystack: string): number {
  let last = needle.length === 0 ? haystack.length : -1;
  if (last < 0) eachMatch(needle, haystack, true, (start) => { last = start; return true; });
  return last;
}

/** The matches of `target` in `value` that `replaceUnits` replaces. */
export function matchCount(target: string, value: string): number {
  let count = target.length === 0 ? value.length + 1 : 0;
  if (target.length > 0) eachMatch(target, value, false, () => { count += 1; return true; });
  return count;
}

/**
 * Java `String.replace(CharSequence, CharSequence)`: every match of `target`, left to right, becomes `replacement`, taken
 * literally; an empty target matches before each unit and at the end.
 */
export function replaceUnits(target: string, replacement: string, value: string): string {
  let out = "";
  let from = 0;
  const replace = (start: number): boolean => {
    out += value.slice(from, start) + replacement;
    from = start + target.length;
    return true;
  };
  if (target.length === 0) for (let start = 0; start <= value.length; start += 1) replace(start);
  else eachMatch(target, value, false, replace);
  return out + value.slice(from);
}

/**
 * The longest text an expression computes, in UTF-16 code units (owner decision 2026-12-28). It bounds the time of one
 * evaluation: a host that gives a step a few seconds repeats one that takes longer, so an instance would never pass it. It
 * is a figure of its own, not derived from the longest text the value domain stores (`Bounds.textBytes`): four texts of
 * that length joined reach it, and one `replace` over stored texts can pass it.
 */
export const textCapacity = 32_768;

/**
 * The computed text of `length` code units that `build` makes, refused before it is built where it is longer than
 * `textCapacity`: every rule that can lengthen a text, `concat`, `replace` and a composite text, builds it here.
 */
export function computedText<T>(length: number, build: () => Eval<T>): Eval<T> {
  // dynamic-only(capacity CIB-LIM-0209): the length depends on the run's data.
  return length <= textCapacity ? build() : unsupported("juel.textCapacity");
}

/** `left` followed by `right`. */
export function joinText(left: string, right: string): Eval<string> {
  return computedText(left.length + right.length, () => ok(left + right));
}

// Operand classes (NumberOperations, BooleanOperations; EL §1.7 to §1.11)
//
// Java's binary operators test their operands' classes in a fixed order, and the first class either operand has decides
// the rule. Each order below is a class per kind, named after the Java class the rule tests, with its rank in that order:
// the kind of an operand is read once, exhaustively, so a new kind decides where it ranks.

/** Of two operand classes, the one that decides: the higher ranked, the right one on a tie. */
export function deciding<T>(rank: (value: T) => number, left: T, right: T): T {
  return rank(left) > rank(right) ? left : right;
}

export function isNull(value: JVal): boolean {
  switch (value.tag) {
    case JValTag.Null:
      return true;
    case JValTag.Bool:
    case JValTag.Int:
    case JValTag.Decimal:
    case JValTag.Double:
    case JValTag.Date:
    case JValTag.String:
    case JValTag.List:
    case JValTag.Map:
      return false;
  }
  return assertNever(value);
}

export function isList(value: JVal): boolean {
  switch (value.tag) {
    case JValTag.List:
      return true;
    case JValTag.Null:
    case JValTag.Bool:
    case JValTag.Int:
    case JValTag.Decimal:
    case JValTag.Double:
    case JValTag.Date:
    case JValTag.String:
    case JValTag.Map:
      return false;
  }
  return assertNever(value);
}

export function isMap(value: JVal): boolean {
  switch (value.tag) {
    case JValTag.Map:
      return true;
    case JValTag.Null:
    case JValTag.Bool:
    case JValTag.Int:
    case JValTag.Decimal:
    case JValTag.Double:
    case JValTag.Date:
    case JValTag.String:
    case JValTag.List:
      return false;
  }
  return assertNever(value);
}

/**
 * What decides `NumberOperations.add`, `sub`, `mul`, `div` and `mod`: a BigDecimal, then a Double or a String in floating
 * notation (`isDotEe`), then a Long; two nulls make 0.
 */
export enum NumberClass {
  Absent = "absent",
  Long = "long",
  Double = "double",
  BigDecimal = "bigDecimal",
}

export function numberRank(value: NumberClass): number {
  switch (value) {
    case NumberClass.Absent:
      return 0;
    case NumberClass.Long:
      return 1;
    case NumberClass.Double:
      return 2;
    case NumberClass.BigDecimal:
      return 3;
  }
  return assertNever(value);
}

export function numberClass(value: JVal): NumberClass {
  switch (value.tag) {
    case JValTag.Null:
      return NumberClass.Absent;
    case JValTag.Decimal:
      return NumberClass.BigDecimal;
    case JValTag.Double:
      return NumberClass.Double;
    case JValTag.String:
      return dotEe(value) ? NumberClass.Double : NumberClass.Long;
    case JValTag.Bool:
    case JValTag.Int:
    case JValTag.Date:
    case JValTag.List:
    case JValTag.Map:
      return NumberClass.Long;
  }
  return assertNever(value);
}

export enum OrderClassTag {
  Incomparable = "incomparable",
  Boolean = "boolean",
  Date = "date",
  Text = "text",
  Long = "long",
  Double = "double",
  BigDecimal = "bigDecimal",
}

/**
 * What decides `BooleanOperations.lt0`: a BigDecimal, then a Double, then a Long, then a String; two Booleans or two
 * Dates compare, and anything else is no `Comparable`.
 */
export type OrderClass =
  | { readonly tag: OrderClassTag.Incomparable }
  | { readonly tag: OrderClassTag.Boolean; readonly value: boolean }
  | { readonly tag: OrderClassTag.Date; readonly epochMs: bigint }
  | { readonly tag: OrderClassTag.Text }
  | { readonly tag: OrderClassTag.Long }
  | { readonly tag: OrderClassTag.Double }
  | { readonly tag: OrderClassTag.BigDecimal };

export function orderRank(value: OrderClass): number {
  switch (value.tag) {
    case OrderClassTag.Incomparable:
      return 0;
    case OrderClassTag.Boolean:
    case OrderClassTag.Date:
      return 1;
    case OrderClassTag.Text:
      return 2;
    case OrderClassTag.Long:
      return 3;
    case OrderClassTag.Double:
      return 4;
    case OrderClassTag.BigDecimal:
      return 5;
  }
  return assertNever(value);
}

export function orderClass(value: JVal): OrderClass {
  switch (value.tag) {
    case JValTag.Decimal:
      return { tag: OrderClassTag.BigDecimal };
    case JValTag.Double:
      return { tag: OrderClassTag.Double };
    case JValTag.Int:
      return { tag: OrderClassTag.Long };
    case JValTag.String:
      return { tag: OrderClassTag.Text };
    case JValTag.Bool:
      return { tag: OrderClassTag.Boolean, value: value.value };
    case JValTag.Date:
      return { tag: OrderClassTag.Date, epochMs: value.epochMs };
    case JValTag.Null:
    case JValTag.List:
    case JValTag.Map:
      return { tag: OrderClassTag.Incomparable };
  }
  return assertNever(value);
}

export enum EqualClassTag {
  ByEquals = "byEquals",
  Text = "text",
  Boolean = "boolean",
  Long = "long",
  Double = "double",
  BigDecimal = "bigDecimal",
  Absent = "absent",
}

/**
 * What decides `BooleanOperations.eq`: a null, then a BigDecimal, a Double, a Long, a Boolean and a String; two
 * collections or Dates are compared by `equals`, which reads the right one as the context value it is.
 */
export type EqualClass =
  | { readonly tag: EqualClassTag.ByEquals; readonly value: Value }
  | { readonly tag: EqualClassTag.Text }
  | { readonly tag: EqualClassTag.Boolean }
  | { readonly tag: EqualClassTag.Long }
  | { readonly tag: EqualClassTag.Double }
  | { readonly tag: EqualClassTag.BigDecimal }
  | { readonly tag: EqualClassTag.Absent };

export function equalRank(value: EqualClass): number {
  switch (value.tag) {
    case EqualClassTag.ByEquals:
      return 0;
    case EqualClassTag.Text:
      return 1;
    case EqualClassTag.Boolean:
      return 2;
    case EqualClassTag.Long:
      return 3;
    case EqualClassTag.Double:
      return 4;
    case EqualClassTag.BigDecimal:
      return 5;
    case EqualClassTag.Absent:
      return 6;
  }
  return assertNever(value);
}

export function equalClass(value: JVal): EqualClass {
  switch (value.tag) {
    case JValTag.Null:
      return { tag: EqualClassTag.Absent };
    case JValTag.Decimal:
      return { tag: EqualClassTag.BigDecimal };
    case JValTag.Double:
      return { tag: EqualClassTag.Double };
    case JValTag.Int:
      return { tag: EqualClassTag.Long };
    case JValTag.Bool:
      return { tag: EqualClassTag.Boolean };
    case JValTag.String:
      return { tag: EqualClassTag.Text };
    case JValTag.Date:
      return { tag: EqualClassTag.ByEquals, value: { tag: ValueTag.Date, epochMs: value.epochMs } };
    case JValTag.List:
      return { tag: EqualClassTag.ByEquals, value: { tag: ValueTag.List, items: value.items } };
    case JValTag.Map:
      return { tag: EqualClassTag.ByEquals, value: { tag: ValueTag.Map, entries: value.entries } };
  }
  return assertNever(value);
}
