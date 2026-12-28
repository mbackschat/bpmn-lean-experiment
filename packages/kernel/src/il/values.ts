/**
 * The portable value domain (docs/kernel/semantics/DATA-SEMANTICS-SPEC.md#values), transcribed from
 * `Kernel/IL/Values.lean`: part of the IL so that admission refuses a literal outside it, as it refuses every static
 * shape (`admission/data.ts` `literal`). `state/values.ts` checks every input's values against it and features
 * measure submissions by it, through `hooks.ts`, which re-exports both.
 */
import { withinYears } from "./moment.js";
// Decision tables reach the date texts through this module, as Lean's `Kernel.IL.Values` imports `Kernel.IL.Moment` publicly,
// so `il/moment.ts` keeps five direct importers (guard 15).
export { columnDateTime, localDateTime, zonedDateTime } from "./moment.js";
import {
  NullTypeTag, ValueTag, assertNever, carrierOf, compareStrings, intClassWireName, utf8ByteSize, valueNullType, type Bounds, type Value,
} from "./types.js";

/** A named value, a Map entry's or a variable's. */
type Binding = readonly [string, Value];

/**
 * Bytes `JSON.stringify` emits for `text` as a JSON string, quotes included: a quote, a backslash and the five named
 * controls take two bytes, every other control six (`\u00XX`). Every escaped byte is ASCII, so the census runs over the
 * UTF-8 bytes.
 */
export function stringBytes(text: string): number {
  let total = 2;
  for (const char of text) {
    const code = char.codePointAt(0) ?? 0;
    const named = code === 0x08 || code === 0x09 || code === 0x0a || code === 0x0c || code === 0x0d || code === 0x22 || code === 0x5c;
    total += code >= 0x80 ? utf8ByteSize(char) : named ? 2 : code < 0x20 ? 6 : 1;
  }
  return total;
}

/** Bytes of a JSON array whose members take `sizes`, brackets and separators included. */
export function arrayBytes(sizes: readonly number[]): number {
  return 2 + sizes.reduce((sum, size) => sum + size, 0) + Math.max(0, sizes.length - 1);
}

const shellBytes = (shell: string): number => utf8ByteSize(shell);

/** The bytes `,"carrier":"<name>"` adds to an Integer's canonical form, none for the class the wire omits (`Kernel.valueBytes`). */
function wireCarrierBytes(name: string | null): number {
  return name === null ? 0 : shellBytes(",\"carrier\":\"\"") + utf8ByteSize(name);
}

/**
 * The canonical JSON bytes of a portable value: no whitespace, `kind` before `value` (or `coefficient` and `scale`),
 * Map entries `name` before `value`; the field order changes no count. A String List is outside the portable value
 * arms and has no measure.
 */
export function valueBytes(value: Value): number | null {
  switch (value.tag) {
    case ValueTag.Null:
      // A typed null is outside the portable arms (`NullType`).
      return valueNullType(value).tag === NullTypeTag.Untyped ? shellBytes("{\"kind\":\"null\"}") : null;
    case ValueTag.Bool:
      return shellBytes("{\"kind\":\"boolean\",\"value\":}") + utf8ByteSize(String(value.value));
    case ValueTag.Int:
      return shellBytes("{\"kind\":\"integer\",\"value\":}") + utf8ByteSize(String(value.value)) +
        wireCarrierBytes(intClassWireName(carrierOf(value)));
    case ValueTag.Decimal:
      return shellBytes("{\"kind\":\"decimal\",\"coefficient\":,\"scale\":}") + stringBytes(value.coefficient.toString()) +
        utf8ByteSize(String(value.scale));
    case ValueTag.String:
      return shellBytes("{\"kind\":\"string\",\"value\":}") + stringBytes(value.value);
    case ValueTag.Double:
      return shellBytes("{\"kind\":\"double\",\"bits\":}") + stringBytes(value.bits.toString());
    case ValueTag.Date:
      return shellBytes("{\"kind\":\"date\",\"epochMs\":}") + stringBytes(value.epochMs.toString());
    case ValueTag.StringList:
      return null;
    case ValueTag.List: {
      const items = itemsBytes(value.items);
      return items === null ? null : shellBytes("{\"kind\":\"list\",\"value\":}") + arrayBytes(items);
    }
    case ValueTag.Map: {
      const entries = entriesBytes(value.entries);
      return entries === null ? null : shellBytes("{\"kind\":\"map\",\"value\":}") + arrayBytes(entries);
    }
    case ValueTag.Opaque:
      // The digest and size, never the content, which the host holds and bounds (CIB stores a value of any size).
      return shellBytes("{\"kind\":\"opaque\",\"type\":,\"digest\":,\"size\":}") + stringBytes(value.value.type) +
        stringBytes(value.value.digest) + utf8ByteSize(String(value.value.size));
  }
  return assertNever(value);
}

function itemsBytes(items: readonly Value[]): readonly number[] | null {
  const sizes: number[] = [];
  for (const item of items) {
    const size = valueBytes(item);
    if (size === null) return null;
    sizes.push(size);
  }
  return sizes;
}

/** Each entry as `{"name":…,"value":…}`. */
export function entriesBytes(entries: readonly Binding[]): readonly number[] | null {
  const sizes: number[] = [];
  for (const [name, value] of entries) {
    const size = valueBytes(value);
    if (size === null) return null;
    sizes.push(shellBytes("{\"name\":,\"value\":}") + stringBytes(name) + size);
  }
  return sizes;
}

/** A Decimal in canonical form: zero at scale 0; else scale `0..6`, a signed 64-bit coefficient, no trailing zero at a positive scale. */
export function canonicalDecimal(coefficient: bigint, scale: bigint): boolean {
  if (coefficient === 0n) return scale === 0n;
  return scale >= 0n && scale <= 6n && BigInt.asIntN(64, coefficient) === coefficient && (scale === 0n || coefficient % 10n !== 0n);
}

/** Map keys of at most `bounds.textBytes` UTF-8 bytes, in strictly increasing Unicode-scalar order. */
function keysInDomain(bounds: Bounds, entries: readonly Binding[]): boolean {
  return entries.every(([key], index) => utf8ByteSize(key) <= bounds.textBytes &&
    (index === 0 || compareStrings(entries[index - 1]?.[0] ?? "", key) < 0));
}

/** The largest portable Integer, 2^53 − 1, the one owner of that bound. */
export const integerBound = 9007199254740991;

/** Whether an Integer lies in the portable range ±(2^53 − 1), the one owner of the range for a stored and a computed one. */
export function portableInteger(value: number | bigint): boolean {
  return -integerBound <= value && value <= integerBound;
}

/**
 * The value nodes of `value`, the root included, when every node lies in the portable domain under `bounds` and no
 * container is nested deeper than `bounds.containerLevels` counting from `depth` containers above it; `null` otherwise.
 * Integers of any class, every Double its type can hold (`KeptDouble`), a Date of the years 1 to 9999, which its text can
 * name (`withinYears`), and an opaque value's digest within `bounds.textBytes`. A String List is outside the portable arms
 * at every depth, and so is a typed null until Product 2's forms deliver one, so every input carrying one is rejected
 * (`value-outside-domain`).
 */
function domainNodes(bounds: Bounds, value: Value, depth: number): number | null {
  switch (value.tag) {
    case ValueTag.Null:
      return valueNullType(value).tag === NullTypeTag.Untyped ? 1 : null;
    case ValueTag.Bool:
      return 1;
    case ValueTag.Int:
      return Number.isSafeInteger(value.value) && portableInteger(value.value) ? 1 : null;
    case ValueTag.Decimal:
      return canonicalDecimal(value.coefficient, BigInt(value.scale)) ? 1 : null;
    case ValueTag.String:
      return utf8ByteSize(value.value) <= bounds.textBytes ? 1 : null;
    case ValueTag.Double:
      return 1;
    case ValueTag.Date:
      return withinYears(value.epochMs) ? 1 : null;
    case ValueTag.StringList:
      return null;
    case ValueTag.List:
      return depth < bounds.containerLevels && value.items.length <= bounds.containerMembers
        ? memberNodes(bounds, value.items, depth + 1)
        : null;
    case ValueTag.Map:
      return depth < bounds.containerLevels && value.entries.length <= bounds.containerMembers && keysInDomain(bounds, value.entries)
        ? memberNodes(bounds, value.entries.map(([, member]) => member), depth + 1)
        : null;
    case ValueTag.Opaque:
      return utf8ByteSize(value.value.digest) <= bounds.textBytes ? 1 : null;
  }
  return assertNever(value);
}

function memberNodes(bounds: Bounds, members: readonly Value[], depth: number): number | null {
  let total = 1;
  for (const member of members) {
    const nodes = domainNodes(bounds, member, depth);
    if (nodes === null) return null;
    total += nodes;
  }
  return total;
}

/**
 * Whether `value` may be a variable's value under `bounds`: a portable value within every bound, or a `stringList` as a
 * whole variable value with at most `containerMembers` Strings of at most `textBytes` bytes, the bounds its wire form
 * has (DATA-SEMANTICS-SPEC "Values").
 */
export function inValueDomain(bounds: Bounds, value: Value): boolean {
  switch (value.tag) {
    case ValueTag.StringList:
      return value.items.length <= bounds.containerMembers && value.items.every((item) => utf8ByteSize(item) <= bounds.textBytes);
    case ValueTag.Null:
    case ValueTag.Bool:
    case ValueTag.Int:
    case ValueTag.Decimal:
    case ValueTag.Double:
    case ValueTag.Date:
    case ValueTag.String:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.Opaque: {
      const nodes = domainNodes(bounds, value, 0);
      const bytes = valueBytes(value);
      return nodes !== null && nodes <= bounds.valueNodes && bytes !== null && bytes <= bounds.canonicalBytes;
    }
  }
  return assertNever(value);
}
