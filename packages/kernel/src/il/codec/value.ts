/**
 * JSON combinators and the Value codec, transcribed from `Kernel/IL/Codec/Value.lean` and the Lean derived JSON
 * instances `Kernel/IL/Codec.lean` relies on: the structure, constructor and enum readers every IL codec is built from,
 * and a `Value` in the scenario contract's `variableValue` form. Part of `il/codec.ts`, which re-exports what other
 * modules read.
 */
import {
  IntClass, NullTypeTag, OpaqueType, ValueTag, assertNever, carrierOf, compareStrings, intClassInRange, intClassWireName, intValue, keptDouble, nullValue, valueNullType,
  type NullType, type Value,
} from "../types.js";
import type { Binding } from "../../state.js";

export type JsonValue =
  | null
  | boolean
  | number
  | string
  | readonly JsonValue[]
  | { readonly [key: string]: JsonValue };

export type Decoded<T> = { readonly ok: true; readonly value: T } | { readonly ok: false; readonly refusal: string };

export enum ShapeTag {
  Leaf = "leaf",
  List = "list",
  Option = "option",
  Pair = "pair",
  Struct = "struct",
  Inductive = "inductive",
}

type ShapeFields = readonly (readonly [key: string, shape: Shape])[];

/**
 * What a codec reads, as data, so a check can walk every field of the IL without a list of its own
 * (`packages/kernel/test/evaluation-sites.test.ts`). The combinators below derive it; a codec written by hand is a leaf
 * with one JSON value it accepts.
 */
export type Shape =
  | Readonly<{ tag: ShapeTag.Leaf; sample: JsonValue }>
  | Readonly<{ tag: ShapeTag.List; item: Shape }>
  | Readonly<{ tag: ShapeTag.Option; item: Shape }>
  | Readonly<{ tag: ShapeTag.Pair; first: Shape; second: Shape }>
  | Readonly<{ tag: ShapeTag.Struct; name: string; fields: ShapeFields }>
  | Readonly<{ tag: ShapeTag.Inductive; name: string; constructors: readonly (readonly [tag: string, fields: ShapeFields])[] }>;

export interface Codec<T> {
  readonly decode: (json: unknown) => Decoded<T>;
  readonly encode: (value: T) => JsonValue;
  readonly shape: Shape;
}

export const leaf = (sample: JsonValue): Shape => ({ tag: ShapeTag.Leaf, sample });

/** The untyped view the generic structure and constructor tables work through. */
interface LooseCodec {
  readonly decode: (json: unknown) => Decoded<unknown>;
  readonly encode: (value: unknown) => JsonValue;
  readonly shape: Shape;
}

type Fields<T> = { readonly [K in keyof T]-?: Codec<T[K]> };

type Constructors<T extends { readonly tag: string }> = {
  readonly [K in T["tag"]]: Fields<Omit<Extract<T, { readonly tag: K }>, "tag">>;
};

export function accept<T>(value: T): Decoded<T> {
  return { ok: true, value };
}

export function refuseDecoding<T>(refusal: string): Decoded<T> {
  return { ok: false, refusal };
}

export function isObject(json: unknown): json is Readonly<Record<string, unknown>> {
  return typeof json === "object" && json !== null && !Array.isArray(json);
}

/** Lean's `Json.getObjVal?`: the key must be present. */
export function objVal(json: unknown, key: string): Decoded<unknown> {
  if (!isObject(json)) {
    return refuseDecoding("object expected");
  }
  return Object.hasOwn(json, key) ? accept(json[key]) : refuseDecoding(`property not found: ${key}`);
}

/** Lean's `Json.getObjValD`: an absent key, or a non-object, reads as `null`. */
export function objValD(json: unknown, key: string): unknown {
  return isObject(json) && Object.hasOwn(json, key) ? json[key] : null;
}

/** Lean's `Json.getTag?`: a string, or the only key of an object. */
export function tagOf(json: unknown): string | null {
  if (typeof json === "string") {
    return json;
  }
  if (isObject(json)) {
    const keys = Object.keys(json);
    return keys.length === 1 ? (keys[0] ?? null) : null;
  }
  return null;
}

export function loose<T>(codec: Codec<T>): LooseCodec {
  return codec as unknown as LooseCodec;
}

export const string: Codec<string> = {
  decode: (json) => (typeof json === "string" ? accept(json) : refuseDecoding("String expected")),
  encode: (value) => value,
  shape: leaf("x"),
};

export const bool: Codec<boolean> = {
  decode: (json) => (typeof json === "boolean" ? accept(json) : refuseDecoding("Bool expected")),
  encode: (value) => value,
  shape: leaf(false),
};

export const nat: Codec<number> = {
  decode: (json) =>
    typeof json === "number" && Number.isSafeInteger(json) && json >= 0
      ? accept(json)
      : refuseDecoding("Natural number expected"),
  encode: (value) => value,
  shape: leaf(0),
};

export const int: Codec<number> = {
  decode: (json) =>
    typeof json === "number" && Number.isSafeInteger(json) ? accept(json) : refuseDecoding("Integer expected"),
  encode: (value) => value,
  shape: leaf(0),
};

/**
 * `refusal` placed under `context`, keeping its stable `codec.*` code first: Lean's decoders pass a nested refusal on
 * unchanged, so a code found inside a list, structure or constructor must still lead (`il/codec.ts`'s `coded`).
 */
function nested(context: string, refusal: string): string {
  const code = /^codec\.[A-Za-z]+: /u.exec(refusal)?.[0];
  return code === undefined ? `${context}: ${refusal}` : `${code}${context}: ${refusal.slice(code.length)}`;
}

export function list<T>(item: Codec<T>): Codec<readonly T[]> {
  return {
    decode: (json) => {
      if (!Array.isArray(json)) {
        return refuseDecoding("expected JSON array");
      }
      const items: T[] = [];
      for (const [index, entry] of json.entries()) {
        const decoded = item.decode(entry);
        if (!decoded.ok) {
          return refuseDecoding(nested(`[${index}]`, decoded.refusal));
        }
        items.push(decoded.value);
      }
      return accept(items);
    },
    encode: (values) => values.map(item.encode),
    shape: { tag: ShapeTag.List, item: item.shape },
  };
}

export function option<T>(inner: Codec<T>): Codec<T | null> {
  return {
    decode: (json) => (json === null ? accept(null) : inner.decode(json)),
    encode: (value) => (value === null ? null : inner.encode(value)),
    shape: { tag: ShapeTag.Option, item: inner.shape },
  };
}

export function pair<A, B>(first: Codec<A>, second: Codec<B>): Codec<readonly [A, B]> {
  return {
    decode: (json) => {
      if (!Array.isArray(json) || json.length !== 2) {
        return refuseDecoding("expected pair");
      }
      const a = first.decode(json[0]);
      if (!a.ok) {
        return a;
      }
      const b = second.decode(json[1]);
      return b.ok ? accept([a.value, b.value] as const) : b;
    },
    encode: (value) => [first.encode(value[0]), second.encode(value[1])],
    shape: { tag: ShapeTag.Pair, first: first.shape, second: second.shape },
  };
}

/** A Lean structure: every field in declaration order, each read through `getObjValD`. */
export function struct<T>(name: string, fields: Fields<T>): Codec<T> {
  const entries = Object.entries(fields).map(([key, codec]) => [key, loose(codec as Codec<unknown>)] as const);
  return {
    decode: (json) => {
      const out: Record<string, unknown> = {};
      for (const [key, codec] of entries) {
        const decoded = codec.decode(objValD(json, key));
        if (!decoded.ok) {
          return refuseDecoding(nested(`${name}.${key}`, decoded.refusal));
        }
        out[key] = decoded.value;
      }
      return accept(out as T);
    },
    encode: (value) => {
      const record = value as Readonly<Record<string, unknown>>;
      return Object.fromEntries(entries.map(([key, codec]) => [key, codec.encode(record[key])]));
    },
    shape: { tag: ShapeTag.Struct, name, fields: entries.map(([key, codec]) => [key, codec.shape] as const) },
  };
}

/** A Lean inductive with named constructor arguments; a constructor with no arguments is nullary. */
export function inductive<T extends { readonly tag: string }>(name: string, constructors: Constructors<T>): Codec<T> {
  const table = new Map(
    Object.entries(constructors).map(([tag, fields]) => [
      tag,
      Object.entries(fields as Readonly<Record<string, Codec<unknown>>>).map(
        ([key, codec]) => [key, loose(codec)] as const,
      ),
    ]),
  );
  return {
    decode: (json) => {
      const tag = tagOf(json);
      if (tag === null) {
        return refuseDecoding(`${name}: no inductive tag found`);
      }
      const fields = table.get(tag);
      if (fields === undefined) {
        return refuseDecoding(`${name}: no inductive constructor matched`);
      }
      const out: Record<string, unknown> = { tag };
      if (fields.length === 0) {
        return accept(out as T);
      }
      const payload = objVal(json, tag);
      if (!payload.ok) {
        return refuseDecoding(nested(`${name}.${tag}`, payload.refusal));
      }
      for (const [key, codec] of fields) {
        const raw = objVal(payload.value, key);
        const decoded = raw.ok ? codec.decode(raw.value) : raw;
        if (!decoded.ok) {
          return refuseDecoding(nested(`${name}.${tag}.${key}`, decoded.refusal));
        }
        out[key] = decoded.value;
      }
      return accept(out as T);
    },
    encode: (value) => {
      const fields = table.get(value.tag) ?? [];
      if (fields.length === 0) {
        return value.tag;
      }
      const record = value as unknown as Readonly<Record<string, unknown>>;
      return { [value.tag]: Object.fromEntries(fields.map(([key, codec]) => [key, codec.encode(record[key])])) };
    },
    shape: {
      tag: ShapeTag.Inductive, name,
      constructors: [...table].map(([tag, fields]) => [tag, fields.map(([key, codec]) => [key, codec.shape] as const)] as const),
    },
  };
}

/**
 * A decoder table over a wire kind whose members are an enum's values (the architecture's "codecs decode through
 * lookup tables that return a refusal code"): typed by the enum, so the compiler requires a decoder for every member,
 * which a `switch` over a plain string never checks, and read through a `Map`, so a kind outside the enum, an
 * `Object.prototype` name included, finds no decoder and the caller refuses it.
 */
export function kindTable<K extends string, D>(decoders: Readonly<Record<K, D>>): (kind: string) => D | undefined {
  const table = new Map<string, D>(Object.entries(decoders) as Array<[string, D]>);
  return (kind) => table.get(kind);
}

/** A Lean inductive whose constructors are all nullary, mirrored as a plain string enum. */
export function nullary<E extends string>(name: string, members: Readonly<Record<E, E>>): Codec<E> {
  const table = new Map<string, E>(Object.entries<E>(members));
  return {
    decode: (json) => {
      const tag = tagOf(json);
      const member = tag === null ? undefined : table.get(tag);
      return member === undefined ? refuseDecoding(`${name}: no inductive constructor matched`) : accept(member);
    },
    encode: (value) => value,
    shape: leaf([...table.keys()][0] ?? null),
  };
}

// Value: the scenario contract's `variableValue`, as `Kernel.Codec.valueFromJson` reads it.

/**
 * The Int a wire text spells in its one spelling, the contract's pattern: two spellings of one value would give one
 * document two digests.
 */
export function canonicalInt(text: string): bigint | null {
  return /^(?:0|-?[1-9][0-9]*)$/u.test(text) ? BigInt(text) : null;
}

function entryFromJson(entry: unknown): Decoded<Binding> {
  const name = string.decode(objValD(entry, "name"));
  if (!name.ok) {
    return name;
  }
  const raw = objVal(entry, "value");
  const value = raw.ok ? valueCodec.decode(raw.value) : raw;
  return value.ok ? accept([name.value, value.value] as const) : value;
}

/**
 * The refusal of a name-value list, a binding list or a Map value's entries, that repeats a name or breaks the wire
 * contract's canonical order, strictly ascending by Unicode scalar value (`contracts/README.md`, #152). Strict decoding
 * cannot see it: such a list re-encodes to its own text.
 */
export const bindingOrder = "codec.bindingOrder";

/**
 * The refusal of a Double no `Value` can hold (`KeptDouble`). The value is unreadable input like any other a decoder
 * refuses; its own code and text only say that sending it again fails again.
 */
export const valueOutsideDomain = "codec.valueOutsideDomain";

/**
 * An Integer value's number: one beyond the range a value may hold is refused as such, apart from the malformed, with or
 * without a fraction, since `JSON.parse` has rounded the fraction away. For the same reason the text names no number.
 */
const integerNumber = (json: unknown): Decoded<number> =>
  typeof json === "number" && Math.abs(json) > Number.MAX_SAFE_INTEGER
    ? refuseDecoding(`${valueOutsideDomain}: the integer cannot be represented; sending it again fails again`)
    : int.decode(json);

export function entriesFromJson(json: unknown): Decoded<readonly Binding[]> {
  const entries = list<Binding>({ decode: entryFromJson, encode: entryToJson, shape: leaf({ name: "x", value: { kind: "null" } }) }).decode(json);
  if (!entries.ok) return entries;
  const ascending = entries.value.every((entry, index) =>
    index === 0 || compareStrings(entries.value[index - 1]![0], entry[0]) < 0);
  return ascending ? entries : refuseDecoding(`${bindingOrder}: a name-value list repeats a name or breaks canonical order`);
}

/** One variable binding of the scenario contract. */
export type EntryJson = { readonly name: string; readonly value: JsonValue };

export function entryToJson(entry: Binding): EntryJson {
  return { name: entry[0], value: valueCodec.encode(entry[1]) };
}

export function mapDecoded<A, B>(decoded: Decoded<A>, wrap: (value: A) => B): Decoded<B> {
  return decoded.ok ? accept(wrap(decoded.value)) : decoded;
}

/**
 * An Integer's optional `carrier` member (`Codec.intClassOf`): absent is `Unknown`, and `Unknown` itself has no name,
 * so the wire spells each class one way.
 */
function intClassOf(json: unknown): Decoded<IntClass> {
  const named = (json as Record<string, unknown>)["carrier"];
  if (named === undefined) return accept(IntClass.Unknown);
  const name = string.decode(named);
  if (!name.ok) return name;
  const carrier = intClasses(name.value);
  return carrier === undefined ? refuseDecoding(`unknown integer carrier ${name.value}`) : accept(carrier);
}

const intClasses = kindTable<Exclude<IntClass, IntClass.Unknown>, IntClass>({
  [IntClass.Integer]: IntClass.Integer,
  [IntClass.Long]: IntClass.Long,
  [IntClass.Short]: IntClass.Short,
});

/**
 * A null's optional `type` member and, for an Integer type, its optional `carrier` (`Codec.nullTypeOf`): absent is the
 * untyped null. A member the type does not take is refused by strict decoding, which re-encodes the value.
 */
function nullTypeOf(json: unknown): Decoded<NullType> {
  const named = (json as Record<string, unknown>)["type"];
  if (named === undefined) return accept<NullType>({ tag: NullTypeTag.Untyped });
  const name = string.decode(named);
  if (!name.ok) return name;
  const decode = nullTypes(name.value);
  return decode === undefined ? refuseDecoding(`unknown null type ${name.value}`) : decode(json);
}

const nullTypes = kindTable<"boolean" | "integer" | "double" | "string" | "date", (json: unknown) => Decoded<NullType>>({
  boolean: () => accept<NullType>({ tag: NullTypeTag.Boolean }),
  integer: (json) => mapDecoded(intClassOf(json), (carrier): NullType => ({ tag: NullTypeTag.Int, carrier })),
  double: () => accept<NullType>({ tag: NullTypeTag.Double }),
  string: () => accept<NullType>({ tag: NullTypeTag.String }),
  date: () => accept<NullType>({ tag: NullTypeTag.Date }),
});

/** An opaque value's `type` member (`Codec.opaqueTypeOf`). */
function opaqueTypeOf(json: unknown): Decoded<OpaqueType> {
  const name = string.decode(objValD(json, "type"));
  if (!name.ok) return name;
  const type = opaqueTypes(name.value);
  return type === undefined ? refuseDecoding(`unknown opaque type ${name.value}`) : accept(type);
}

const opaqueTypes = kindTable<OpaqueType, OpaqueType>({
  [OpaqueType.File]: OpaqueType.File,
  [OpaqueType.Bytes]: OpaqueType.Bytes,
  [OpaqueType.Json]: OpaqueType.Json,
  [OpaqueType.Xml]: OpaqueType.Xml,
});

/** The members a typed null adds: `type`, then an Integer type's `carrier` (`Codec.nullTypeMembers`). */
function nullTypeMembers(type: NullType): Readonly<Record<string, JsonValue>> {
  switch (type.tag) {
    case NullTypeTag.Untyped: return {};
    case NullTypeTag.Boolean: return { type: "boolean" };
    case NullTypeTag.Int: {
      const carrier = intClassWireName(type.carrier);
      return carrier === null ? { type: "integer" } : { carrier, type: "integer" };
    }
    case NullTypeTag.Double: return { type: "double" };
    case NullTypeTag.String: return { type: "string" };
    case NullTypeTag.Date: return { type: "date" };
  }
  return assertNever(type);
}

const valueKinds: ReadonlyMap<string, (json: unknown) => Decoded<Value>> = new Map<
  string,
  (json: unknown) => Decoded<Value>
>([
  ["null", (json) => mapDecoded(nullTypeOf(json), (type): Value => nullValue(type))],
  ["boolean", (json) => mapDecoded(bool.decode(objValD(json, "value")), (value) => ({ tag: ValueTag.Bool, value }))],
  [
    "integer",
    (json) => {
      const value = integerNumber(objValD(json, "value"));
      if (!value.ok) return value;
      const carrier = intClassOf(json);
      if (!carrier.ok) return carrier;
      return intClassInRange(carrier.value, value.value)
        ? accept<Value>(intValue(value.value, carrier.value))
        : refuseDecoding(`integer ${value.value} outside its carrier's range`);
    },
  ],
  [
    "decimal",
    (json) => {
      const coefficient = string.decode(objValD(json, "coefficient"));
      if (!coefficient.ok) {
        return coefficient;
      }
      const parsed = canonicalInt(coefficient.value);
      if (parsed === null) {
        return refuseDecoding(`invalid decimal coefficient ${coefficient.value}`);
      }
      return mapDecoded(nat.decode(objValD(json, "scale")), (scale) => ({
        tag: ValueTag.Decimal,
        coefficient: parsed,
        scale,
      }));
    },
  ],
  [
    "double",
    (json) => {
      const bits = string.decode(objValD(json, "bits"));
      if (!bits.ok) {
        return bits;
      }
      const parsed = canonicalInt(bits.value);
      if (parsed === null || parsed < 0n || parsed >= 1n << 64n) {
        return refuseDecoding(`invalid double bits ${bits.value}`);
      }
      const kept = keptDouble(parsed);
      return kept === null
        ? refuseDecoding(`${valueOutsideDomain}: the number with the bits ${bits.value} cannot be represented; sending it again fails again`)
        : accept<Value>({ tag: ValueTag.Double, bits: kept });
    },
  ],
  [
    "date",
    (json) => {
      const epochMs = string.decode(objValD(json, "epochMs"));
      if (!epochMs.ok) {
        return epochMs;
      }
      const parsed = canonicalInt(epochMs.value);
      if (parsed === null || parsed < -(1n << 63n) || parsed >= 1n << 63n) {
        return refuseDecoding(`invalid date ${epochMs.value}`);
      }
      return accept<Value>({ tag: ValueTag.Date, epochMs: parsed });
    },
  ],
  ["string", (json) => mapDecoded(string.decode(objValD(json, "value")), (value) => ({ tag: ValueTag.String, value }))],
  [
    "stringList",
    (json) => mapDecoded(list(string).decode(objValD(json, "value")), (items) => ({ tag: ValueTag.StringList, items })),
  ],
  [
    "list",
    (json) => mapDecoded(list(valueCodec).decode(objValD(json, "value")), (items) => ({ tag: ValueTag.List, items })),
  ],
  ["map", (json) => mapDecoded(entriesFromJson(objValD(json, "value")), (entries) => ({ tag: ValueTag.Map, entries }))],
  [
    "opaque",
    (json) => {
      const type = opaqueTypeOf(json);
      if (!type.ok) return type;
      const digest = string.decode(objValD(json, "digest"));
      if (!digest.ok) return digest;
      return mapDecoded(nat.decode(objValD(json, "size")), (size): Value =>
        ({ tag: ValueTag.Opaque, value: { type: type.value, digest: digest.value, size } }));
    },
  ],
]);

function valueToJson(value: Value): JsonValue {
  switch (value.tag) {
    case ValueTag.Null:
      return { kind: "null", ...nullTypeMembers(valueNullType(value)) };
    case ValueTag.Bool:
      return { kind: "boolean", value: value.value };
    case ValueTag.Int: {
      const carrier = intClassWireName(carrierOf(value));
      return carrier === null ? { kind: "integer", value: value.value } : { carrier, kind: "integer", value: value.value };
    }
    case ValueTag.Decimal:
      return { kind: "decimal", coefficient: value.coefficient.toString(), scale: value.scale };
    case ValueTag.Double:
      return { kind: "double", bits: value.bits.toString() };
    case ValueTag.Date:
      return { kind: "date", epochMs: value.epochMs.toString() };
    case ValueTag.String:
      return { kind: "string", value: value.value };
    case ValueTag.StringList:
      return { kind: "stringList", value: [...value.items] };
    case ValueTag.List:
      return { kind: "list", value: value.items.map(valueToJson) };
    case ValueTag.Map:
      return { kind: "map", value: value.entries.map(entryToJson) };
    case ValueTag.Opaque:
      return { kind: "opaque", type: value.value.type, digest: value.value.digest, size: value.value.size };
  }
  return assertNever(value);
}

export const valueCodec: Codec<Value> = {
  decode: (json) => {
    const kind = string.decode(objValD(json, "kind"));
    if (!kind.ok) {
      return kind;
    }
    const decoder = valueKinds.get(kind.value);
    return decoder === undefined ? refuseDecoding(`unknown value kind ${kind.value}`) : decoder(json);
  },
  encode: valueToJson,
  shape: leaf({ kind: "null" }),
};


/** A nullary enum whose members are their own wire names. */
export function members<E extends string>(name: string, values: Readonly<Record<string, E>>): Codec<E> {
  return nullary<E>(name, Object.fromEntries(Object.values(values).map((value) => [value, value])) as Record<E, E>);
}
