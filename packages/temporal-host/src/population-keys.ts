/**
 * A population's key shards, pure ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)):
 * the kernel's compact registry (`Kernel.Population.CompactRegistry`) kept apart by process key and Message start name,
 * so the ingress holds nothing that grows with a key's length or the number of distinct keys. Each key shard holds the
 * key records and name records whose hash spreads to it (`keyShardOf`). A deployment reads the records its
 * registration needs (`registryAskNext`), registers over the part of the compact registry they make, which
 * `Kernel.Laws.Population.Deploy.registerSummary_agrees` proves answers as the whole registry does, and writes back the
 * records that changed (`registryWrites`). A shard's room is physical, refused with its own code.
 */
import { canonicalJson } from "./canonical-json.js";
import { canonicalBytes } from "./capacity.js";
import type { KeyRecord } from "./port.js";

export type { KeyRecord } from "./port.js";

/** Host restrictions of the key shards, each refused with a stable code, never a meaning of the construct. */
export const keyShardCapacity = {
  shards: 16,
  /**
   * The bytes one shard's key and name records may take. Within one Query answer (`chainCapacity.queryBytes`), so any
   * read of a shard answers whole; about 500 records of 255-character keys (CIB's `KEY_` column width), where 4,096
   * distinct keys spread about 256 to a shard.
   */
  bytes: 163_840,
} as const;

/** A deployment whose key or name records its key shard has no room for. */
export const registryKeysFullCode = "host.population.registryKeysFull";

/**
 * The keys whose current deployment subscribes a Message start name, in the order they began to. A shard keeps a name
 * record that lists no key, so a late repeat of an older write cannot list a key again (`keyShardWrite`).
 */
export interface NameRecord {
  readonly name: string;
  readonly keys: readonly string[];
}

/** Key and name records: what a shard holds, what a read found or what a registration writes. */
export interface RegistryRecords {
  readonly keys: readonly KeyRecord[];
  readonly names: readonly NameRecord[];
}

/** The process keys and Message start names asked of the key shards. */
export interface RegistryAsk {
  readonly keys: readonly string[];
  readonly names: readonly string[];
}

/** The records one deployment rewrites, stamped with its deploy ordinal. */
export interface KeyWrites {
  readonly ordinal: number;
  readonly records: RegistryRecords;
}

/** A record as its shard holds it: with the ordinal of the deployment that wrote it last. */
export type Stamped<T> = T & { readonly ordinal: number };

/**
 * `bytes` is what the records add to the shard's argument, kept as records change so none is measured twice. Each
 * record carries the ordinal that wrote it: deployments are serialized and each writes after the one before it, so
 * only a late repeat of an Activity brings an older ordinal, and the shard ignores it.
 */
export interface KeyShardState {
  readonly keys: readonly Stamped<KeyRecord>[];
  readonly names: readonly Stamped<NameRecord>[];
  readonly bytes: number;
}

export const emptyKeyShard: KeyShardState = { keys: [], names: [], bytes: 0 };
export const noRecords: RegistryRecords = { keys: [], names: [] };

/** A held record as a read answers it, without its stamp. */
function unstamped<T extends KeyRecord | NameRecord>({ ordinal: _ordinal, ...record }: Stamped<T>): T {
  return record as unknown as T;
}

/** The records the shard holds of `ask`, in the order asked. */
export function keyShardRead(state: KeyShardState, ask: RegistryAsk): RegistryRecords {
  return {
    keys: ask.keys.flatMap((key) => state.keys.filter((record) => record.key === key).map(unstamped<KeyRecord>)),
    names: ask.names.flatMap((name) => state.names.filter((record) => record.name === name).map(unstamped<NameRecord>)),
  };
}

/** The records a shard holds, without their stamps. */
export function keyShardRecords(state: KeyShardState): RegistryRecords {
  return { keys: state.keys.map(unstamped<KeyRecord>), names: state.names.map(unstamped<NameRecord>) };
}

/** What one record adds to its list: its bytes and a separating comma. */
const recordBytes = (record: Stamped<KeyRecord | NameRecord>): number => canonicalBytes(record) + 1;

/**
 * `list` with `records`, stamped `ordinal`, in place of the records of their identity it holds at an ordinal no later,
 * and the bytes that changes `recordBytes` by: a record held at a later ordinal stays.
 */
function replaced<T extends KeyRecord | NameRecord>(list: readonly Stamped<T>[], records: readonly T[], ordinal: number,
  id: (record: T) => string): readonly [readonly Stamped<T>[], number] {
  const held = new Map(list.map((record) => [id(record), record] as const));
  const taken = records.filter((record) => (held.get(id(record))?.ordinal ?? 0) <= ordinal);
  const written = new Set(taken.map(id));
  const added = taken.map((record): Stamped<T> => ({ ...record, ordinal }));
  const sum = (some: readonly Stamped<T>[]) => some.reduce((total, record) => total + recordBytes(record), 0);
  return [[...list.filter((record) => !written.has(id(record))), ...added], sum(added) - sum(list.filter((record) => written.has(id(record))))];
}

/**
 * `state` with the records of `writes` in place of those of their identity, unless the shard holds one at a later
 * ordinal: a late repeat of an older deployment's write changes nothing, and so does the same write again.
 */
export function keyShardWrite(state: KeyShardState, writes: KeyWrites): KeyShardState {
  const [keys, keyBytes] = replaced(state.keys, writes.records.keys, writes.ordinal, (record) => record.key);
  const [names, nameBytes] = replaced(state.names, writes.records.names, writes.ordinal, (record) => record.name);
  return { keys, names, bytes: state.bytes + keyBytes + nameBytes };
}

/**
 * The refusal `writes` would meet in the shard, `null` when it has room. The ingress asks before its deployment takes an
 * ordinal; deployments are serialized and only they write records, so the room it found is still there when it writes.
 */
export function keyShardRoom(state: KeyShardState, writes: KeyWrites): string | null {
  return keyShardWrite(state, writes).bytes > keyShardCapacity.bytes ? registryKeysFullCode : null;
}

/** `read` with the records `more` found that it does not hold yet. */
export function withRecords(read: RegistryRecords, more: RegistryRecords): RegistryRecords {
  return {
    keys: [...read.keys, ...more.keys.filter((record) => !read.keys.some((held) => held.key === record.key))],
    names: [...read.names, ...more.names.filter((record) => !read.names.some((held) => held.name === record.name))],
  };
}

/**
 * What a registration reading `wanted` must still ask, given what `asked` asked and `read` found: the records of
 * `wanted`; of every key a record of `wanted.names` lists, whose current entry the kernel's Message start name check
 * reads (`CompactRegistry.project`); and of the names the current entries of `wanted.keys` subscribe, which the
 * registration may rewrite (`registryWrites`). Empty once nothing is left; each step asks only what none before it asked,
 * and the second asks only what the first found, so a registration reads at most twice.
 */
export function registryAskNext(asked: RegistryAsk, read: RegistryRecords, wanted: RegistryAsk): RegistryAsk {
  const listed = read.names.filter((record) => wanted.names.includes(record.name)).flatMap((record) => record.keys);
  const subscribed = read.keys.filter((record) => wanted.keys.includes(record.key))
    .flatMap((record) => record.current?.messageStartNames ?? []);
  const unasked = (ids: readonly string[], already: readonly string[]) => [...new Set(ids)].filter((id) => !already.includes(id));
  return { keys: unasked([...wanted.keys, ...listed], asked.keys), names: unasked([...wanted.names, ...subscribed], asked.names) };
}

/**
 * The reads of a registration reading `wanted`: it yields each round's ask (`registryAskNext`), takes the records found,
 * and returns every record read once nothing is left to ask.
 */
export function* registrationReads(wanted: RegistryAsk): Generator<RegistryAsk, RegistryRecords, RegistryRecords> {
  let asked: RegistryAsk = { keys: [], names: [] };
  let read = noRecords;
  for (let next = registryAskNext(asked, read, wanted); next.keys.length + next.names.length > 0; next = registryAskNext(asked, read, wanted)) {
    read = withRecords(read, yield next);
    asked = { keys: [...asked.keys, ...next.keys], names: [...asked.names, ...next.names] };
  }
  return read;
}

/**
 * The records registering a deployment of root `key` rewrites: each of `after`, the key records of the registry part
 * once it is registered, that differs from the one `read` found, and each name record whose keys change as `key`'s
 * current entry leaves the names it subscribed and joins the ones it subscribes now.
 */
export function registryWrites(read: RegistryRecords, after: readonly KeyRecord[], key: string): RegistryRecords {
  const before = (id: string): KeyRecord | null => read.keys.find((record) => record.key === id) ?? null;
  const keys = after.filter((record) => canonicalJson(before(record.key)) !== canonicalJson(record));
  const left = before(key)?.current?.messageStartNames ?? [];
  const joined = after.find((record) => record.key === key)?.current?.messageStartNames ?? [];
  const names = [...new Set([...left, ...joined])].flatMap((name): NameRecord[] => {
    const held = read.names.find((record) => record.name === name)?.keys ?? [];
    const next = [...held.filter((listed) => listed !== key), ...(joined.includes(name) ? [key] : [])];
    return canonicalJson(next) === canonicalJson(held) ? [] : [{ name, keys: next }];
  });
  return { keys, names };
}

/** Which key shard a record of a process key or a Message start name lives in (`keyShardOf`). */
export type RecordSpread = (kind: "key" | "name", id: string) => number;

/**
 * The key shard the record of a process key or a Message start name lives in: a 32-bit FNV-1a hash of its kind and
 * identifier, finished by MurmurHash3's mixer so the low bits spread too. Workflow code spreads records itself, and the
 * Workflow sandbox has no `node:crypto`; a skewed spread only fills a shard sooner, which refuses with its own code.
 */
export function keyShardOf(kind: "key" | "name", id: string, shards: number = keyShardCapacity.shards): number {
  const text = canonicalJson([kind, id]);
  let hash = 0x811c9dc5;
  for (let index = 0; index < text.length; index += 1) hash = Math.imul(hash ^ text.charCodeAt(index), 0x01000193) >>> 0;
  hash = Math.imul(hash ^ (hash >>> 16), 0x85ebca6b) >>> 0;
  hash = Math.imul(hash ^ (hash >>> 13), 0xc2b2ae35) >>> 0;
  return ((hash ^ (hash >>> 16)) >>> 0) % shards;
}

/** `keys` and `names` by the key shard `spread` puts each in, in shard order. */
function byShard<K, N>(keys: readonly K[], names: readonly N[], keyOf: (key: K) => string, nameOf: (name: N) => string,
  spread: RecordSpread): readonly (readonly [number, { readonly keys: readonly K[]; readonly names: readonly N[] }])[] {
  const shards = new Map<number, { keys: K[]; names: N[] }>();
  const at = (shard: number) => {
    const held = shards.get(shard) ?? { keys: [], names: [] };
    shards.set(shard, held);
    return held;
  };
  for (const key of keys) at(spread("key", keyOf(key))).keys.push(key);
  for (const name of names) at(spread("name", nameOf(name))).names.push(name);
  return [...shards].sort(([left], [right]) => left - right);
}

/** `writes` by the key shard each record lives in. */
export function writesByShard(writes: KeyWrites, spread: RecordSpread): readonly (readonly [number, KeyWrites])[] {
  return byShard(writes.records.keys, writes.records.names, (record) => record.key, (record) => record.name, spread)
    .map(([shard, records]) => [shard, { ordinal: writes.ordinal, records }] as const);
}

/** `ask` by the key shard each identifier's record lives in. */
export function askByShard(ask: RegistryAsk, spread: RecordSpread): readonly (readonly [number, RegistryAsk])[] {
  return byShard(ask.keys, ask.names, (key) => key, (name) => name, spread);
}
