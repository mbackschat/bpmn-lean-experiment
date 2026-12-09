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

/** The keys whose current deployment subscribes a Message start name, in the order they began to. */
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

/** `bytes` is what the records add to the shard's argument, kept as records change so none is measured twice. */
export interface KeyShardState extends RegistryRecords {
  readonly bytes: number;
}

export const emptyKeyShard: KeyShardState = { keys: [], names: [], bytes: 0 };
export const noRecords: RegistryRecords = { keys: [], names: [] };

/** The records the shard holds of `ask`, in the order asked. */
export function keyShardRead(state: RegistryRecords, ask: RegistryAsk): RegistryRecords {
  return {
    keys: ask.keys.flatMap((key) => state.keys.filter((record) => record.key === key)),
    names: ask.names.flatMap((name) => state.names.filter((record) => record.name === name)),
  };
}

/** What one record adds to its list: its bytes and a separating comma. */
const recordBytes = (record: KeyRecord | NameRecord): number => canonicalBytes(record) + 1;

/**
 * `list` with `records` in place of the records of their identity, a name record listing no key removed, and the bytes
 * that changes `recordBytes` by.
 */
function replaced<T extends KeyRecord | NameRecord>(list: readonly T[], records: readonly T[], id: (record: T) => string):
  readonly [readonly T[], number] {
  const written = new Set(records.map(id));
  const added = records.filter((record) => !("name" in record && record.keys.length === 0));
  const sum = (some: readonly T[]) => some.reduce((total, record) => total + recordBytes(record), 0);
  return [[...list.filter((record) => !written.has(id(record))), ...added], sum(added) - sum(list.filter((record) => written.has(id(record))))];
}

/**
 * `state` with `writes` in place of the records of their identity. Writing the same records again changes nothing, so
 * an Activity's retry is harmless. `bytes` bounds the two lists' bytes from above.
 */
export function keyShardWrite(state: KeyShardState, writes: RegistryRecords): KeyShardState {
  const [keys, keyBytes] = replaced(state.keys, writes.keys, (record) => record.key);
  const [names, nameBytes] = replaced(state.names, writes.names, (record) => record.name);
  return { keys, names, bytes: state.bytes + keyBytes + nameBytes };
}

/**
 * The refusal `writes` would meet in the shard, `null` when it has room. The ingress asks before its deployment takes an
 * ordinal; deployments are serialized and only they write records, so the room it found is still there when it writes.
 */
export function keyShardRoom(state: KeyShardState, writes: RegistryRecords): string | null {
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
 * so a registration reads at most three times.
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

/** `records` by the key shard each lives in. */
export function recordsByShard(records: RegistryRecords, spread: RecordSpread): readonly (readonly [number, RegistryRecords])[] {
  return byShard(records.keys, records.names, (record) => record.key, (record) => record.name, spread);
}

/** `ask` by the key shard each identifier's record lives in. */
export function askByShard(ask: RegistryAsk, spread: RecordSpread): readonly (readonly [number, RegistryAsk])[] {
  return byShard(ask.keys, ask.names, (key) => key, (name) => name, spread);
}
