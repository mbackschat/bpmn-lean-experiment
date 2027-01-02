/**
 * A population's key shards, pure ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)):
 * the kernel's compact registry (`Kernel.Population.CompactRegistry`) kept apart by process key and Message start name,
 * so the ingress holds nothing that grows with a key's length or the number of distinct keys. Each key shard holds the
 * key records and name records whose hash spreads to it (`keyShardOf`). A deployment reads the records its
 * registration needs (`registryAskNext`), registers over the part of the compact registry they make, which
 * `Kernel.Laws.Population.Deploy.registerSummary_agrees` proves answers as the whole registry does, and writes back the
 * records that changed (`registryWrites`). A deployment request's record, the answer a repeated request gets again, lives
 * here too, so one arithmetic sizes every record deployments leave. A shard's room is physical, refused with its own code.
 */
import { canonicalJson } from "./canonical-json.js";
import { canonicalBytes } from "./capacity.js";
import type { DeploymentAnswer } from "./population-registration.js";
import type { KeyRecord } from "./port.js";
import { shardOf } from "./shard-spread.js";

export type { KeyRecord } from "./port.js";

/** Host restrictions of the key shards, each refused with a stable code, never a meaning of the construct. */
export const keyShardCapacity = {
  /**
   * A deployment at every bound of `populationCapacity` leaves 12,771 bytes of records, so 4,096 leave 52,309,128
   * (measured 2026-12-09): 51,083 to a shard on average, under a third of its room. The spread is statistical: the
   * request records, about 4.6 KB each, dominate a shard's variance, about 10 KB, so a shard's room lies about 11
   * standard deviations above its mean; names 64 keys share make fewer, larger records, 98,817 bytes in the fullest
   * shard of that witness. 512 shards left a mean at 62% of the room and about 4 standard deviations of headroom.
   */
  shards: 1_024,
  /**
   * The bytes one shard's records may take. Within one Query answer (`chainCapacity.queryBytes`), so any read of a shard
   * answers whole.
   */
  bytes: 163_840,
} as const;

/** A deployment whose records its key shard has no room for. */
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

/** The answer a deployment request received, kept so a repeated request answers alike (population contract §2.3). */
export interface DeploymentRequestRecord {
  readonly deploymentRequestId: string;
  readonly digest: string;
  readonly answer: DeploymentAnswer;
}

/** The process keys and Message start names asked of the key shards. */
export interface RegistryAsk {
  readonly keys: readonly string[];
  readonly names: readonly string[];
}

/**
 * The records one deployment request leaves, stamped with its deploy ordinal: the key and name records it rewrites and
 * the record of its request, which is written once and never replaced, as a request answers once.
 */
export interface KeyWrites {
  readonly ordinal: number;
  readonly records: RegistryRecords;
  readonly requests: readonly DeploymentRequestRecord[];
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
  readonly requests: readonly DeploymentRequestRecord[];
  readonly bytes: number;
}

export const emptyKeyShard: KeyShardState = { keys: [], names: [], requests: [], bytes: 0 };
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

/** The newest registered version of a process key: its number and the deployment that gave it, the last one containing the key. */
export type NewestVersion = readonly [key: string, version: number, deploymentId: number];

/**
 * The newest version of each of `keys` the shard holds a record of. Each deployment containing a key counts it and so writes its
 * record, and no other one does (`registryWrites`), so the record's count is that version and its stamp that deployment.
 */
export function keyShardNewest(state: KeyShardState, keys: readonly string[]): readonly NewestVersion[] {
  return keys.flatMap((key) => state.keys.filter((record) => record.key === key).map(({ count, ordinal }): NewestVersion => [key, count, ordinal]));
}

/** The records a shard holds, without their stamps. */
export function keyShardRecords(state: KeyShardState): RegistryRecords {
  return { keys: state.keys.map(unstamped<KeyRecord>), names: state.names.map(unstamped<NameRecord>) };
}

/** The record of request `deploymentRequestId` the shard holds, `null` for none. */
export function keyShardRequest(state: KeyShardState, deploymentRequestId: string): DeploymentRequestRecord | null {
  return state.requests.find((record) => record.deploymentRequestId === deploymentRequestId) ?? null;
}

/** What one record adds to its list: its bytes and a separating comma. */
const recordBytes = (record: Stamped<KeyRecord | NameRecord> | DeploymentRequestRecord): number => canonicalBytes(record) + 1;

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
 * ordinal: a late repeat of an older deployment's write changes nothing, and so does the same write again. A write that
 * would pass the shard's room leaves `state` as it was and answers `registryKeysFullCode`, whoever sends it, so no
 * caller's ordering takes a shard past the Query row its reads answer within.
 */
export function keyShardWrite(state: KeyShardState, writes: KeyWrites): readonly [KeyShardState, string | null] {
  const [keys, keyBytes] = replaced(state.keys, writes.records.keys, writes.ordinal, (record) => record.key);
  const [names, nameBytes] = replaced(state.names, writes.records.names, writes.ordinal, (record) => record.name);
  const added = writes.requests.filter((record) => keyShardRequest(state, record.deploymentRequestId) === null);
  const requestBytes = added.reduce((total, record) => total + recordBytes(record), 0);
  const bytes = state.bytes + keyBytes + nameBytes + requestBytes;
  return bytes > keyShardCapacity.bytes ? [state, registryKeysFullCode]
    : [{ keys, names, requests: [...state.requests, ...added], bytes }, null];
}

/**
 * The refusal `writes` would meet in the shard, `null` when it has room. The ingress asks before its deployment takes an
 * ordinal, for the writes it applies whatever its own room (`deploymentWrites`); deployments are serialized and only they
 * write records, so the room it found is still there when it writes.
 */
export function keyShardRoom(state: KeyShardState, writes: KeyWrites): string | null {
  return keyShardWrite(state, writes)[1];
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

/** What a key shard record is of: a process key, a Message start name or a deployment request. */
export type RecordKind = "key" | "name" | "request";

/** Which key shard a record lives in (`keyShardOf`). */
export type RecordSpread = (kind: RecordKind, id: string) => number;

/** The key shard a record lives in, by its kind and identifier. */
export function keyShardOf(kind: RecordKind, id: string, shards: number = keyShardCapacity.shards): number {
  return shardOf(canonicalJson([kind, id]), shards);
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

/** `writes` by the key shard each record lives in, in shard order. */
export function writesByShard(writes: KeyWrites, spread: RecordSpread): readonly (readonly [number, KeyWrites])[] {
  const shards = new Map(byShard(writes.records.keys, writes.records.names, (record) => record.key, (record) => record.name, spread)
    .map(([shard, records]): [number, KeyWrites] => [shard, { ordinal: writes.ordinal, records, requests: [] }]));
  for (const record of writes.requests) {
    const shard = spread("request", record.deploymentRequestId);
    const held = shards.get(shard) ?? { ordinal: writes.ordinal, records: noRecords, requests: [] };
    shards.set(shard, { ...held, requests: [...held.requests, record] });
  }
  return [...shards].sort(([left], [right]) => left - right);
}

/** `ask` by the key shard each identifier's record lives in. */
export function askByShard(ask: RegistryAsk, spread: RecordSpread): readonly (readonly [number, RegistryAsk])[] {
  return byShard(ask.keys, ask.names, (key) => key, (name) => name, spread);
}
