/**
 * Which of a population's registry and key shards are open, and what it is to lose one
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)).
 *
 * A shard's Workflow begins closed: it takes no write and answers no read. The ingress alone starts one, and opens it in a
 * step of its own by the ID of the Workflow's first Run, which it learned from starting it; then it sets the shard's bit,
 * and only then does anybody write there. So a shard without its bit holds nothing and nobody asks it, and one with its bit
 * that is missing, ended or closed is lost: the ingress never begins it anew, which would take what it held for never
 * written, but stands until it is back. Whoever else is to write to a shard asks the ingress for an open one.
 */
import { keyShardCapacity } from "./population-keys.js";
import { registryCapacity } from "./population-registry.js";

export interface ShardName {
  readonly kind: "registry" | "keys";
  readonly shard: number;
}

/**
 * A bit for each shard, six to a character, as the ingress carries them. Their length is fixed, so a shard opens whatever
 * room the ingress has.
 */
export type OpenShards = Readonly<Record<ShardName["kind"], string>>;

/** The answer for a shard that is lost, in place of what was asked of it. */
export interface LostShard {
  readonly lostShard: ShardName;
}
export type AtShard<T> = T | LostShard;

/** The code with which the ingress stands while a shard is lost. */
export const shardLostCode = "host.population.shardLost";

const digits = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
const bitsEach = 6;
const none = (shards: number): string => digits[0]!.repeat(Math.ceil(shards / bitsEach));

export const noShards: OpenShards = { registry: none(registryCapacity.shards), keys: none(keyShardCapacity.shards) };

/** What the registry shards' bits add to the request of a read that is handed them. */
export const openShardsBytes = `,"openShards":"${noShards.registry}"`.length;

const valueAt = (bits: string, shard: number): number => {
  const value = digits.indexOf(bits.charAt(Math.floor(shard / bitsEach)) || "none");
  if (value < 0) throw new TypeError(`no bit tells whether shard ${String(shard)} is open`);
  return value;
};

/** Whether `shard`'s bit is set in `bits`, those of one kind. */
export const isOpen = (bits: string, shard: number): boolean => (valueAt(bits, shard) >> shard % bitsEach & 1) === 1;

export function withOpen(open: OpenShards, { kind, shard }: ShardName): OpenShards {
  const [bits, at] = [open[kind], Math.floor(shard / bitsEach)];
  return { ...open, [kind]: bits.slice(0, at) + digits[valueAt(bits, shard) | 1 << shard % bitsEach]! + bits.slice(at + 1) };
}

/** How many registry shards have no bit. */
export const closedRegistryShards = ({ registry }: OpenShards): number =>
  Array.from({ length: registryCapacity.shards }, (_, shard) => isOpen(registry, shard)).filter((open) => !open).length;

export const isLost = (answer: unknown): answer is LostShard => typeof answer === "object" && answer !== null && "lostShard" in answer;
