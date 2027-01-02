/** How a population's records spread over its shards ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)). */

/**
 * The shard of `shards` that `text` spreads to: a 32-bit FNV-1a hash, finished by MurmurHash3's mixer so the low bits
 * spread too. Workflow code spreads records itself, and the Workflow sandbox has no `node:crypto`; a skewed spread only
 * fills a shard sooner, which refuses with its own code.
 */
export function shardOf(text: string, shards: number): number {
  let hash = 0x811c9dc5;
  for (let index = 0; index < text.length; index += 1) hash = Math.imul(hash ^ text.charCodeAt(index), 0x01000193) >>> 0;
  hash = Math.imul(hash ^ (hash >>> 16), 0x85ebca6b) >>> 0;
  hash = Math.imul(hash ^ (hash >>> 13), 0xc2b2ae35) >>> 0;
  return ((hash ^ (hash >>> 16)) >>> 0) % shards;
}
