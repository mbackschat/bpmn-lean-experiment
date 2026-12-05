/**
 * The commit's touched-entry lookups, transcribed from `Kernel/State/Touched.lean`: the entries a commit may move, read
 * from the smaller of a map and the keys the closure touched, and a map with those entries replaced. Part of the State
 * layer below `state/rename.ts`, which applies them to every family it renames.
 */
import { type OrderedMap, orderedEntries, orderedErase, orderedGet, orderedInsert, orderedSize } from "../state.js";

/** Lean's `foundEntries`: the entries of `map` under the keys `touched`, each looked up once, in the order of `touched`. */
export function foundEntries<K, V>(touched: readonly K[], map: OrderedMap<K, V>, cmp: (left: K, right: K) => number): (readonly [K, V])[] {
  return touched.flatMap((key) => {
    const value = orderedGet(map, key, cmp);
    return value === undefined ? [] : [[key, value] as const];
  });
}

/**
 * Lean's `touchedFound`: the entries of `map` the commit may move, from the smaller source: when `map` holds at most
 * `bound` entries, its entries whose key `moves`, else the keys `touched()` names (`bound` of them), each looked up,
 * built only then.
 */
export function touchedFound<K, V>(
  moves: (key: K) => boolean, bound: number, touched: () => readonly K[], map: OrderedMap<K, V>, cmp: (left: K, right: K) => number,
): (readonly [K, V])[] {
  return orderedSize(map) <= bound ? orderedEntries(map).filter(([key]) => moves(key)) : foundEntries(touched(), map, cmp);
}

/** Lean's `moveFound`: `map` with its entries `found` replaced by `moved`: their keys erased, then each moved entry inserted. */
export function moveFound<K, V>(
  found: readonly (readonly [K, V])[], moved: readonly (readonly [K, V])[], map: OrderedMap<K, V>, cmp: (left: K, right: K) => number,
): OrderedMap<K, V> {
  const erased = found.reduce((kept, [key]) => orderedErase(kept, key, cmp), map);
  return moved.reduce((into, [key, value]) => orderedInsert(into, key, value, cmp), erased);
}
