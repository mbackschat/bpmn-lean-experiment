/**
 * Kernel maps, transcribed from `Kernel/State/Map.lean`: Lean's `TreeMap`, an ordered map, one entry per key. Part of
 * `state.ts`, which re-exports it.
 */

/**
 * Lean's `TreeMap`, a persistent balanced (AVL) tree, so that a micro-step's write costs O(log S) (DC21): a closure
 * inserts one transition and one run-log entry per micro-step, and a sorted array copied itself on every insert, which
 * made a 50,000-entry map take 6.3 s (spike T60, 2026-11-18). Every keyed family of the state is one; the state codec
 * writes each as its list view in key order and rebuilds it with `orderedOfSortedChecked`. A reader that takes order
 * from a unit-keyed map (`orderedEntries`, `orderedValues`, `orderedSelect`, `orderedFind`) is a named reader of the
 * guard that no body reads its iteration order (KD7).
 */
export type OrderedMap<K, V> = OrderedNode<K, V> | null;
type OrderedNode<K, V> = Readonly<{ key: K; value: V; left: OrderedMap<K, V>; right: OrderedMap<K, V>; height: number; size: number }>;

const heightOf = <K, V>(map: OrderedMap<K, V>): number => map?.height ?? 0;

/** Lean's `TreeMap.size`. */
export const orderedSize = <K, V>(map: OrderedMap<K, V>): number => map?.size ?? 0;

function orderedNode<K, V>(key: K, value: V, left: OrderedMap<K, V>, right: OrderedMap<K, V>): OrderedNode<K, V> {
  return { key, value, left, right, height: Math.max(heightOf(left), heightOf(right)) + 1, size: orderedSize(left) + orderedSize(right) + 1 };
}

/**
 * `orderedNode`, rotated back into balance after one insert or erase below it. The children's heights are read once: a
 * closure inserts into several maps at every micro-step, and this runs at every level of every insert.
 */
function balanced<K, V>(key: K, value: V, left: OrderedMap<K, V>, right: OrderedMap<K, V>): OrderedNode<K, V> {
  const leftHeight = heightOf(left);
  const rightHeight = heightOf(right);
  if (leftHeight > rightHeight + 1 && left !== null) {
    const inner = heightOf(left.right) > heightOf(left.left) && left.right !== null
      ? orderedNode(left.right.key, left.right.value, orderedNode(left.key, left.value, left.left, left.right.left), left.right.right) : left;
    return orderedNode(inner.key, inner.value, inner.left, orderedNode(key, value, inner.right, right));
  }
  if (rightHeight > leftHeight + 1 && right !== null) {
    const inner = heightOf(right.left) > heightOf(right.right) && right.left !== null
      ? orderedNode(right.left.key, right.left.value, right.left.left, orderedNode(right.key, right.value, right.left.right, right.right)) : right;
    return orderedNode(inner.key, inner.value, orderedNode(key, value, left, inner.left), inner.right);
  }
  return {
    key, value, left, right, height: Math.max(leftHeight, rightHeight) + 1, size: orderedSize(left) + orderedSize(right) + 1,
  };
}

/** Lean's `TreeMap.insert`: `map` with `value` under `key`, replacing the value there. */
export function orderedInsert<K, V>(map: OrderedMap<K, V>, key: K, value: V, cmp: (left: K, right: K) => number): OrderedNode<K, V> {
  if (map === null) return orderedNode(key, value, null, null);
  const order = cmp(key, map.key);
  if (order === 0) return orderedNode(key, value, map.left, map.right);
  return order < 0
    ? balanced(map.key, map.value, orderedInsert(map.left, key, value, cmp), map.right)
    : balanced(map.key, map.value, map.left, orderedInsert(map.right, key, value, cmp));
}

/**
 * `orderedInsert` and the value it replaced under `key`, `undefined` when there was none, in one descent: the busy index's
 * writers unmark what an insert replaces (`queueBatch`), which a separate `orderedGet` would search for again.
 */
export function orderedPut<K, V>(map: OrderedMap<K, V>, key: K, value: V, cmp: (left: K, right: K) => number): readonly [OrderedNode<K, V>, V | undefined] {
  if (map === null) return [orderedNode(key, value, null, null), undefined];
  const order = cmp(key, map.key);
  if (order === 0) return [orderedNode(key, value, map.left, map.right), map.value];
  const [below, replaced] = orderedPut(order < 0 ? map.left : map.right, key, value, cmp);
  return [order < 0 ? balanced(map.key, map.value, below, map.right) : balanced(map.key, map.value, map.left, below), replaced];
}

/** Lean's `TreeMap.get?`: the value under `key`, `undefined` when there is none. */
export function orderedGet<K, V>(map: OrderedMap<K, V>, key: K, cmp: (left: K, right: K) => number): V | undefined {
  for (let at = map; at !== null;) {
    const order = cmp(key, at.key);
    if (order === 0) return at.value;
    at = order < 0 ? at.left : at.right;
  }
  return undefined;
}

/** Lean's `TreeMap.contains`. */
export function orderedHas<K, V>(map: OrderedMap<K, V>, key: K, cmp: (left: K, right: K) => number): boolean {
  for (let at = map; at !== null;) {
    const order = cmp(key, at.key);
    if (order === 0) return true;
    at = order < 0 ? at.left : at.right;
  }
  return false;
}

/** The least entry of a nonempty map, and the map without it. */
function withoutLeast<K, V>(map: OrderedNode<K, V>): readonly [OrderedNode<K, V>, OrderedMap<K, V>] {
  if (map.left === null) return [map, map.right];
  const [least, rest] = withoutLeast(map.left);
  return [least, balanced(map.key, map.value, rest, map.right)];
}

/** Lean's `TreeMap.erase`: `map` without `key`. */
export function orderedErase<K, V>(map: OrderedMap<K, V>, key: K, cmp: (left: K, right: K) => number): OrderedMap<K, V> {
  if (map === null) return null;
  const order = cmp(key, map.key);
  if (order < 0) return balanced(map.key, map.value, orderedErase(map.left, key, cmp), map.right);
  if (order > 0) return balanced(map.key, map.value, map.left, orderedErase(map.right, key, cmp));
  if (map.right === null) return map.left;
  const [least, rest] = withoutLeast(map.right);
  return balanced(least.key, least.value, map.left, rest);
}

/** `orderedErase` and the value it removed, `undefined` when there was none, in one descent (`takeToken`). */
export function orderedTake<K, V>(map: OrderedMap<K, V>, key: K, cmp: (left: K, right: K) => number): readonly [OrderedMap<K, V>, V | undefined] {
  if (map === null) return [null, undefined];
  const order = cmp(key, map.key);
  if (order !== 0) {
    const [below, taken] = orderedTake(order < 0 ? map.left : map.right, key, cmp);
    return [order < 0 ? balanced(map.key, map.value, below, map.right) : balanced(map.key, map.value, map.left, below), taken];
  }
  if (map.right === null) return [map.left, map.value];
  const [least, rest] = withoutLeast(map.right);
  return [balanced(least.key, least.value, map.left, rest), map.value];
}

/** Lean's `TreeMap.minKey?`: the least key, `undefined` for an empty map. */
export function orderedMinKey<K, V>(map: OrderedMap<K, V>): K | undefined {
  let at = map;
  while (at !== null && at.left !== null) at = at.left;
  return at?.key;
}

/** Lean's `TreeMap.maxKey?`: the greatest key, `undefined` for an empty map. */
export function orderedMaxKey<K, V>(map: OrderedMap<K, V>): K | undefined {
  let at = map;
  while (at !== null && at.right !== null) at = at.right;
  return at?.key;
}

/** Lean's `TreeMap.getKeyGT?`: the least key above `key`, `undefined` when there is none. */
export function orderedKeyAbove<K, V>(map: OrderedMap<K, V>, key: K, cmp: (left: K, right: K) => number): K | undefined {
  let best: K | undefined;
  for (let at = map; at !== null;) {
    if (cmp(key, at.key) < 0) {
      best = at.key;
      at = at.left;
    } else at = at.right;
  }
  return best;
}

/** Lean's `TreeMap.getKeyLT?`: the greatest key below `key`, `undefined` when there is none. */
export function orderedKeyBelow<K, V>(map: OrderedMap<K, V>, key: K, cmp: (left: K, right: K) => number): K | undefined {
  let best: K | undefined;
  for (let at = map; at !== null;) {
    if (cmp(key, at.key) > 0) {
      best = at.key;
      at = at.right;
    } else at = at.left;
  }
  return best;
}

/** Lean's `TreeMap.any`: whether some entry satisfies `test`, whatever the order. */
export function orderedAny<K, V>(map: OrderedMap<K, V>, test: (key: K, value: V) => boolean): boolean {
  return map !== null && (test(map.key, map.value) || orderedAny(map.left, test) || orderedAny(map.right, test));
}

/** Lean's `(TreeMap.filter test).size`: how many entries satisfy `test`, whatever the order. */
export function orderedCount<K, V>(map: OrderedMap<K, V>, test: (key: K, value: V) => boolean): number {
  return map === null ? 0 : (test(map.key, map.value) ? 1 : 0) + orderedCount(map.left, test) + orderedCount(map.right, test);
}

/** Lean's `TreeMap.toList`: the entries in key order. */
export function orderedEntries<K, V>(map: OrderedMap<K, V>): (readonly [K, V])[] {
  const entries: (readonly [K, V])[] = [];
  const visit = (at: OrderedMap<K, V>): void => {
    if (at === null) return;
    visit(at.left);
    entries.push([at.key, at.value]);
    visit(at.right);
  };
  visit(map);
  return entries;
}

/** Lean's `TreeMap.values`: the values in key order, the list view a keyed family's codec writes. */
export function orderedValues<K, V>(map: OrderedMap<K, V>): V[] {
  return orderedSelect(map, () => true);
}

/**
 * Lean's `(TreeMap.values).filter test`: the values that satisfy `test`, in key order, in one walk that copies no list
 * view first.
 */
export function orderedSelect<K, V>(map: OrderedMap<K, V>, test: (value: V, key: K) => boolean): V[] {
  const values: V[] = [];
  const visit = (at: OrderedMap<K, V>): void => {
    if (at === null) return;
    visit(at.left);
    if (test(at.value, at.key)) values.push(at.value);
    visit(at.right);
  };
  visit(map);
  return values;
}

/** Lean's `(TreeMap.values).find? test`: the first value in key order that satisfies `test`, `undefined` for none. */
export function orderedFind<K, V>(map: OrderedMap<K, V>, test: (value: V) => boolean): V | undefined {
  if (map === null) return undefined;
  const left = orderedFind(map.left, test);
  if (left !== undefined) return left;
  return test(map.value) ? map.value : orderedFind(map.right, test);
}

/** Lean's `TreeMap.insertIfNew`: `map` itself when it holds `key` already. */
export function orderedInsertIfNew<K, V>(map: OrderedMap<K, V>, key: K, value: V, cmp: (left: K, right: K) => number): OrderedMap<K, V> {
  return orderedHas(map, key, cmp) ? map : orderedInsert(map, key, value, cmp);
}

/**
 * Lean's `countMark`: `count` with one more mark on each of `keys`, repeats counted: a count map with no entry for a
 * count of zero (`State.busyCount`, `State.calledIn`, `Compensations.triggers`).
 */
export function countMark<K>(count: OrderedMap<K, number>, keys: readonly K[], cmp: (left: K, right: K) => number): OrderedMap<K, number> {
  return keys.reduce<OrderedMap<K, number>>((current, key) => orderedInsert(current, key, (orderedGet(current, key, cmp) ?? 0) + 1, cmp), count);
}

/** Lean's `countUnmark`: `count` with one mark fewer on each of `keys`, a count reaching zero erased. */
export function countUnmark<K>(count: OrderedMap<K, number>, keys: readonly K[], cmp: (left: K, right: K) => number): OrderedMap<K, number> {
  return keys.reduce<OrderedMap<K, number>>((current, key) => {
    const n = orderedGet(current, key, cmp) ?? 0;
    return n <= 1 ? orderedErase(current, key, cmp) : orderedInsert(current, key, n - 1, cmp);
  }, count);
}

/** Lean's `TreeMap.getD`: the value under `key`, `fallback` when there is none. */
export function orderedGetD<K, V>(map: OrderedMap<K, V>, key: K, cmp: (left: K, right: K) => number, fallback: V): V {
  const value = orderedGet(map, key, cmp);
  return value === undefined ? fallback : value;
}

/** Lean's `TreeMap.modify`: `map` with `change` applied to the value under `key`, unchanged when there is none. */
export function orderedModify<K, V>(map: OrderedMap<K, V>, key: K, cmp: (left: K, right: K) => number, change: (value: V) => V): OrderedMap<K, V> {
  if (map === null) return null;
  const order = cmp(key, map.key);
  if (order === 0) return orderedNode(map.key, change(map.value), map.left, map.right);
  const below = orderedModify(order < 0 ? map.left : map.right, key, cmp, change);
  if (below === (order < 0 ? map.left : map.right)) return map;
  return order < 0 ? orderedNode(map.key, map.value, below, map.right) : orderedNode(map.key, map.value, map.left, below);
}

/** Lean's `TreeMap.map`: every value changed by `change` under its own key; the tree keeps its shape. */
export function orderedMapValues<K, V, W = V>(map: OrderedMap<K, V>, change: (value: V, key: K) => W): OrderedMap<K, W> {
  if (map === null) return null;
  return {
    key: map.key, value: change(map.value, map.key), left: orderedMapValues(map.left, change),
    right: orderedMapValues(map.right, change), height: map.height, size: map.size,
  };
}

/**
 * The map of `entries`, which are in strictly increasing key order (a list view this module wrote), as a perfectly
 * balanced tree in one linear pass: the decode of a list view, which compares nothing (`orderedOfSortedChecked`
 * checks the order first).
 */
export function orderedOfSorted<K, V>(entries: readonly (readonly [K, V])[]): OrderedMap<K, V> {
  const build = (from: number, to: number): OrderedMap<K, V> => {
    if (from >= to) return null;
    const middle = (from + to) >> 1;
    const [key, value] = entries[middle]!;
    return orderedNode(key, value, build(from, middle), build(middle + 1, to));
  };
  return build(0, entries.length);
}

/**
 * `orderedOfSorted` after checking that `entries` are strictly increasing under `cmp`, `undefined` when they are not (`null` is the empty map): a host
 * decodes a persisted list view, and an unsorted one would build a tree whose searches miss keys it holds.
 */
export function orderedOfSortedChecked<K, V>(entries: readonly (readonly [K, V])[], cmp: (left: K, right: K) => number): OrderedMap<K, V> | undefined {
  for (let index = 1; index < entries.length; index += 1) if (cmp(entries[index - 1]![0], entries[index]![0]) >= 0) return undefined;
  return orderedOfSorted(entries);
}

/** `left`, the entry `key`, `value` and `right` as one balanced tree, every key of `left` below `key` below every key of `right`. */
function orderedJoin<K, V>(left: OrderedMap<K, V>, key: K, value: V, right: OrderedMap<K, V>): OrderedNode<K, V> {
  const leftHeight = heightOf(left);
  const rightHeight = heightOf(right);
  if (leftHeight > rightHeight + 1 && left !== null) return balanced(left.key, left.value, left.left, orderedJoin(left.right, key, value, right));
  if (rightHeight > leftHeight + 1 && right !== null) return balanced(right.key, right.value, orderedJoin(left, key, value, right.left), right.right);
  return orderedNode(key, value, left, right);
}

/** The greatest entry of a nonempty map, and the map without it. */
function withoutGreatest<K, V>(map: OrderedNode<K, V>): readonly [OrderedNode<K, V>, OrderedMap<K, V>] {
  if (map.right === null) return [map, map.left];
  const [greatest, rest] = withoutGreatest(map.right);
  return [greatest, balanced(map.key, map.value, map.left, rest)];
}

/**
 * Lean's `TreeMap.filter`: the entries that satisfy `keep`. Every entry is tested, as Lean's filter tests it, but a
 * subtree that keeps all its entries is shared rather than copied, so a filter that drops k of S entries allocates
 * O(k · log S) nodes where a rebuild allocated S. No kernel writer filters (DC21 removes by key or key range); the
 * witness tests build the pre-DC21 filtering shapes with it.
 */
export function orderedFilter<K, V>(map: OrderedMap<K, V>, keep: (value: V, key: K) => boolean): OrderedMap<K, V> {
  if (map === null) return null;
  const left = orderedFilter(map.left, keep);
  const right = orderedFilter(map.right, keep);
  if (keep(map.value, map.key)) return left === map.left && right === map.right ? map : orderedJoin(left, map.key, map.value, right);
  if (left === null) return right;
  const [greatest, rest] = withoutGreatest(left);
  return orderedJoin(rest, greatest.key, greatest.value, right);
}
