/**
 * Removal by key range (DC21), transcribed from `Kernel/State/Range.lean`. A scope-led key family holds the keys inside a
 * scope occurrence as one interval of its key order (KD1), in either orientation of that order (`key-order.ts`): the
 * subtree's root opens the interval in one orientation and closes it in the other. `eraseRange` therefore never assumes
 * which end the anchor is: it walks away from the anchor in both directions, each step one successor or predecessor
 * lookup and one erase, and stops at the first key outside, so it costs O((removed + 1) · log size) whatever the
 * orientation. Part of the State layer.
 */
import { type OrderedMap, orderedErase, orderedKeyAbove, orderedKeyBelow, orderedSize } from "../state.js";

type Compare<K> = (left: K, right: K) => number;

/** Erase the keys above `anchor` while `inside` holds, the nearest first; `fuel` bounds the walk by the map's size. */
export function eraseAbove<K, V>(anchor: K, inside: (key: K) => boolean, fuel: number, map: OrderedMap<K, V>, cmp: Compare<K>): OrderedMap<K, V> {
  let current = map;
  for (let left = fuel; left > 0; left -= 1) {
    const key = orderedKeyAbove(current, anchor, cmp);
    if (key === undefined || !inside(key)) return current;
    current = orderedErase(current, key, cmp);
  }
  return current;
}

/** Erase the keys below `anchor` while `inside` holds, the nearest first; `fuel` bounds the walk by the map's size. */
export function eraseBelow<K, V>(anchor: K, inside: (key: K) => boolean, fuel: number, map: OrderedMap<K, V>, cmp: Compare<K>): OrderedMap<K, V> {
  let current = map;
  for (let left = fuel; left > 0; left -= 1) {
    const key = orderedKeyBelow(current, anchor, cmp);
    if (key === undefined || !inside(key)) return current;
    current = orderedErase(current, key, cmp);
  }
  return current;
}

/**
 * Erase the keys `inside` selects, given a key `anchor` that, with them, forms one interval of the key order: the anchor
 * itself if selected, then the selected keys on either side of it.
 */
export function eraseRange<K, V>(map: OrderedMap<K, V>, anchor: K, inside: (key: K) => boolean, cmp: Compare<K>): OrderedMap<K, V> {
  const cut = inside(anchor) ? orderedErase(map, anchor, cmp) : map;
  const fuel = orderedSize(cut);
  return eraseBelow(anchor, inside, fuel, eraseAbove(anchor, inside, fuel, cut, cmp), cmp);
}
