/**
 * The busy index's counting, transcribed from `Kernel/State/Busy.lean`: how `State.busyCount` (DC21, DC29) moves, and
 * which scope occurrence an open item or an occurrence keeps busy. Part of `state.ts`, which re-exports it.
 */
import { type OrderedMap, orderedErase, orderedGet, orderedInsert } from "./map.js";
import { type OpenItem } from "./items.js";
import { compareScopeOccurrenceId, type Occurrence, type ScopeOccurrenceId } from "./occurrence.js";

/** Lean's `busyMark`: `count` with one more busy mark on each of `scopes`, repeats counted. */
export function busyMark(count: OrderedMap<ScopeOccurrenceId, number>, scopes: readonly ScopeOccurrenceId[]): OrderedMap<ScopeOccurrenceId, number> {
  return scopes.reduce<OrderedMap<ScopeOccurrenceId, number>>((current, scope) =>
    orderedInsert(current, scope, (orderedGet(current, scope, compareScopeOccurrenceId) ?? 0) + 1, compareScopeOccurrenceId), count);
}

/** Lean's `busyUnmark`: `count` with one busy mark fewer on each of `scopes`, a count reaching zero erased. */
export function busyUnmark(count: OrderedMap<ScopeOccurrenceId, number>, scopes: readonly ScopeOccurrenceId[]): OrderedMap<ScopeOccurrenceId, number> {
  return scopes.reduce<OrderedMap<ScopeOccurrenceId, number>>((current, scope) => {
    const n = orderedGet(current, scope, compareScopeOccurrenceId) ?? 0;
    return n <= 1 ? orderedErase(current, scope, compareScopeOccurrenceId) : orderedInsert(current, scope, n - 1, compareScopeOccurrenceId);
  }, count);
}

/** Lean's `OpenItem.busy`: the scope occurrence an open item keeps busy, none for a passive one. */
export function openItemBusy(item: OpenItem): ScopeOccurrenceId[] {
  return item.passive ? [] : [item.scope];
}

/** Lean's `Occurrence.busy`: the scope occurrence an occurrence keeps busy once begun. */
export function occurrenceBusy(occurrence: Occurrence): ScopeOccurrenceId[] {
  return occurrence.begun ? [occurrence.scope] : [];
}
