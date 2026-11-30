/**
 * The busy index's counting, transcribed from `Kernel/State/Busy.lean`: how `State.busyCount` (DC21, DC29) moves, and
 * which scope occurrence an open item or an occurrence keeps busy; how the token index and the owner index move. Part of
 * `state.ts`, which re-exports it.
 */
import { type OrderedMap, orderedEntries, orderedErase, orderedGet, orderedInsert } from "./map.js";
import { type OpenItem } from "./items.js";
import {
  compareOccurrenceId, compareScopeOccurrenceId, compareUnitKey, type Occurrence, type OccurrenceId, rootScope, type ScopeMap,
  type ScopeOccurrence, type ScopeOccurrenceId, type UnitKey,
} from "./occurrence.js";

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

/**
 * Lean's `idleReport` (`State.idled`): `reports` with `scopes` other than the root reported under `issuer`, keyed by the
 * issuer so two units' reports land alike in either order. The root is never indexed, and a closure that moves tokens
 * in the root unmarks it at almost every writer (Lean's `idleReport` records the cost).
 */
export function idleReport(
  reports: OrderedMap<UnitKey, OrderedMap<ScopeOccurrenceId, true>>, issuer: UnitKey, scopes: readonly ScopeOccurrenceId[],
): OrderedMap<UnitKey, OrderedMap<ScopeOccurrenceId, true>> {
  let set: OrderedMap<ScopeOccurrenceId, true> | undefined;
  for (const scope of scopes) {
    if (scope === rootScope) continue;
    set = orderedInsert(set ?? orderedGet(reports, issuer, compareUnitKey) ?? null, scope, true, compareScopeOccurrenceId);
  }
  return set === undefined ? reports : orderedInsert(reports, issuer, set, compareUnitKey);
}

/** Lean's `TokenIndex` (`State.tokensIn`): under each scope occurrence, the keys of the queued tokens that keep it busy. */
export type TokenIndex = OrderedMap<ScopeOccurrenceId, OrderedMap<UnitKey, true>>;

/** Lean's `tokensAdd`: `index` with `unit` under `scope`. */
export function tokensAdd(index: TokenIndex, scope: ScopeOccurrenceId, unit: UnitKey): TokenIndex {
  return orderedInsert(index, scope, orderedInsert(orderedGet(index, scope, compareScopeOccurrenceId) ?? null, unit, true, compareUnitKey), compareScopeOccurrenceId);
}

/** Lean's `tokensReplaced`: `index` without `unit` under `old`, the scope occurrence a replaced or taken token kept busy. */
export function tokensReplaced(index: TokenIndex, old: ScopeOccurrenceId | undefined, unit: UnitKey): TokenIndex {
  if (old === undefined) return index;
  const rest = orderedErase(orderedGet(index, old, compareScopeOccurrenceId) ?? null, unit, compareUnitKey);
  return rest === null ? orderedErase(index, old, compareScopeOccurrenceId) : orderedInsert(index, old, rest, compareScopeOccurrenceId);
}

/**
 * Lean's `tokensTake`: the keys under `scopes`, each scope occurrence read once: the index without them, their keys, and
 * the scope occurrence each key was under. Read only as sets (KD7).
 */
export function tokensTake(index: TokenIndex, scopes: readonly ScopeOccurrenceId[]): readonly [TokenIndex, UnitKey[], ScopeOccurrenceId[]] {
  let rest = index;
  const units: UnitKey[] = [];
  const under: ScopeOccurrenceId[] = [];
  for (const scope of scopes) {
    for (const [unit] of orderedEntries(orderedGet(rest, scope, compareScopeOccurrenceId) ?? null)) { units.push(unit); under.push(scope); }
    rest = orderedErase(rest, scope, compareScopeOccurrenceId);
  }
  return [rest, units, under];
}

/** Lean's `OwnerIndex` (`State.owners`): under each occurrence that owns one, the scope occurrences it owns; no empty set. */
export type OwnerIndex = OrderedMap<OccurrenceId, OrderedMap<ScopeOccurrenceId, true>>;

/** Lean's `ownersPut`: `index` with `scope` under `owner`, if it names one (`tokensAdd`'s shape). */
export function ownersPut(index: OwnerIndex, scope: ScopeOccurrenceId, owner: OccurrenceId | null): OwnerIndex {
  if (owner === null) return index;
  return orderedInsert(index, owner, orderedInsert(orderedGet(index, owner, compareOccurrenceId) ?? null, scope, true, compareScopeOccurrenceId), compareOccurrenceId);
}

/** Lean's `ownersDrop`: `index` without `scope` under `owner`, if it names one, an owner left with none erased. */
export function ownersDrop(index: OwnerIndex, scope: ScopeOccurrenceId, owner: OccurrenceId | null): OwnerIndex {
  if (owner === null) return index;
  const rest = orderedErase(orderedGet(index, owner, compareOccurrenceId) ?? null, scope, compareScopeOccurrenceId);
  return rest === null ? orderedErase(index, owner, compareOccurrenceId) : orderedInsert(index, owner, rest, compareOccurrenceId);
}

/**
 * Lean's `ownedIn`: the scope occurrences of `scopes` the occurrence `owner` owns, in key order: the set under `owner` in
 * `index` (DC21), each looked up by key and kept only if it names `owner`.
 */
export function ownedIn(index: OwnerIndex, scopes: ScopeMap, owner: OccurrenceId): ScopeOccurrence[] {
  const owned: ScopeOccurrence[] = [];
  for (const [scope] of orderedEntries(orderedGet(index, owner, compareOccurrenceId) ?? null)) {
    const entry = orderedGet(scopes, scope, compareScopeOccurrenceId);
    if (entry !== undefined && entry.occurrence === owner) owned.push(entry);
  }
  return owned;
}

/** Lean's `ownersOf`: the owner index of `scopes`, built in one pass, what the renaming writes and the host restores. */
export function ownersOf(scopes: ScopeMap): OwnerIndex {
  return orderedEntries(scopes).reduce<OwnerIndex>((index, [scope, entry]) => ownersPut(index, scope, entry.occurrence), null);
}

/** Lean's `OpenItem.busy`: the scope occurrence an open item keeps busy, none for a passive one. */
export function openItemBusy(item: OpenItem): ScopeOccurrenceId[] {
  return item.passive ? [] : [item.scope];
}

/** Lean's `Occurrence.busy`: the scope occurrence an occurrence keeps busy once begun. */
export function occurrenceBusy(occurrence: Occurrence): ScopeOccurrenceId[] {
  return occurrence.begun ? [occurrence.scope] : [];
}
