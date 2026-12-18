/**
 * The busy index's counting, transcribed from `Kernel/State/Busy.lean`: how `State.busyCount` (DC21, DC29) moves, and
 * which scope occurrence an open item or an occurrence keeps busy; how the token, owner and item indexes move; which
 * position of `State.reachIn` an open item or a scope occurrence is. Part of `state.ts`, which re-exports it.
 */
import { compareStrings, type ElementId } from "../il/types.js";
import { countMark, countUnmark, type OrderedMap, orderedEntries, orderedErase, orderedGet, orderedInsert } from "./map.js";
import { compareItemKey, type ItemKey, type OpenItem, openItemAttachedTo, openItemCommittedFlow, openItemPassive, type OpenItems } from "./items.js";
import { reachKey, type ReachKey, ReachKeyTag, type ReachEntry, type ReachIndex, reachMark, reachUnmark } from "./reach.js";
import {
  compareInstanceName, compareOccurrenceId, compareScopeOccurrenceId, compareUnitKey, type InstanceName, type Occurrence, type OccurrenceId,
  occurrenceIdParts, rootScope, type ScopeMap,
  type ScopeOccurrence, type ScopeOccurrenceId, type UnitKey, scopeOccurrenceParent,
} from "./occurrence.js";

/** Lean's `busyMark`: `count` with one more busy mark on each of `scopes`, repeats counted. */
export function busyMark(count: OrderedMap<ScopeOccurrenceId, number>, scopes: readonly ScopeOccurrenceId[]): OrderedMap<ScopeOccurrenceId, number> {
  return countMark(count, scopes, compareScopeOccurrenceId);
}

/** Lean's `busyUnmark`: `count` with one busy mark fewer on each of `scopes`, a count reaching zero erased. */
export function busyUnmark(count: OrderedMap<ScopeOccurrenceId, number>, scopes: readonly ScopeOccurrenceId[]): OrderedMap<ScopeOccurrenceId, number> {
  return countUnmark(count, scopes, compareScopeOccurrenceId);
}

/** Re-exported for `called.ts`, `removal.ts` and `rename.ts`, which write the called-instance index. */
export { countMark, countUnmark };
/** Re-exported for `draft.ts`, which imports no other module that declares them. */
export { type OrderedMap };
export { type Occurrence, type ScopeOccurrence };
/** Lean's `CalledIndex` (`State.calledIn`): how many standing scope occurrences call each instance name. */
export type CalledIndex = OrderedMap<InstanceName, number>;

/** Lean's `LeftInstances` (`State.leftInstances`): the called instances a closure's scope removals left, a set. */
export type LeftInstances = OrderedMap<InstanceName, true>;

/** Lean's `leftRecord`: `left` with `names` recorded. */
export function leftRecord(left: LeftInstances, names: readonly InstanceName[]): LeftInstances {
  return names.reduce<LeftInstances>((recorded, name) => orderedInsert(recorded, name, true, compareInstanceName), left);
}

/** The instance a scope occurrence calls, as a list: none, or its one name (Lean's `(·.calledInstance)` filterMap). */
export function calledNames(entries: readonly (ScopeOccurrence | null | undefined)[]): InstanceName[] {
  return entries.flatMap((entry) => entry?.calledInstance ?? []);
}

/** Lean's `idleInsert`: `reports` with `scopes` added under `issuer`, unchanged when `scopes` is empty. */
export function idleInsert(
  reports: OrderedMap<UnitKey, OrderedMap<ScopeOccurrenceId, true>>, issuer: UnitKey, scopes: readonly ScopeOccurrenceId[],
): OrderedMap<UnitKey, OrderedMap<ScopeOccurrenceId, true>> {
  if (scopes.length === 0) return reports;
  const set = scopes.reduce((into, scope) => orderedInsert(into, scope, true, compareScopeOccurrenceId), orderedGet(reports, issuer, compareUnitKey) ?? null);
  return orderedInsert(reports, issuer, set, compareUnitKey);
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

/**
 * Lean's `idleReportedScopes`: every scope occurrence `reports` holds under any unit, a list whose every reader collects
 * it into a set, so the order of the units, which is no order of entry, is read nowhere (KD7).
 */
export function idleReportedScopes(reports: OrderedMap<UnitKey, OrderedMap<ScopeOccurrenceId, true>>): ScopeOccurrenceId[] {
  return orderedEntries(reports).flatMap(([, reported]) => orderedEntries(reported).map(([scope]) => scope));
}

/**
 * Lean's `idleSeed`, the seed unit's set (`State.idleSeed`): a committed state's idle scope occurrences, `scopes` other
 * than the root that `count` holds idle. Its callers leave out the frames (`ScopeOccurrence.frame`): every waiting
 * occurrence's is idle, so each input would pass over all of them.
 */
export function idleSeedOf(count: OrderedMap<ScopeOccurrenceId, number>, scopes: readonly ScopeOccurrenceId[]): OrderedMap<ScopeOccurrenceId, true> {
  return scopes.reduce<OrderedMap<ScopeOccurrenceId, true>>((seed, scope) => scope === rootScope || orderedGet(count, scope, compareScopeOccurrenceId) !== undefined
    ? seed : orderedInsert(seed, scope, true, compareScopeOccurrenceId), null);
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

/**
 * Lean's `ItemIndex`, an index of the open items by a key each may name (DC21): under each key, the keys of the open items
 * that name it; no key keeps an empty set. Its functions take the key's order, as Lean's take its `Ord`, and spell the
 * shape out, since an alias over a key parameter hides the key from the unit-keyed map rule (KD7).
 */
type ItemSet = OrderedMap<ItemKey, true>;

/** Lean's `ItemIndex OccurrenceId` (`State.attached`): the open items by the occurrence they are attached to. */
export type AttachedIndex = OrderedMap<OccurrenceId, ItemSet>;

/** Lean's `ItemIndex String` (`State.elements`): the open items by their element (`OpenItem.byElement`). */
export type ElementIndex = OrderedMap<string, ItemSet>;

/** Lean's `OpenItem.byElement`: the key `State.elements` indexes an open item under, its element's identifier. */
export function itemByElement(item: OpenItem): string {
  return item.element;
}

/**
 * The attachment, element and reach indexes with the item `old` under `key`, if any, replaced by `item`, if any: Lean's
 * `putItem` and `closeItem` upkeep of `State.attached`, `State.elements` and `State.reachIn`, field by field.
 */
export function itemIndexesMoved(
  indexes: { readonly attached: AttachedIndex; readonly elements: ElementIndex; readonly reachIn: ReachIndex }, key: ItemKey, old: OpenItem | undefined,
  item: OpenItem | undefined,
): { attached: AttachedIndex; elements: ElementIndex; reachIn: ReachIndex } {
  const attached = itemsDrop(indexes.attached, key, old === undefined ? null : openItemAttachedTo(old), compareOccurrenceId);
  const elements = itemsDrop(indexes.elements, key, old === undefined ? null : itemByElement(old), compareStrings);
  const reachIn = reachUnmark(reachMark(indexes.reachIn, openItemReach(item)), openItemReach(old));
  return item === undefined ? { attached, elements, reachIn } : {
    attached: itemsPut(attached, key, openItemAttachedTo(item), compareOccurrenceId), elements: itemsPut(elements, key, itemByElement(item), compareStrings), reachIn,
  };
}

/** Lean's `itemsPut`: `index` with the item key `item` under `key`, if it names one (`ownersPut`'s shape). */
export function itemsPut<K>(index: OrderedMap<K, ItemSet>, item: ItemKey, key: K | null, cmp: (left: K, right: K) => number): OrderedMap<K, ItemSet> {
  if (key === null) return index;
  return orderedInsert(index, key, orderedInsert(orderedGet(index, key, cmp) ?? null, item, true, compareItemKey), cmp);
}

/** Lean's `itemsDrop`: `index` without the item key `item` under `key`, if it names one, a key left with none erased. */
export function itemsDrop<K>(index: OrderedMap<K, ItemSet>, item: ItemKey, key: K | null, cmp: (left: K, right: K) => number): OrderedMap<K, ItemSet> {
  if (key === null) return index;
  const rest = orderedErase(orderedGet(index, key, cmp) ?? null, item, compareItemKey);
  return rest === null ? orderedErase(index, key, cmp) : orderedInsert(index, key, rest, cmp);
}

/**
 * Lean's `itemsIn`: the items of `items` that `index` holds under `key`, in key order, each looked up by key and kept only
 * if `named` names `key` (`ownedIn`'s shape).
 */
export function itemsIn<K>(
  index: OrderedMap<K, ItemSet>, items: OpenItems, named: (item: OpenItem) => K | null, key: K, cmp: (left: K, right: K) => number,
): OpenItem[] {
  const found: OpenItem[] = [];
  for (const [itemKey] of orderedEntries(orderedGet(index, key, cmp) ?? null)) {
    const item = orderedGet(items, itemKey, compareItemKey);
    const name = item === undefined ? null : named(item);
    if (item !== undefined && name !== null && cmp(name, key) === 0) found.push(item);
  }
  return found;
}

/** Lean's `itemsOf`: the index of `items` by `named`, built in one pass, what the renaming writes and the host restores. */
export function itemsOf<K>(named: (item: OpenItem) => K | null, items: OpenItems, cmp: (left: K, right: K) => number): OrderedMap<K, ItemSet> {
  return orderedEntries(items).reduce<OrderedMap<K, ItemSet>>((index, [key, item]) => itemsPut(index, key, named(item), cmp), null);
}

/**
 * The attachment and element indexes without the open items `items`, each dropped from under the keys it names: the
 * upkeep of `State.attached` and `State.elements` by Lean's cuts of the open items (`closeOwnItems`, `disarm`,
 * `clearInside`, `withdrawInside`).
 */
export function itemIndexesCut(
  indexes: { readonly attached: AttachedIndex; readonly elements: ElementIndex }, items: readonly OpenItem[],
): { attached: AttachedIndex; elements: ElementIndex } {
  return {
    attached: items.reduce((index, item) => itemsDrop(index, item.id, openItemAttachedTo(item), compareOccurrenceId), indexes.attached),
    elements: items.reduce((index, item) => itemsDrop(index, item.id, itemByElement(item), compareStrings), indexes.elements),
  };
}

/** Lean's `OpenItem.busy`: the scope occurrence an open item keeps busy, none for a passive one. */
export function openItemBusy(item: OpenItem): ScopeOccurrenceId[] {
  return openItemPassive(item) ? [] : [item.scope];
}

/** Lean's `Occurrence.busy`: the scope occurrence an occurrence keeps busy once begun. */
export function occurrenceBusy(occurrence: Occurrence): ScopeOccurrenceId[] {
  return occurrence.begun ? [occurrence.scope] : [];
}

/**
 * Lean's `OpenItem.positionElement`: where an open item stands as a position: an attached item, a boundary's or an
 * Event-Based Gateway arm's subscription, at its host's element, as CIB keeps a boundary's subscription on an event-scope
 * execution no join reads and an arm's on the gateway's execution (R-36); any other at its own element. So the one item
 * at a boundary's key is the boundary's `finish` job (`positionFlows`), an `after` job standing on its flow (`openItemReachKey`).
 */
export function openItemPositionElement(item: OpenItem): ElementId {
  const host = openItemAttachedTo(item);
  return host === null ? item.element : occurrenceIdParts(host).element;
}

/**
 * Lean's `OpenItem.reachKey`: the key an open item stands under as a position: an `after` job's flow, read off its kind, which its token is
 * committed to, as a queued token's and a suspended completion's selected flows are (BPMN 2.0.2 Table 13.3; CIB within the
 * creating command, `InclusiveGatewayActivityBehavior.java:132-135`; after a reload CIB starts from the element, D10's
 * CIB-DEV candidate); any other item at its position element (`openItemPositionElement`).
 */
export function openItemReachKey(item: OpenItem): ReachKey {
  const flow = openItemCommittedFlow(item);
  return flow !== null ? reachKey(ReachKeyTag.Flow, flow) : reachKey(ReachKeyTag.Element, openItemPositionElement(item));
}

/** Lean's `OpenItem.elementReach`: a non-passive open item is a position in its scope occurrence under its key (`openItemReachKey`). */
export function openItemReach(item: OpenItem | undefined): ReachEntry[] {
  return item === undefined || openItemPassive(item) ? [] : [[item.scope, openItemReachKey(item)]];
}

/** Lean's `ScopeOccurrence.elementReach`: a child scope occurrence with an element is a position of that element in its parent. */
export function scopeReach(entry: ScopeOccurrence | null | undefined): ReachEntry[] {
  const parent = scopeOccurrenceParent(entry);
  return entry === null || entry === undefined || parent === null || entry.element === null ? [] : [[parent, reachKey(ReachKeyTag.Element, entry.element)]];
}
