/**
 * The scope tree, transcribed from `Kernel/State/Tree.lean`: what lies inside a scope occurrence, read from the
 * structural keys (KD1), a key lying below another when that one is a proper tail of it. `inside` is the set the
 * membership readers ask; `subtree` the same scope occurrences in the order a clearing journals them, by their order
 * positions (DC25). Both read the scope occurrences below as one key range (`nestedKeys`, DC21), never by a pass over the
 * map. What stands within a scope occurrence, its occurrences, open items and nested scope entries, is read the same way,
 * as the key range anchored at it (`occurrencesWithin`, `itemsWithin`, `scopesBelow`), and so is what a clearing removes
 * (`clearedOccurrences`, `clearedItems`). Part of the State layer, above `state.ts` and `range.ts`; `hooks.ts` re-exports
 * it to the features.
 */
import {
  compareItemKey, compareOccurrenceId, compareScopeOccurrenceId, type Issue, type ItemKey, ItemRole, type Occurrence, type OccurrenceId,
  occurrenceAnchor, occurrenceIdParts, type OpenItem, type Parked, type Held, root, type ScopeOccurrence, type ScopeOccurrenceId, scopeEncloses,
  scopeOf, scopeParent, type State, type OrderedMap, compareUnitKey, issuerUnit, orderedGet, orderedGetD, parkedPickStep,
  calledRoot, orderedSize, scopeOccurrenceParent,
} from "../state.js";
import { rangeKeys, rangeValues } from "./range.js";
import { parkedFirst, parkedFirstLive, type ParkedIndex, type ParkedPlace, placeLive } from "./parked-order.js";
import { type ElementId, type FlowId } from "../il/types.js";

/**
 * Whether the key `inner` lies strictly below the key `outer`: `outer` is a proper tail of it. A key's text ends with its
 * parent's and each segment adds text, so that holds exactly when `inner`'s text is the longer and `outer`'s ends it at a
 * segment boundary (`scopeEncloses`): one pass over `inner`'s text, as Lean compares only the tail as long as `outer`.
 */
export function below(outer: ScopeOccurrenceId, inner: ScopeOccurrenceId): boolean {
  return inner.length > outer.length && scopeEncloses(outer, inner);
}

/**
 * The keys of the standing scope occurrences strictly below `scope`, in key order: one key range anchored at `scope`,
 * since keys order outermost first (KD1).
 */
export function nestedKeys(state: State, scope: ScopeOccurrenceId): ScopeOccurrenceId[] {
  return rangeKeys(state.scopes, scope, (key) => below(scope, key), compareScopeOccurrenceId);
}

/**
 * The scope occurrences inside `scope`, transitively, including `scope`, in no order a reader may rely on: the readers
 * that only ask whether a scope occurrence lies inside read this.
 */
export function inside(state: State, scope: ScopeOccurrenceId): readonly ScopeOccurrenceId[] {
  return [scope, ...nestedKeys(state, scope)];
}

/**
 * Lean's `insideHas`: whether `key` is one of `inside(scope)`'s, `scope` itself or a standing scope occurrence strictly
 * below it, one lookup, so a reader that asks it of each entry of a list makes no pass over the subtree per entry (DC21).
 */
export function insideHas(state: State, scope: ScopeOccurrenceId, key: ScopeOccurrenceId): boolean {
  return key === scope || (below(scope, key) && scopeOf(state, key) !== null);
}

/**
 * The order positions of the scope occurrences on `inner`'s key below the key `outer`, outermost first. A key no
 * standing scope occurrence holds ranks as the root does; in a well-formed state every key between two standing ones
 * stands.
 */
export function ranks(state: State, outer: ScopeOccurrenceId, inner: ScopeOccurrenceId): readonly Issue[] {
  const positions: Issue[] = [];
  for (let current = inner; current !== outer && current !== root; current = scopeParent(current) ?? root) {
    positions.unshift(scopeOf(state, current)?.position ?? 0);
  }
  return positions;
}

/**
 * Lean's `ranksNotAfter`: whether the ranks `left` come no later than the ranks `right` of the same length under the
 * position order `le`, position by position, the first that differs deciding.
 */
function ranksNotAfter(le: (left: Issue, right: Issue) => boolean, left: readonly Issue[], right: readonly Issue[]): boolean {
  for (let index = 0; index < left.length; index += 1) {
    if (index >= right.length) return false;
    const [a, b] = [left[index] as Issue, right[index] as Issue];
    if (!le(a, b)) return false;
    if (!le(b, a)) return true;
  }
  return true;
}

/**
 * The scope occurrences inside `scope`, transitively, including `scope`, the deepest last: breadth first, each level in
 * the order of its parents and then of its own order positions under `le` (`ranks`), shorter first. The journal of a
 * clearing reads this order (`clearInside`). Lean's `mergeSort` is stable, as `Array.prototype.sort` is.
 */
export function subtree(state: State, le: (left: Issue, right: Issue) => boolean, scope: ScopeOccurrenceId): readonly ScopeOccurrenceId[] {
  const nested = nestedKeys(state, scope).map((key) => [ranks(state, scope, key), key] as const);
  const notAfter = (a: readonly Issue[], b: readonly Issue[]): boolean =>
    a.length < b.length || (a.length === b.length && ranksNotAfter(le, a, b));
  return [scope, ...nested.sort((left, right) => notAfter(left[0], right[0]) ? (notAfter(right[0], left[0]) ? 0 : -1) : 1)
    .map(([, id]) => id)];
}

/** Whether the key `key` lies within `scope`: `scope` itself or strictly below it (`State.atOrBelow`). */
function atOrBelow(scope: ScopeOccurrenceId, key: ScopeOccurrenceId): boolean {
  return key === scope || below(scope, key);
}

/** Lean's `State.ownItems`: the open items of the occurrence `id`, in key order, one key range (DC21). */
export function ownItems(state: State, id: OccurrenceId): OpenItem[] {
  return rangeValues(state.openItems, { occurrence: id, role: ItemRole.Wait, ordinal: 0 }, (key) => key.occurrence === id, compareItemKey);
}

/** The occurrences keyed in `scope`, in key order: one key range (`State.occurrencesAt`, DC21). */
function occurrencesAt(state: State, scope: ScopeOccurrenceId): Occurrence[] {
  return rangeValues(state.occurrences, occurrenceAnchor(scope), (key) => occurrenceIdParts(key).scope === scope, compareOccurrenceId);
}

/** The occurrences keyed within `scope`, its own and those below it, in key order (`State.occurrencesWithin`). */
export function occurrencesWithin(state: State, scope: ScopeOccurrenceId): Occurrence[] {
  return rangeValues(state.occurrences, occurrenceAnchor(scope), (key) => atOrBelow(scope, occurrenceIdParts(key).scope), compareOccurrenceId);
}

/**
 * The arrivals parked within `scope`, its own and those below it, in key order: one key range, since a parked key is its
 * occurrence's (`State.parkedWithin`, DC21).
 */
export function parkedWithin(state: State, scope: ScopeOccurrenceId): Parked[] {
  return rangeValues(state.slots.parked, occurrenceAnchor(scope), (key) => atOrBelow(scope, occurrenceIdParts(key).scope), compareOccurrenceId);
}

/**
 * Lean's `State.heldWithin`: the occurrences held within `scope`, its own and those below it, in key order: one key range,
 * since a held key is its occurrence's (DC21).
 */
export function heldWithin(state: State, scope: ScopeOccurrenceId): Held[] {
  return rangeValues(state.slots.held, occurrenceAnchor(scope), (key) => atOrBelow(scope, occurrenceIdParts(key).scope), compareOccurrenceId);
}

/**
 * Lean's `State.leastParked`: the arrival parked on `flow` at the join `element` in `scope` whose place comes first in the
 * parking order index (`parked-order.ts`), of least order position under `orderInvariant`; checked against the parked map.
 */
export function leastParked(state: State, scope: ScopeOccurrenceId, element: ElementId, flow: FlowId): Parked | null {
  const place = parkedFirst(state.slots.parkedIndex, scope, element, flow);
  return place !== null && placeLive(state.slots.parked, place) ? { occurrence: place.occurrence, flow: place.flow, scope: place.scope } : null;
}

/** Lean's `State.placeArrival?`: the arrival a place of the parking order index names, when the parked map still holds it. */
export function placeArrival(state: State, place: ParkedPlace): Parked | null {
  return placeLive(state.slots.parked, place) ? { occurrence: place.occurrence, flow: place.flow, scope: place.scope } : null;
}

/**
 * Lean's `State.committedParked`: `leastParked` when its arrival's issue is committed, which comes before every fresh
 * position under either schedule.
 */
export function committedParked(state: State, scope: ScopeOccurrenceId, element: ElementId, flow: FlowId): Parked | null {
  const place = parkedFirst(state.slots.parkedIndex, scope, element, flow);
  return place !== null && place.tie.tag === 1 && placeLive(state.slots.parked, place)
    ? { occurrence: place.occurrence, flow: place.flow, scope: place.scope } : null;
}

/**
 * Lean's `freshParked`: the least fresh arrival on `flow` at `element` in `scope` under `le` (`declarationDepthFirst`),
 * the least place of the settle record `runs`, which places the arrivals parked before the running unit by their issuing
 * unit's run position (`runsOf`), whose arrival is still parked, against each arrival the issuer reported parking there
 * (`FeatureSlots.parkedBy`).
 */
export function freshParked(
  state: State, runs: ParkedIndex, le: (left: Issue, right: Issue) => boolean, scope: ScopeOccurrenceId, element: ElementId, flow: FlowId,
): Parked | null {
  const place = parkedFirstLive(runs, state.slots.parked, scope, element, flow);
  const first: Parked | null = place === null ? null : { occurrence: place.occurrence, flow: place.flow, scope: place.scope };
  return orderedGetD(state.slots.parkedBy, issuerUnit(state), compareUnitKey, [])
    .filter((waiting) => waiting.flow === flow && waiting.scope === scope
      && orderedGet(state.slots.parked, waiting.occurrence, compareOccurrenceId)?.flow === flow)
    .reduce<Parked | null>((found, waiting) => parkedPickStep(le, found, waiting), first);
}

/** The open items keyed within `scope`, in key order: one key range (`State.itemsWithin`). */
function itemsWithin(state: State, scope: ScopeOccurrenceId): OpenItem[] {
  return rangeValues(state.openItems, { occurrence: occurrenceAnchor(scope), role: ItemRole.Wait, ordinal: 0 },
    (key) => atOrBelow(scope, occurrenceIdParts(key.occurrence).scope), compareItemKey);
}

/**
 * The keys of `items` keyed within `scope`, in key order: `itemsWithin`'s key range, read off a set of item keys, as
 * `Feature.Subscriptions.conditionalWithin` reads one element's keys in the element index (DC21).
 */
export function itemKeysWithin<V>(items: OrderedMap<ItemKey, V>, scope: ScopeOccurrenceId): ItemKey[] {
  return rangeKeys(items, { occurrence: occurrenceAnchor(scope), role: ItemRole.Wait, ordinal: 0 },
    (key) => atOrBelow(scope, occurrenceIdParts(key.occurrence).scope), compareItemKey);
}

/**
 * The open items inside `scope`, in key order: the key range within it, each asked whether it lies inside by one lookup
 * (`State.itemsInside`).
 */
export function itemsInside(state: State, scope: ScopeOccurrenceId): OpenItem[] {
  return itemsWithin(state, scope).filter((item) => insideHas(state, scope, item.scope));
}

/** The scope occurrences strictly below `scope`, in key order: one key range (`State.scopesBelow`). */
export function scopesBelow(state: State, scope: ScopeOccurrenceId): ScopeOccurrence[] {
  return rangeValues(state.scopes, scope, (key) => below(scope, key), compareScopeOccurrenceId);
}

/** Lean's stable sort by the order positions under `le`. */
function byPosition<T extends { readonly position: Issue }>(le: (left: Issue, right: Issue) => boolean, entries: T[]): T[] {
  return entries.sort((left, right) => le(left.position, right.position) ? (le(right.position, left.position) ? 0 : -1) : 1);
}

/**
 * The occurrences a clearing of `scope` removes, all but those `keep` names, deepest scope occurrence first, each level by
 * the order positions of its scope occurrences under `le` (`subtree`), then by the order positions of its occurrences
 * under `le`; each level is the key range of its scope occurrence (`State.clearedOccurrences`).
 */
export function clearedOccurrences(state: State, le: (left: Issue, right: Issue) => boolean, scope: ScopeOccurrenceId, keep: readonly OccurrenceId[]): Occurrence[] {
  return [...subtree(state, le, scope)].reverse().flatMap((current) =>
    byPosition(le, occurrencesAt(state, current).filter((occurrence) => occurrence.scope === current && !keep.includes(occurrence.id))));
}

/**
 * The open items a clearing of `scope` closes, all but those of the occurrences `keep` names, each asked whether it lies
 * inside by one lookup, never against the subtree's list (`State.clearedItems`).
 */
export function clearedItems(state: State, scope: ScopeOccurrenceId, keep: readonly OccurrenceId[]): OpenItem[] {
  return itemsWithin(state, scope).filter((item) => insideHas(state, scope, item.scope) && !keep.includes(item.id.occurrence));
}

/**
 * Lean's `State.inSubtree`: whether `scope` lies in `owner`'s subtree, no called instance's root between them: CIB offers a write to the
 * subscriptions under the scope that owns the variable (`VariableListenerInvocationListener.java:75-80`), whatever
 * shadows it there, and a called instance has its own variables; a held occurrence's release reads the same rule
 * (`step/release.ts`).
 */
export function inSubtree(state: State, owner: ScopeOccurrenceId, scope: ScopeOccurrenceId): boolean {
  let current: ScopeOccurrenceId | null = scope;
  for (let fuel = orderedSize(state.scopes) + 1; fuel > 0 && current !== null; fuel -= 1) {
    if (current === owner) return true;
    if (calledRoot(state, current)) return false;
    const at: ScopeOccurrenceId = current;
    current = scopeOccurrenceParent(scopeOf(state, at));
  }
  return false;
}
