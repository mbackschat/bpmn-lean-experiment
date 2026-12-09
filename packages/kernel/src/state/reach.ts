/**
 * The reach indexes' shape, transcribed from `Kernel/State/Reach.lean`: how a reach index (DC21) moves, one count per
 * position an Inclusive join's reach starts from under its scope occurrence and its key. `State.reachIn` counts the
 * positions of the state's entries (`reachEntries` in `state/rename.ts`) and `Compensations.resumes` those of the
 * compensation runs' resumes (`runReach` in `state/slots.ts`). Part of `state.ts`, which re-exports it.
 */
import { compareStrings, type ElementId, type FlowId } from "../il/types.js";
import { type OrderedMap, orderedEntries, orderedErase, orderedGet, orderedInsert } from "./map.js";
import { compareScopeOccurrenceId, type ScopeOccurrenceId } from "./key.js";
/** Re-exported for `slots.ts`, as Lean's `Kernel.State.Slots` sees `Kernel.State.Key` and `Kernel.State.Map` only through
 * this module. */
export {
  ActivationRole, activationRoleIsElement, activationRoleIsJob, compareInstanceName, compareIssue, compareOccurrenceId, compareOccurrenceName, type InstanceName, type Issue, issueText,
  type OccurrenceId, occurrenceAnchor, occurrenceIdParts, type OccurrenceKey, type OccurrenceName, orientKeyOrder, type ScopeOccurrenceId, scopeParent,
  compareScopeOccurrenceId, compareUnitKey, type UnitKey,
} from "./key.js";
export {
  countMark, countUnmark, type OrderedMap, orderedEntries, orderedErase, orderedFilter, orderedGet, orderedGetD, orderedHas, orderedInsert, orderedInsertIfNew, orderedMinKey,
  orderedModify, orderedOfSorted, orderedOfSortedChecked, orderedSize, orderedValues,
} from "./map.js";

/**
 * Lean's `ReachKey`'s constructors, each the tag its key text starts with: Lean orders keys by kind, then by identifier,
 * and the text `<tag>:<identifier>` orders alike under `compareStrings`.
 */
export enum ReachKeyTag { Flow = "0", Element = "1", Parked = "2" }

/** Lean's `ReachKey` as its text: the tag, a colon and the flow's or element's identifier. */
export type ReachKey = string;

/** The key of `tag` for `name`. */
export function reachKey(tag: ReachKeyTag, name: FlowId | ElementId): ReachKey {
  return `${tag}:${name}`;
}

/** The tag and identifier of `key`, the inverse of `reachKey`. */
export function reachKeyParts(key: ReachKey): readonly [ReachKeyTag, string] {
  return [key.slice(0, 1) as ReachKeyTag, key.slice(2)];
}

/**
 * Lean's `ReachIndex` (`State.reachIn`): under each scope occurrence, how many of its positions an Inclusive join's
 * reach starts from (`positions` in `feature/flow/reach.ts`) hold each key. No entry for a count of zero, no scope
 * occurrence with none.
 */
export type ReachIndex = OrderedMap<ScopeOccurrenceId, OrderedMap<ReachKey, number>>;

/** One position of a scope occurrence, by the key `ReachIndex` counts it under. */
export type ReachEntry = readonly [ScopeOccurrenceId, ReachKey];

/** Lean's `reachMark`: `index` with one more count of each entry. */
export function reachMark(index: ReachIndex, entries: readonly ReachEntry[]): ReachIndex {
  let current = index;
  for (const [scope, key] of entries) {
    const inner = orderedGet(current, scope, compareScopeOccurrenceId) ?? null;
    current = orderedInsert(current, scope, orderedInsert(inner, key, (orderedGet(inner, key, compareStrings) ?? 0) + 1, compareStrings), compareScopeOccurrenceId);
  }
  return current;
}

/** Lean's `reachUnmark`: `index` with one count fewer of each entry, a count reaching zero erased, an empty scope erased. */
export function reachUnmark(index: ReachIndex, entries: readonly ReachEntry[]): ReachIndex {
  let current = index;
  for (const [scope, key] of entries) {
    const inner = orderedGet(current, scope, compareScopeOccurrenceId) ?? null;
    const n = orderedGet(inner, key, compareStrings) ?? 0;
    const rest = n <= 1 ? orderedErase(inner, key, compareStrings) : orderedInsert(inner, key, n - 1, compareStrings);
    current = rest === null ? orderedErase(current, scope, compareScopeOccurrenceId) : orderedInsert(current, scope, rest, compareScopeOccurrenceId);
  }
  return current;
}

/** The keys `index` holds under `scope`, in key order: what an Inclusive join reads its positions from. */
export function reachKeys(index: ReachIndex, scope: ScopeOccurrenceId): ReachKey[] {
  return orderedEntries(orderedGet(index, scope, compareScopeOccurrenceId) ?? null).map(([key]) => key);
}
