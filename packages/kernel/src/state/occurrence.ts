/**
 * Occurrences, transcribed from `Kernel/State/Occurrence.lean`: the records of a begun flow-node occurrence and of a
 * scope occurrence and the continuation `step.ts` tells when an occurrence completes. Part of `state.ts`, which
 * re-exports it.
 */
import { assertNever, type ElementId, type FlowId } from "../il/types.js";
import {
  type ActivationRole, compareInstanceName, compareOccurrenceId, compareScopeOccurrenceId, compareUnitKey, type InstanceName, type Issue, type OccurrenceId,
  occurrenceIdParts, rootScope, type ScopeOccurrenceId, scopeParent, type UnitKey, compareScopeSlot, type ScopeSlot,
} from "./key.js";
import { type OrderedMap, orderedInsert, orderedOfSortedChecked, orderedValues } from "./map.js";
/** Re-exported for `busy.ts`, as Lean's `Kernel.State.Busy` sees `Kernel.State.Key` only through this module. */
export {
  compareInstanceName, compareOccurrenceId, compareScopeOccurrenceId, compareUnitKey, type InstanceName, type OccurrenceId, occurrenceIdParts,
  rootScope, type ScopeOccurrenceId, type UnitKey,
};
/** Re-exported for `state.ts` and `range.ts`, as Lean's `Kernel.State` and `Kernel.State.Range` see `Kernel.State.Map` only
 * through the modules they import. */
export {
  type OrderedMap, orderedAny, orderedCount, orderedEntries, orderedErase, orderedFilter, orderedFind, orderedGet, orderedGetD, orderedHas,
  orderedInsert, orderedInsertIfNew, orderedKeyAbove, orderedKeyBelow, orderedMapValues, orderedMaxKey, orderedMinKey, orderedModify, orderedPut,
  orderedSelect, orderedSize, orderedTake, orderedValues,
} from "./map.js";

/** Guarded type: `step.ts` owns matching on it; every other module reads it through `continuationBody` below. Whom `Step` tells when an occurrence completes. */
export enum ContinuationTag {
  /** Leave through the outgoing flows. */
  Flow = "flow",
  /** One instance of the Multi-Instance body occurrence `body`. */
  MultiInstance = "multiInstance",
  /**
   * A compensation handler, published in the scope occurrence `home` (`publishedIn`), which its context lies in but need
   * not be the context's parent.
   */
  Compensation = "compensation",
}

export type Continuation =
  | { readonly tag: ContinuationTag.Flow }
  | { readonly tag: ContinuationTag.MultiInstance; readonly body: OccurrenceId }
  | { readonly tag: ContinuationTag.Compensation; readonly home: ScopeOccurrenceId };

export const flowContinuation: Continuation = { tag: ContinuationTag.Flow };

/** What each continuation names: the type's one dispatch outside `step.ts` and the commit, kept beside the type (guard 1). */
function continuationView(
  continuation: Continuation,
): { readonly body: OccurrenceId | null; readonly home: ScopeOccurrenceId | null } {
  switch (continuation.tag) {
    case ContinuationTag.Flow:
      return { body: null, home: null };
    case ContinuationTag.MultiInstance:
      return { body: continuation.body, home: null };
    case ContinuationTag.Compensation:
      return { body: null, home: continuation.home };
  }
  return assertNever(continuation);
}

/** Lean's `Continuation.body?`: the Multi-Instance body occurrence an instance's occurrence completes into, else `null`. */
export function continuationBody(continuation: Continuation): OccurrenceId | null {
  return continuationView(continuation).body;
}

/**
 * Lean's `Continuation.home?`: the scope occurrence a compensation handler is published in, `null` for any other
 * continuation, whose occurrence is published where it begins.
 */
export function continuationHome(continuation: Continuation): ScopeOccurrenceId | null {
  return continuationView(continuation).home;
}

/**
 * Lean's `FlowSource`: the occurrence a flow token's source left by it, by its activation and role (`feature/flow.ts`
 * `leaveSource`): an element occurrence or a Multi-Instance body, whose `take` listeners name it (R-18), since that
 * occurrence is gone by the time the token arrives, or by an `asyncAfter` job's anchor that persists it (`released`).
 */
export interface FlowSource {
  readonly activation: Issue;
  readonly role: ActivationRole;
}

/**
 * One flow-node occurrence, from its issue until it ends. `activation` counts the activations of `element` in its
 * process instance under `role`, from 1: a pending issue of the unit that began it (`activate`) until the commit numbers
 * it on its counter in the closure's issue order (`compact`). `incoming` is the flow the token arrived on, `null` for an
 * occurrence no token began.
 *
 * `begun = false` is a subscription's reservation: a boundary, Event Sub-Process start or Event-Based Gateway arm has a
 * published identity from the moment it is armed, but its flow node runs only when the trigger arrives (CIB declares
 * the subscription on the event scope and starts the activity instance on receipt, `BpmnParse:3288-3298`). A
 * reservation keeps nothing alive and never appears in the journal until it begins.
 */
export interface Occurrence {
  readonly id: OccurrenceId;
  readonly element: ElementId;
  readonly scope: ScopeOccurrenceId;
  readonly activation: Issue;
  /**
   * Its order position (DC25): its identity's issue while that is pending (`reserve`, or `beginOccurrence` without a
   * reservation), which the commit numbers on the position counter beside its ordinal (`positionsOf` in
   * `step/commit.ts`), so an occurrence takes one issue only; a begun reservation keeps its reservation's, as it keeps
   * its activation. The cancellation order within a scope occurrence (`clearInside`) reads it.
   */
  readonly position: Issue;
  readonly role: ActivationRole;
  readonly continuation: Continuation;
  readonly incoming: FlowId | null;
  readonly begun: boolean;
  /**
   * The source the token an `asyncAfter` job's anchor leaves by carries (`leaveSource`): the element occurrence or
   * Multi-Instance body whose completion opened the job, persisted across the commit that numbers it; null for every
   * other occurrence.
   */
  readonly released: FlowSource | null;
}

/**
 * A scope occurrence: the process instance (`element = null`), one activation of a Scope element, the root of a called
 * process instance, whose `element` is the Call Activity and `calledInstance` the instance's identifier, a
 * Multi-Instance body or instance, the occurrence holding a compensation handler's restored context, or an Activity's
 * local variables (CIB-EXT-0015), which live as long as the Activity. `occurrence` is the flow-node occurrence it
 * belongs to, `null` for the process root, a Multi-Instance instance and a handler's context. Its parent is its key's
 * (`scopeOccurrenceParent`), so no record can name another.
 */
export interface ScopeOccurrence {
  readonly id: ScopeOccurrenceId;
  readonly element: ElementId | null;
  /**
   * The order position it took when it was entered (`enterScope`, DC25), pending under the entering unit until the
   * commit numbers it; the root's is committed `0`. The idle index (`step/idle.ts`), the cancellation order (`subtree`) and
   * an owner's removal (`removeOccurrence`) read it.
   */
  readonly position: Issue;
  readonly occurrence: OccurrenceId | null;
  readonly calledInstance: InstanceName | null;
  /**
   * Whether it is a frame: its occurrence's local variables and nothing else (`enterInputs` in `feature/work.ts`). It ends
   * with that occurrence, so it is idle while the occurrence waits and no idle check completes it (`idleChecks`).
   */
  readonly frame: boolean;
}

/**
 * Lean's `ScopeMap`, the standing scope occurrences keyed by their structural key (DC21), an AVL tree; the state codec
 * writes its list view (`scopeList`, T75). A reader that orders scope occurrences reads their positions (DC25), never
 * this order.
 */
export type ScopeMap = OrderedMap<ScopeOccurrenceId, ScopeOccurrence>;

/** Lean's `scopeList`: the scope occurrences in key order, outermost first, the form the state codec writes. */
export function scopeList(scopes: ScopeMap): ScopeOccurrence[] {
  return orderedValues(scopes);
}

/** The scope map whose list view is `scopes`, `undefined` when they are not in key order: the state decode. */
export function scopeMapOf(scopes: readonly ScopeOccurrence[]): ScopeMap | undefined {
  return orderedOfSortedChecked(scopes.map((scope) => [scope.id, scope] as const), compareScopeOccurrenceId);
}

/**
 * Lean's `OccurrenceMap`, the issued occurrences keyed by their structural key (DC21), an AVL tree since every issue
 * inserts and every removal erases (DC21's O(log S) write); the state codec writes its list view (`occurrenceList`, T75).
 * One reader takes this order: a clearing journals the occurrences of one scope occurrence cancelled in it
 * (`clearInside`), an order no schedule changes.
 */
export type OccurrenceMap = OrderedMap<OccurrenceId, Occurrence>;

/** Lean's `ScopeOccurrence.parent` over a search's result: the parent of a found record's key, `null` for none. */
export function scopeOccurrenceParent(scope: ScopeOccurrence | null | undefined): ScopeOccurrenceId | null {
  return scope === null || scope === undefined ? null : scopeParent(scope.id);
}

/** Lean's `ScopeMap.insert` under the scope occurrence's own key: it replaces the one there. */
export function insertScope(scopes: ScopeMap, scope: ScopeOccurrence): ScopeMap {
  return orderedInsert(scopes, scope.id, scope, compareScopeOccurrenceId);
}

/** Lean's `OccurrenceMap.insert` under the occurrence's own key: it replaces the one there and keeps key order. */
export function insertOccurrence(occurrences: OccurrenceMap, occurrence: Occurrence): OccurrenceMap {
  return orderedInsert(occurrences, occurrence.id, occurrence, compareOccurrenceId);
}

/** Lean's `occurrenceList`: the occurrences in key order, the form the state codec writes. */
export function occurrenceList(occurrences: OccurrenceMap): Occurrence[] {
  return orderedValues(occurrences);
}

/** The occurrence map whose list view is `occurrences`, `undefined` when they are not in key order: the state decode. */
export function occurrenceMapOf(occurrences: readonly Occurrence[]): OccurrenceMap | undefined {
  return orderedOfSortedChecked(occurrences.map((occurrence) => [occurrence.id, occurrence] as const), compareOccurrenceId);
}

/** The item ordinal map whose list view is `entries`, `undefined` when they are not in key order: the state decode. */
export function itemOrdinalsOf(entries: readonly (readonly [OccurrenceId, number])[]): OrderedMap<OccurrenceId, number> | undefined {
  return orderedOfSortedChecked(entries, compareOccurrenceId);
}

/** A scope or occurrence ordinal map whose list view is `entries`, `undefined` when they are not in key order: the decode. */
export function slotOrdinalsOf(entries: readonly (readonly [ScopeSlot, number])[]): OrderedMap<ScopeSlot, number> | undefined {
  return orderedOfSortedChecked(entries, compareScopeSlot);
}
