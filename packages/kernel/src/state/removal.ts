/**
 * Removing occurrences and the scope contents they own, transcribed from `Kernel/State/Removal.lean`: disarming an
 * occurrence's attached items, clearing a scope,
 * leaving it, cancelling an occurrence, and withdrawing the open items a cancellation will remove. Part of the State
 * layer, above `state.ts`, whose callers import it directly.
 */
import {
  busyUnmark, closeOwnItems, compareOccurrenceId, compareUnitKey, idle, type Issue, keyOf, type OccurrenceId, occurrenceBusy, occurrenceOf,
  type Occurrence, type OpenItem, openItemBusy, scopeOccurrenceParent, type State, orderedErase, orderedFilter, orderedGet, orderedSelect,
  idleReport, issuerUnit, tokensTake, compareScopeOccurrenceId, compareScopeSlot,
} from "../state.js";
import { below, inside, subtree } from "./tree.js";
import { eraseRange } from "./range.js";
import { Terminal } from "./journal.js";
import { featureSlotsClear, featureSlotsKeptAlive, type ScopeOccurrenceId } from "./slots.js";

/** The closure's order of positions (`ctxPositionLe`), which orders the scope occurrences a removal leaves (DC25). */
type PositionLe = (left: Issue, right: Issue) => boolean;

/** Remove the items attached to the occurrence `host`, with the reservations they hold, listed once (`State.disarm`). */
export function disarm(state: State, host: OccurrenceId): State {
  // With nothing attached the state is unchanged, so the occurrences and counters are not filtered at all.
  const items = orderedSelect(state.openItems, (item) => item.attachedTo === host);
  if (items.length === 0) return state;
  const attached = new Set(items.map((item) => item.id.occurrence));
  const closed = items.flatMap(openItemBusy);
  const dropped = new Set(orderedSelect(state.occurrences, (occurrence) => !occurrence.begun && attached.has(occurrence.id))
    .map((occurrence) => occurrence.id));
  return {
    ...state,
    openItems: orderedFilter(state.openItems, (item) => item.attachedTo !== host),
    occurrences: orderedFilter(state.occurrences, (occurrence) => occurrence.begun || !attached.has(occurrence.id)),
    itemOrdinals: orderedFilter(state.itemOrdinals, (_, id) => !dropped.has(id)),
    // The occurrences dropped are unbegun, so they kept nothing busy.
    busyCount: busyUnmark(state.busyCount, closed),
    idled: idleReport(state.idled, issuerUnit(state), closed),
  };
}

/**
 * Erase the ordinal counters of the scope occurrence `parent` (`State.eraseCounters`): one key range, since a slot's key
 * leads with its parent's, anchored at the parent with the empty element.
 */
export function eraseCounters(counters: State["scopeOrdinals"], parent: ScopeOccurrenceId): State["scopeOrdinals"] {
  return eraseRange(counters, { parent, element: "" }, (slot) => slot.parent === parent, compareScopeSlot);
}

/** The journal facts of removing the begun `occurrences`, cancelled. */
function recordCancelled(state: State, occurrences: readonly Occurrence[]): State {
  const begun = occurrences.filter((occurrence) => occurrence.begun);
  const ended = begun.map((occurrence) => [keyOf(state, occurrence), Terminal.Cancelled] as const);
  return {
    ...state,
    draft: { ...state.draft, ended: [...state.draft.ended, ...ended], cancelled: [...state.draft.cancelled, ...begun] },
  };
}

/**
 * Remove every token, item, occurrence, slot entry, variable set and child scope occurrence inside `scope`, with the
 * ordinal counters of the removed scope occurrences and occurrences, keeping `scope` itself and the occurrences `keep`
 * names; its nested scope occurrences are cut as the one key range below `scope` (`eraseRange`, DC21), their variable
 * sets, ordinal counters and the removed occurrences' item counters by key, never by a pass over the map. Each begun
 * occurrence is journalled cancelled, deepest scope first, each level by the order positions of its scope occurrences
 * under `le` (`subtree`), then by the order positions of its occurrences under `le`, which follow their
 * issue ([publication](../../../../docs/kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md)), never their key
 * order; `Hooks.cancelled` tells the owning features afterwards.
 */
export function clearInside(state: State, le: PositionLe, scope: ScopeOccurrenceId, keep: readonly OccurrenceId[] = []): State {
  const inside = subtree(state, le, scope);
  const nested = inside.filter((id) => id !== scope);
  const removed = [...inside].reverse().flatMap((current) =>
    orderedSelect(state.occurrences, (occurrence) => occurrence.scope === current && !keep.includes(occurrence.id))
      .sort((left, right) => le(left.position, right.position) ? (le(right.position, left.position) ? 0 : -1) : 1));
  const journalled = recordCancelled(state, removed);
  const [tokensIn, takenUnits, takenScopes] = tokensTake(journalled.tokensIn, inside);
  const gone = [
    ...takenScopes, ...journalled.batchTokens.filter((token) => inside.includes(token.scope)).map((token) => token.scope),
    ...orderedSelect(journalled.openItems, (item) => inside.includes(item.scope) && !keep.includes(item.id.occurrence)).flatMap(openItemBusy),
    ...orderedSelect(journalled.occurrences, (occurrence) => inside.includes(occurrence.scope) && !keep.includes(occurrence.id))
      .flatMap(occurrenceBusy),
    ...orderedSelect(journalled.scopes, (candidate) => nested.includes(candidate.id)).flatMap((candidate) => scopeOccurrenceParent(candidate) ?? []),
    ...featureSlotsKeptAlive(journalled.slots).filter((scope) => inside.includes(scope)),
  ];
  return {
    ...journalled,
    batchTokens: journalled.batchTokens.filter((token) => !inside.includes(token.scope)),
    queuedTokens: takenUnits.reduce((queued, unit) => orderedErase(queued, unit, compareUnitKey), journalled.queuedTokens),
    tokensIn,
    openItems: orderedFilter(journalled.openItems, (item) => !inside.includes(item.scope) || keep.includes(item.id.occurrence)),
    itemOrdinals: removed.reduce((ordinals, occurrence) => orderedErase(ordinals, occurrence.id, compareOccurrenceId), journalled.itemOrdinals),
    occurrences: orderedFilter(journalled.occurrences, (occurrence) =>
      !inside.includes(occurrence.scope) || keep.includes(occurrence.id)),
    scopes: eraseRange(journalled.scopes, scope, (key) => below(scope, key), compareScopeOccurrenceId),
    scopeOrdinals: nested.reduce(eraseCounters, journalled.scopeOrdinals),
    occurrenceOrdinals: nested.reduce(eraseCounters, journalled.occurrenceOrdinals),
    variables: nested.reduce((variables, within) => orderedErase(variables, within, compareScopeOccurrenceId), journalled.variables),
    slots: featureSlotsClear(journalled.slots, inside, nested),
    busyCount: busyUnmark(journalled.busyCount, gone),
    idled: idleReport(journalled.idled, issuerUnit(journalled), gone),
  };
}

/**
 * Leave `scope`: clear it and remove the occurrence, its variables and the compensation records it retains, so the
 * Activities completed in a Sub-Process left before its own completion are never compensated: compensation is for
 * completed Activities only (BPMN 2.0.2 §13.5.5, "presumed abort"). A called instance's root takes its instance entry
 * with it, which every reader finds only through a standing root (`instanceRoot`), so a completed call retains nothing
 * (DC24, #169).
 */
export function leaveScope(state: State, le: PositionLe, scope: ScopeOccurrenceId): State {
  const cleared = clearInside(state, le, scope);
  const unmarked = orderedSelect(cleared.scopes, (candidate) => candidate.id === scope).flatMap((candidate) => scopeOccurrenceParent(candidate) ?? []);
  return {
    ...cleared,
    scopes: orderedFilter(cleared.scopes, (candidate) => candidate.id !== scope),
    busyCount: busyUnmark(cleared.busyCount, unmarked),
    idled: idleReport(cleared.idled, issuerUnit(cleared), unmarked),
    scopeOrdinals: orderedFilter(cleared.scopeOrdinals, (_, slot) => slot.parent !== scope),
    occurrenceOrdinals: orderedFilter(cleared.occurrenceOrdinals, (_, slot) => slot.parent !== scope),
    variables: orderedErase(cleared.variables, scope, compareScopeOccurrenceId),
    slots: {
      ...cleared.slots,
      compensation: {
        ...cleared.slots.compensation,
        retained: cleared.slots.compensation.retained.filter((record) => record.scope !== scope),
      },
      instances: cleared.slots.instances.filter((instance) => instance.root !== scope),
    },
  };
}

/**
 * Lean's `State.withoutRecord`: the occurrence record `id` and its item counter removed, what `removeOccurrence` removes
 * first. The record whose busy entry goes is found by key, since every record carries its key (KD1), rather than by a
 * second scan of the occurrences: that scan cost the host's start 24 ms of about 2 s (K13c profile, 2026-11-29).
 */
export function withoutRecord(state: State, id: OccurrenceId): State {
  const record = orderedGet(state.occurrences, id, compareOccurrenceId) ?? null;
  return {
    ...state,
    occurrences: orderedFilter(state.occurrences, (occurrence) => occurrence.id !== id),
    itemOrdinals: orderedErase(state.itemOrdinals, id, compareOccurrenceId),
    busyCount: record === null ? state.busyCount : busyUnmark(state.busyCount, occurrenceBusy(record)),
    idled: record === null ? state.idled : idleReport(state.idled, issuerUnit(state), occurrenceBusy(record)),
  };
}

/**
 * Remove the occurrence record `id` and the scope occurrences it owns, if any, in the order of their positions under
 * `le`. The record goes first, so that leaving a scope does not cancel the occurrence that owns it.
 */
export function removeOccurrence(state: State, le: PositionLe, id: OccurrenceId): State {
  const removed = withoutRecord(state, id);
  return orderedSelect(removed.scopes, (scope) => scope.occurrence === id)
    .sort((left, right) => le(left.position, right.position) ? (le(right.position, left.position) ? 0 : -1) : 1)
    .reduce((current, scope) => leaveScope(current, le, scope.id), removed);
}

/**
 * Cancel the occurrence `id` wherever it stands: its items and subscriptions go, the scope occurrence it owns is left,
 * and it is journalled cancelled.
 */
export function cancelOccurrence(state: State, le: PositionLe, id: OccurrenceId): State {
  const occurrence = occurrenceOf(state, id);
  if (occurrence === null) return state;
  return recordCancelled(removeOccurrence(withdrawOccurrence(state, id), le, id), [occurrence]);
}

/** Close the open items inside `scope`, its own included; the occurrences they reserved go when the scope is cleared. */
export function withdrawInside(state: State, scope: ScopeOccurrenceId): State {
  const within = inside(state, scope);
  const closed = orderedSelect(state.openItems, (item) => within.includes(item.scope)).flatMap(openItemBusy);
  return {
    ...state,
    openItems: orderedFilter(state.openItems, (item) => !within.includes(item.scope)),
    busyCount: busyUnmark(state.busyCount, closed),
    idled: idleReport(state.idled, issuerUnit(state), closed),
  };
}

/**
 * Close the open items `cancelOccurrence` removes with the occurrence `id`: its own, those attached to it with their
 * reservations, and those inside the scope occurrences it owns. A firing that interrupts withdraws them at once, while
 * the cancellation itself is still queued, so that no firing queued before it finds them open.
 */
export function withdrawOccurrence(state: State, id: OccurrenceId): State {
  const closed = disarm(closeOwnItems(state, id), id);
  return orderedSelect(closed.scopes, (scope) => scope.occurrence === id).reduce((current, scope) => withdrawInside(current, scope.id), closed);
}

/**
 * Whether `scope` would be idle once the occurrence `id`, its items, what is attached to it and the scope occurrence it
 * owns were gone: nothing else remains there.
 */
export function idleWithout(state: State, le: PositionLe, scope: ScopeOccurrenceId, id: OccurrenceId): boolean {
  return idle(removeOccurrence(disarm(closeOwnItems(state, id), id), le, id), scope);
}
