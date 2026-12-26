/**
 * Removing occurrences and the scope contents they own, transcribed from `Kernel/State/Removal.lean`: disarming an
 * occurrence's attached items, clearing a scope,
 * leaving it, cancelling an occurrence, and withdrawing the open items a cancellation will remove. Part of the State
 * layer, above `state.ts`, whose callers import it directly.
 */
import {
  orderedFilter, busyUnmark, compareItemKey, compareOccurrenceId, compareUnitKey, idle, type Issue, type ItemKey, ItemRole, keyOf, type OccurrenceId, occurrenceBusy,
  occurrenceOf, type Occurrence, type OpenItem, openItemAttachedTo, openItemBusy, ownedBy, refsErase, scopeOf, scopeOccurrenceParent, type State, orderedErase, orderedGet, orderedHas, localScope,
  idleReport, issuerUnit, tokensTake, compareScopeOccurrenceId, compareScopeSlot, reachUnmark, openItemReach, scopeReach, tokenReach,
  parkedReach, heldReach, type ReachEntry, type UnitKey, compareInstanceName, reachReported, occurrenceIdScope, calledRoot,
  activate, ActivationRole, type DecidedCatch, instanceOf, openKindView, ResumeTag, signal, SignalTag, type Draft, type RemovedFrame,
} from "../state.js";
import { compareStrings, type ElementId } from "../il/types.js";
import { calledNames, countUnmark, itemByElement, itemIndexesCut, itemsIn, leftRecord, ownersDrop } from "./busy.js";
import { below, clearedItems, clearedOccurrences, heldWithin, insideHas, itemsInside, occurrencesWithin, parkedWithin, scopesBelow, subtree } from "./tree.js";
import { eraseRange, rangeValues } from "./range.js";
import { Terminal } from "./journal.js";
import { compensationsDropReach, compensationsDropRetainedIn, featureSlotsClear, parkedReport, type Held, type ScopeOccurrenceId } from "./slots.js";

/** The closure's order of positions (`ctxPositionLe`), which orders the scope occurrences a removal leaves (DC25). */
type PositionLe = (left: Issue, right: Issue) => boolean;

/** Lean's `State.attachedItems`: the open items attached to `host`, in key order, read off the attachment index (DC21). */
export function attachedItems(state: State, host: OccurrenceId): OpenItem[] {
  return itemsIn(state.attached, state.openItems, openItemAttachedTo, host, compareOccurrenceId);
}

/**
 * Lean's `State.standingJobs`: the jobs of `element` standing in the scope occurrence `scope`, in key order, read off the
 * element index (DC21): those that hang on no occurrence, as a boundary's or a delivery's job does.
 */
export function standingJobs(state: State, element: ElementId, scope: ScopeOccurrenceId): OpenItem[] {
  return itemsIn(state.elements, state.openItems, itemByElement, element, compareStrings)
    .filter((item) => item.scope === scope && openKindView(item.kind).job !== null && openItemAttachedTo(item) === null);
}

/**
 * Remove the items waiting for the occurrence `id`: one key range, since an item key leads with its occurrence's
 * (`compareItemKey`), anchored at the occurrence alone, as the order inside it is oriented, and cut by key (DC21).
 */
export function closeOwnItems(state: State, id: OccurrenceId): State {
  const anchor: ItemKey = { occurrence: id, role: ItemRole.Wait, ordinal: 0 };
  const own = rangeValues(state.openItems, anchor, (key) => key.occurrence === id, compareItemKey);
  const closed = own.flatMap(openItemBusy);
  return {
    ...state,
    openItems: eraseRange(state.openItems, anchor, (key) => key.occurrence === id, compareItemKey),
    ...itemIndexesCut(state, own),
    busyCount: busyUnmark(state.busyCount, closed),
    reachIn: reachUnmark(state.reachIn, own.flatMap(openItemReach)),
    reporting: reachReported(state, () => own.flatMap(openItemReach).map(([at]) => at)),
    idled: idleReport(state.idled, issuerUnit(state), closed),
  };
}

/**
 * Remove the items attached to the occurrence `host`, with the reservations they hold (`State.disarm`): the items are
 * read off the attachment index (`attachedItems`, DC21) and the reservations looked up by their keys, each cut by key,
 * never by a pass over the open items or the occurrences.
 */
export function disarm(state: State, host: OccurrenceId): State {
  const items = attachedItems(state, host);
  // With nothing attached the state is unchanged.
  if (items.length === 0) return state;
  const closed = items.flatMap(openItemBusy);
  const dropped = items.flatMap((item) => {
    const occurrence = orderedGet(state.occurrences, item.id.occurrence, compareOccurrenceId);
    return occurrence !== undefined && !occurrence.begun ? [item.id.occurrence] : [];
  });
  return {
    ...state,
    openItems: items.reduce((open, item) => orderedErase(open, item.id, compareItemKey), state.openItems),
    ...itemIndexesCut(state, items),
    occurrences: dropped.reduce((occurrences, id) => orderedErase(occurrences, id, compareOccurrenceId), state.occurrences),
    refs: dropped.reduce((refs, id) => refsErase(state, refs, id), state.refs),
    itemOrdinals: dropped.reduce((ordinals, id) => orderedErase(ordinals, id, compareOccurrenceId), state.itemOrdinals),
    // The occurrences dropped are unbegun, so they kept nothing busy.
    busyCount: busyUnmark(state.busyCount, closed),
    reachIn: reachUnmark(state.reachIn, items.flatMap(openItemReach)),
    reporting: reachReported(state, () => items.flatMap(openItemReach).map(([at]) => at), dropped),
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

/** The scope occurrences `ids` that stand, each with its variables, as a removal takes them (`Draft.frames`). */
export function framesOf(state: State, ids: readonly ScopeOccurrenceId[]): RemovedFrame[] {
  return ids.flatMap((id) => {
    const entry = scopeOf(state, id);
    return entry === null ? [] : [{ entry, variables: orderedGet(state.variables, id, compareScopeOccurrenceId) ?? null }];
  });
}

/**
 * Lean's `State.rewriteFrames`: the removed frames (`Draft.frames`), each one `chain` holds a copy of, by its scope
 * occurrence, replaced by that copy: what a cancelled occurrence's listeners wrote into the frames its removal took.
 */
export function rewriteFrames(state: State, chain: readonly RemovedFrame[]): State {
  if (chain.length === 0) return state;
  const frames = (state.draft.frames ?? []).map((frame) => chain.find((copy) => copy.entry.id === frame.entry.id) ?? frame);
  return { ...state, draft: { ...state.draft, frames } };
}

/** `draft` with `frames` added after the frames it holds (`Draft.frames`, absent when empty). */
function withFrames(draft: Draft, frames: readonly RemovedFrame[]): Draft {
  return frames.length === 0 ? draft : { ...draft, frames: [...(draft.frames ?? []), ...frames] };
}

/**
 * The journal facts of removing the begun `occurrences`, cancelled, and those whose end listeners did not raise
 * (`marks`, `State.endRaised` before the removal), for their cancellation's listeners.
 */
function recordCancelled(state: State, marks: State["endRaised"], occurrences: readonly Occurrence[]): State {
  const begun = occurrences.filter((occurrence) => occurrence.begun);
  const ended = begun.map((occurrence) => [keyOf(state, occurrence), Terminal.Cancelled] as const);
  const notified = begun.filter((occurrence) => !orderedHas(marks, occurrence.id, compareOccurrenceId));
  return {
    ...state,
    draft: { ...state.draft, ended: [...state.draft.ended, ...ended], cancelled: [...state.draft.cancelled, ...notified] },
  };
}

/**
 * Lean's `clearedReach`: the positions `clearInside` removes inside `scope`: the queued tokens under `taken` and the
 * running batch's inside, the open items `items` it closes, the nested scope occurrences, and the arrivals parked and the
 * occurrences held inside; the compensation runs' resumes go with the runs. Whether a scope occurrence lies inside is one
 * lookup (`insideHas`), and the parked arrivals and the held occurrences are read as the key range within `scope`
 * (`parkedWithin`, `heldWithin`), so no pass tests an entry against the subtree's list (DC21).
 */
function clearedReach(state: State, scope: ScopeOccurrenceId, items: readonly OpenItem[], taken: readonly UnitKey[]): ReachEntry[] {
  return [
    ...taken.flatMap((unit) => { const token = orderedGet(state.queuedTokens, unit, compareUnitKey); return token === undefined ? [] : tokenReach(token); }),
    ...state.batchTokens.filter((token) => insideHas(state, scope, token.scope)).flatMap(tokenReach), ...items.flatMap(openItemReach),
    ...scopesBelow(state, scope).filter((candidate) => candidate.id !== scope && insideHas(state, scope, candidate.id)).flatMap(scopeReach),
    ...parkedWithin(state, scope).filter((waiting) => insideHas(state, scope, waiting.scope)).flatMap(parkedReach),
    ...heldWithin(state, scope).filter((held) => insideHas(state, scope, held.scope)).flatMap(heldReach),
  ];
}

/**
 * Remove every token, item, occurrence, slot entry, variable set and child scope occurrence inside `scope`, with the
 * ordinal counters of the removed scope occurrences and occurrences, keeping `scope` itself and the occurrences `keep`
 * names; its nested scope occurrences are cut as the one key range below `scope` (`eraseRange`, DC21) and dropped from
 * under their owners, and the occurrences and items it removes are read as key ranges (`clearedOccurrences`,
 * `clearedItems`) and cut by key, with their variable sets, ordinal counters and item counters, never by a pass over
 * the map. Whether an entry lies inside is one lookup (`insideHas`), never a test against the subtree's list, and the
 * parked arrivals it releases are the key range within `scope` (`parkedWithin`), reported under the issuer. Each begun
 * occurrence is journalled cancelled in the order `clearedOccurrences` lists them; `Hooks.cancelled` tells the owning
 * features afterwards.
 */
export function clearInside(state: State, le: PositionLe, scope: ScopeOccurrenceId, keep: readonly OccurrenceId[] = []): State {
  const inside = subtree(state, le, scope);
  const nested = inside.filter((id) => id !== scope);
  const removed = clearedOccurrences(state, le, scope, keep);
  const items = clearedItems(state, scope, keep);
  const journalled = recordCancelled(state, state.endRaised, removed);
  const [tokensIn, takenUnits, takenScopes] = tokensTake(journalled.tokensIn, inside);
  const belowScope = scopesBelow(state, scope);
  // Lean's `calledBelow`: the instances the key range below `scope` calls, which is the nested scope occurrences.
  const called = calledNames(belowScope);
  const gone = [
    ...takenScopes, ...journalled.batchTokens.filter((token) => insideHas(state, scope, token.scope)).map((token) => token.scope),
    ...items.flatMap(openItemBusy),
    ...occurrencesWithin(state, scope).filter((occurrence) => insideHas(state, scope, occurrence.scope) && !keep.includes(occurrence.id))
      .flatMap(occurrenceBusy),
    ...belowScope.filter((candidate) => candidate.id !== scope && insideHas(state, scope, candidate.id))
      .flatMap((candidate) => scopeOccurrenceParent(candidate) ?? []),
    ...[...parkedWithin(state, scope).map((waiting) => waiting.scope), ...heldWithin(state, scope).map((held) => held.scope)]
      .filter((within) => insideHas(state, scope, within)),
  ];
  return {
    ...journalled,
    batchTokens: journalled.batchTokens.filter((token) => !insideHas(state, scope, token.scope)),
    queuedTokens: takenUnits.reduce((queued, unit) => orderedErase(queued, unit, compareUnitKey), journalled.queuedTokens),
    tokensIn,
    openItems: items.reduce((open, item) => orderedErase(open, item.id, compareItemKey), journalled.openItems),
    ...itemIndexesCut(journalled, items),
    itemOrdinals: removed.reduce((ordinals, occurrence) => orderedErase(ordinals, occurrence.id, compareOccurrenceId), journalled.itemOrdinals),
    occurrences: removed.reduce((occurrences, occurrence) => orderedErase(occurrences, occurrence.id, compareOccurrenceId), journalled.occurrences),
    refs: removed.reduce((refs, occurrence) => refsErase(state, refs, occurrence.id), journalled.refs),
    scopes: eraseRange(journalled.scopes, scope, (key) => below(scope, key), compareScopeOccurrenceId),
    owners: belowScope.reduce((index, entry) => ownersDrop(index, entry.id, entry.occurrence), journalled.owners),
    scopeOrdinals: nested.reduce(eraseCounters, journalled.scopeOrdinals),
    occurrenceOrdinals: nested.reduce(eraseCounters, journalled.occurrenceOrdinals),
    variables: nested.reduce((variables, within) => orderedErase(variables, within, compareScopeOccurrenceId), journalled.variables),
    interrupted: nested.reduce((interrupted, within) => orderedErase(interrupted, within, compareScopeOccurrenceId), journalled.interrupted),
    endRaised: removed.reduce((marks, occurrence) => orderedErase(marks, occurrence.id, compareOccurrenceId), journalled.endRaised),
    draft: withFrames(journalled.draft, framesOf(state, nested)),
    slots: {
      ...featureSlotsClear(journalled.slots, (body) => scopeOf(state, body)?.occurrence ?? null, inside, nested),
      parkedBy: parkedReport(journalled.slots.parkedBy, issuerUnit(journalled),
        parkedWithin(state, scope).filter((waiting) => insideHas(state, scope, waiting.scope))),
    },
    busyCount: busyUnmark(journalled.busyCount, gone),
    reachIn: reachUnmark(journalled.reachIn, clearedReach(state, scope, items, takenUnits)),
    reporting: reachReported(journalled, () => [...clearedReach(state, scope, items, takenUnits).map(([at]) => at),
      ...compensationsDropReach(state.slots.compensation, inside)], removed.map((occurrence) => occurrence.id)),
    calledIn: countUnmark(journalled.calledIn, called, compareInstanceName),
    leftInstances: leftRecord(journalled.leftInstances, called),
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
  const entry = orderedGet(cleared.scopes, scope, compareScopeOccurrenceId);
  const parent = scopeOccurrenceParent(entry);
  const unmarked = parent === null ? [] : [parent];
  const left = calledNames([entry]);
  return {
    ...cleared,
    scopes: orderedErase(cleared.scopes, scope, compareScopeOccurrenceId),
    owners: ownersDrop(cleared.owners, scope, entry?.occurrence ?? null),
    busyCount: busyUnmark(cleared.busyCount, unmarked),
    reachIn: reachUnmark(cleared.reachIn, scopeReach(entry)),
    reporting: reachReported(cleared, () => scopeReach(entry).map(([at]) => at)),
    idled: idleReport(cleared.idled, issuerUnit(cleared), unmarked),
    calledIn: countUnmark(cleared.calledIn, left, compareInstanceName),
    leftInstances: leftRecord(cleared.leftInstances, left),
    scopeOrdinals: eraseCounters(cleared.scopeOrdinals, scope),
    occurrenceOrdinals: eraseCounters(cleared.occurrenceOrdinals, scope),
    variables: orderedErase(cleared.variables, scope, compareScopeOccurrenceId),
    interrupted: orderedErase(cleared.interrupted, scope, compareScopeOccurrenceId),
    draft: withFrames(cleared.draft, framesOf(cleared, [scope])),
    slots: {
      ...cleared.slots,
      compensation: compensationsDropRetainedIn(cleared.slots.compensation, [scope]),
      instances: orderedErase(cleared.slots.instances, scope, compareScopeOccurrenceId),
    },
  };
}

/**
 * Whether an interrupting Event Sub-Process ended the work of the Sub-Process `occurrence` is (`State.interrupted`). A
 * called instance's root is never read for the Call that began it (`localScope`).
 */
export function interruptedIn(state: State, occurrence: OccurrenceId): boolean {
  const scope = localScope(state, occurrence);
  return scope !== null && orderedHas(state.interrupted, scope, compareScopeOccurrenceId);
}

/**
 * Lean's `State.withoutRecord`: the occurrence record `id` and its item counter removed, each by key, what
 * `removeOccurrence` removes first. The record whose busy entry goes is found by key, since every record carries its key (KD1), rather than by a
 * second scan of the occurrences: that scan cost the host's start 24 ms of about 2 s (K13c profile, 2026-11-29).
 */
export function withoutRecord(state: State, id: OccurrenceId): State {
  const record = orderedGet(state.occurrences, id, compareOccurrenceId) ?? null;
  return {
    ...state,
    occurrences: orderedErase(state.occurrences, id, compareOccurrenceId),
    refs: refsErase(state, state.refs, id),
    itemOrdinals: orderedErase(state.itemOrdinals, id, compareOccurrenceId),
    endRaised: orderedErase(state.endRaised, id, compareOccurrenceId),
    // Reported whether or not an arrival is parked, as Lean's does, so it commutes with leaving up to order.
    reporting: { scope: occurrenceIdScope(id), rest: state.reporting },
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
  return ownedBy(removed, id)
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
  return recordCancelled(removeOccurrence(withdrawOccurrence(state, id), le, id), state.endRaised, [occurrence]);
}

/**
 * Close the open items inside `scope`, its own included, read as the key range within it (`itemsWithin`) and cut by key;
 * the occurrences they reserved go when the scope is cleared.
 */
export function withdrawInside(state: State, scope: ScopeOccurrenceId): State {
  const items = itemsInside(state, scope);
  const closed = items.flatMap(openItemBusy);
  return {
    ...state,
    openItems: items.reduce((open, item) => orderedErase(open, item.id, compareItemKey), state.openItems),
    ...itemIndexesCut(state, items),
    busyCount: busyUnmark(state.busyCount, closed),
    reachIn: reachUnmark(state.reachIn, items.flatMap(openItemReach)),
    reporting: reachReported(state, () => items.flatMap(openItemReach).map(([at]) => at)),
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
  return ownedBy(closed, id).reduce((current, scope) => withdrawInside(current, scope.id), closed);
}

/** Lean's `State.heldInside`: the held occurrences inside `scope`, its own included, read by key range (`heldWithin`). */
export function heldInside(state: State, scope: ScopeOccurrenceId): Held[] {
  return heldWithin(state, scope).filter((held) => insideHas(state, scope, held.scope));
}

/** Lean's `State.dropHeld`: drop the held entries `gone`, each cut by key; the occurrences stay. */
function dropHeld(state: State, gone: readonly Held[]): State {
  const scopes = gone.map((held) => held.scope);
  return {
    ...state,
    slots: { ...state.slots, held: gone.reduce((held, entry) => orderedErase(held, entry.occurrence, compareOccurrenceId), state.slots.held) },
    busyCount: busyUnmark(state.busyCount, scopes),
    reachIn: reachUnmark(state.reachIn, gone.flatMap(heldReach)),
    reporting: reachReported(state, () => gone.flatMap(heldReach).map(([at]) => at)),
    idled: idleReport(state.idled, issuerUnit(state), scopes),
  };
}

/**
 * Lean's `State.withdrawHeld`: drop the held entries inside `scope`; the occurrences stay until the scope is cleared. An
 * interruption withdraws them beside the items, so no release queued before its removal finds them held.
 */
export function withdrawHeld(state: State, scope: ScopeOccurrenceId): State {
  return dropHeld(state, heldInside(state, scope));
}

/** Lean's `State.takeHeld`: drop the held entry of the occurrence `id`, if any, which its release activates or holds again. */
export function takeHeld(state: State, id: OccurrenceId): State {
  const held = orderedGet(state.slots.held, id, compareOccurrenceId);
  return dropHeld(state, held === undefined ? [] : [held]);
}

/** Lean's `State.withdrawHeldOf`: the held entries inside the scope occurrences the occurrence `id` owns, withdrawn. */
export function withdrawHeldOf(state: State, id: OccurrenceId): State {
  return ownedBy(state, id).reduce((current, scope) => withdrawHeld(current, scope.id), state);
}

/**
 * Whether `scope` would be idle once the occurrence `id`, its items, what is attached to it and the scope occurrence it
 * owns were gone: nothing else remains there.
 */
export function idleWithout(state: State, le: PositionLe, scope: ScopeOccurrenceId, id: OccurrenceId): boolean {
  return idle(removeOccurrence(disarm(closeOwnItems(state, id), id), le, id), scope);
}

/**
 * Lean's `State.failExit`: an Error exit (R-22) leaves `level`, owned by `owner`, with a compensation of its retained
 * records. Its owner is disarmed and its interior cleared, and the run is queued on a fresh trigger of the owner's Error
 * exit counter, resuming by re-raising the Error from the owner toward the catch its throw decided, with no leave of its
 * own: the owner stands until the re-raise's catch removes it.
 */
export function failExit(state: State, le: PositionLe, level: ScopeOccurrenceId, owner: Occurrence, code: string,
  message: string | null, decided: DecidedCatch): State {
  const cleared = clearInside(disarm(state, owner.id), le, level);
  const inst = instanceOf(cleared, owner.scope);
  const [issued, activation] = activate(cleared, inst, owner.element, ActivationRole.ErrorExit);
  return signal(issued, {
    tag: SignalTag.Compensate,
    scope: level,
    activity: null,
    trigger: { processInstanceId: inst, element: owner.element, activation, role: ActivationRole.ErrorExit },
    leave: null,
    resume: { tag: ResumeTag.Raise, code, message, decided },
  });
}

/**
 * Lean's `State.withdrawHost`: withdraw the boundaries of the Sub-Process whose scope occurrence `scope` an interrupting
 * Event Sub-Process start interrupts by disarming the items attached to the occurrence owning `scope` (BPMN 2.0.2
 * §13.5.4 with §10.5.6; CIB-INT-0044). Nothing at the process root or at a called instance's root, whose Call keeps its
 * boundaries; a Multi-Instance instance holds no attached item.
 */
export function withdrawHost(state: State, scope: ScopeOccurrenceId): State {
  if (calledRoot(state, scope)) return state;
  const host = scopeOf(state, scope)?.occurrence ?? null;
  return host === null ? state : disarm(state, host);
}
