/**
 * The join slots a quiescent closure offers again, read off a queue (DC21), transcribed from
 * `Kernel/Step/OfferQueue.lean`. A refused offer reads, of the state, only its scope occurrence's reach entries, resumes
 * and parked arrivals' records and its slot's arrivals, and every writer of the reach entries, the records and the
 * arrivals reports the scope occurrence (`parkedBy`, `reporting`). So `settle` in `step.ts` keeps, beside the run log,
 * the slots that may fire: a slot refused at a quiescent point stays out until a micro-step reports its scope
 * occurrence, or holds resumes there before or after it, which the next read marks. The queue orders the slots as
 * Lean's `offerKeys` does, so the first one that fires is `reoffer`'s. Its places under `declarationDepthFirst` carry run
 * positions, so the queue lives beside the log, never in the State (DC4).
 */
import { BranchSchedule, assertNever } from "../il/types.js";
import {
  compareScopeOccurrenceId, compareUnitKey, committed, freshIssue, orderedEntries, orderedErase, orderedGet, orderedGetD, orderedInsert, orderedMinKey,
  orderedSize, positionUnit, type ReportList, seedUnit, type OrderedMap, type Result, type ScopeOccurrenceId, type State, type UnitKey,
} from "../state.js";
import { type Ctx, type Hooks } from "../hooks.js";
import {
  compareSlotKey, offerParked, scopeSlots, slotPick, slotPosition, type Reoffered, type SlotKey,
} from "./offer.js";
import { orderKey, type RunLog } from "./order.js";

/**
 * Lean's `OfferPlace`: a join slot's place in the order Lean's `offerKeys` offers slots in: under `orderInvariant` the
 * slot, in key order; under `declarationDepthFirst` its order position (`slotPosition`) as `issueNotAfter` orders it
 * under the run log (a committed ordinal, tag 1, before a fresh issue, tag 2, ranked by its unit's run position, then the
 * unit, then its index), then the slot.
 */
type OfferPlace = Readonly<{ tag: number; rank: number; unit: UnitKey; number: number; slot: SlotKey }>;

/** Lean's `offerOrder`: tag, rank, unit, number, then the slot. */
function compareOfferPlace(left: OfferPlace, right: OfferPlace): number {
  return left.tag - right.tag || left.rank - right.rank || compareUnitKey(left.unit, right.unit) || left.number - right.number ||
    compareSlotKey(left.slot, right.slot);
}

/** Lean's `offerPlace`: the place of the join slot `slot` under the run log `log`. */
function offerPlace(ctx: Ctx, log: RunLog, state: State, slot: SlotKey): OfferPlace {
  const schedule = ctx.program.options.branchSchedule;
  switch (schedule) {
    case BranchSchedule.OrderInvariant:
      return { tag: 0, rank: 0, unit: seedUnit, number: 0, slot };
    case BranchSchedule.DeclarationDepthFirst: {
      const position = slotPosition(ctx, state, slot);
      const fresh = freshIssue(position);
      if (fresh === null) return { tag: 1, rank: 0, unit: seedUnit, number: position as number, slot };
      const unit = positionUnit(state.issued, position);
      return { tag: 2, rank: orderKey(log, unit, 0)[0], unit, number: fresh.index, slot };
    }
  }
  return assertNever(schedule);
}

/** Lean's `OfferQueue.pending` as lists of scope occurrences, so a micro-step's reach reports join it as one cons. */
type Pending = Readonly<{ scopes: ReportList; rest: Pending }> | null;

/**
 * Lean's `OfferQueue`: the join slots a closure may still have to offer, each at its place (`places`), and its live place
 * by slot (`dirty`), so marking a slot again leaves its old place behind, which a read skips; and the scope occurrences
 * whose join slots the next read marks first (`pending`), so a micro-step places no slot.
 */
export type OfferQueue = Readonly<{ places: OrderedMap<OfferPlace, true>; dirty: OrderedMap<SlotKey, OfferPlace>; pending: Pending }>;

/** Lean's `{ pending := scopes }`: the queue that marks the join slots of `scopes` at its first read. */
export function offerQueuePending(scopes: ReportList): OfferQueue {
  return { places: null, dirty: null, pending: scopes === null ? null : { scopes, rest: null } };
}

/** Lean's `OfferQueue.mark`: the queue with the join slot `slot` at its place. */
function mark(ctx: Ctx, log: RunLog, state: State, queue: OfferQueue, slot: SlotKey): OfferQueue {
  const place = offerPlace(ctx, log, state, slot);
  return { ...queue, places: orderedInsert(queue.places, place, true, compareOfferPlace), dirty: orderedInsert(queue.dirty, slot, place, compareSlotKey) };
}

/**
 * Lean's `OfferQueue.markReported`: the queue once the unit `unit` ran from `before` to `state`, with pending each scope
 * occurrence it reported (`reporting`, `parkedBy`) and each holding resumes before or after it, unless `state` parks
 * nothing. Lean appends them before the pending ones; the read marks them as a set, so they join in any order. The unit
 * runs once in its closure, so its parked arrivals are new to `state` when the parking map changed.
 */
export function offerQueueMarkReported(unit: UnitKey, before: State, state: State, queue: OfferQueue): OfferQueue {
  if (state.slots.parked === null) return queue;
  let scopes: ReportList = null;
  if (state.slots.parkedBy !== before.slots.parkedBy) {
    for (const waiting of orderedGetD(state.slots.parkedBy, unit, compareUnitKey, [])) scopes = { scope: waiting.scope, rest: scopes };
  }
  if (before.slots.compensation.resumes !== null) {
    for (const [scope] of orderedEntries(before.slots.compensation.resumes)) scopes = { scope, rest: scopes };
  }
  if (state.slots.compensation.resumes !== null) {
    for (const [scope] of orderedEntries(state.slots.compensation.resumes)) scopes = { scope, rest: scopes };
  }
  let pending = queue.pending;
  if (scopes !== null) pending = { scopes, rest: pending };
  if (state.reporting !== null) pending = { scopes: state.reporting, rest: pending };
  return pending === queue.pending ? queue : { ...queue, pending };
}

/**
 * Lean's `OfferQueue.markPending`: the queue with every join slot of each pending scope occurrence at its place in
 * `state`, and none pending. A scope occurrence reported more than once is marked at its first visit only (`seen`, the
 * ordered set Lean's fold carries): within one read the state is fixed, so marking it again would change no place.
 */
function markPending(ctx: Ctx, log: RunLog, state: State, queue: OfferQueue): OfferQueue {
  let seen: OrderedMap<ScopeOccurrenceId, true> = null;
  let marked: OfferQueue = { ...queue, pending: null };
  for (let list = queue.pending; list !== null; list = list.rest) {
    for (let at = list.scopes; at !== null; at = at.rest) {
      if (orderedGet(seen, at.scope, compareScopeOccurrenceId) !== undefined) continue;
      for (const slot of scopeSlots(state, at.scope)) marked = mark(ctx, log, state, marked, slot);
      seen = orderedInsert(seen, at.scope, true, compareScopeOccurrenceId);
    }
  }
  return marked;
}

/**
 * Lean's `OfferQueue.sweep`: `reoffer` over the queue's live places, the least first: a slot that is refused, or holds no
 * arrival, leaves the queue; the first that fires, or fails, ends the read and keeps its place. Bounded by the queue's
 * size.
 */
function sweep(hooks: Hooks, ctx: Ctx, state: State, start: OfferQueue): readonly [Result<Reoffered | null>, OfferQueue] {
  let queue = start;
  for (let fuel = orderedSize(start.places); fuel > 0; fuel -= 1) {
    const place = orderedMinKey(queue.places);
    if (place === undefined) break;
    const rest: OfferQueue = { ...queue, places: orderedErase(queue.places, place, compareOfferPlace) };
    const live = orderedGet(queue.dirty, place.slot, compareSlotKey);
    if (live === undefined || compareOfferPlace(live, place) !== 0) {
      queue = rest;
      continue;
    }
    const dropped: OfferQueue = { ...rest, dirty: orderedErase(rest.dirty, place.slot, compareSlotKey) };
    const offer = slotPick(ctx, state, place.slot);
    if (offer !== null) {
      const found = offerParked(hooks, ctx, state, offer, [offer]);
      if (!found.ok || found.value !== null) return [found, queue];
    }
    queue = dropped;
  }
  return [committed(null), queue];
}

/**
 * Lean's `reofferIndexed`: `reoffer` read off the queue `queue` under the run log `log` (DC21), its pending scope
 * occurrences' join slots marked first, and the queue without the slots it found refused.
 */
export function reofferIndexed(hooks: Hooks, ctx: Ctx, log: RunLog, state: State, queue: OfferQueue): readonly [Result<Reoffered | null>, OfferQueue] {
  return sweep(hooks, ctx, state, queue.pending === null ? queue : markPending(ctx, log, state, queue));
}
