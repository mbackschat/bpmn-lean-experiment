/**
 * The join slots a quiescent closure offers again, read off a queue (DC21), transcribed from
 * `Kernel/Step/OfferQueue.lean`. A refused offer reads, of the state, only its scope occurrence's reach entries, resumes
 * and parked arrivals' records and its slot's arrivals, and every writer of the reach entries, the records and the
 * arrivals reports the scope occurrence (`parkedBy`, `reporting`). So `settle` in `step.ts` keeps, beside the run log,
 * the slots that may fire: a slot refused at a quiescent point stays out until a micro-step reports its scope
 * occurrence, or holds resumes there before or after it. The queue orders the slots as
 * Lean's `offerKeys` does, so the first one that fires is `reoffer`'s. Its places under `declarationDepthFirst` carry run
 * positions, so the queue lives beside the log, never in the State (DC4).
 */
import { BranchSchedule, assertNever } from "../il/types.js";
import {
  compareUnitKey, committed, freshIssue, orderedEntries, orderedErase, orderedGet, orderedGetD, orderedInsert, orderedMinKey,
  orderedSize, positionUnit, seedUnit, type OrderedMap, type Result, type ScopeOccurrenceId, type State, type UnitKey,
} from "../state.js";
import { type Ctx, type Hooks } from "../hooks.js";
import {
  compareSlotKey, joinSlots, offerParked, scopeSlots, slotPick, slotPosition, type Reoffered, type SlotKey,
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

/**
 * Lean's `OfferQueue`: the join slots a closure may still have to offer, each at its place (`places`), and its live place
 * by slot (`dirty`), so marking a slot again leaves its old place behind, which a read skips. `all` marks every slot, as
 * at a closure's start.
 */
export type OfferQueue = Readonly<{ places: OrderedMap<OfferPlace, true>; dirty: OrderedMap<SlotKey, OfferPlace>; all: boolean }>;

/** Lean's default `OfferQueue`: every slot marked. */
export const offerQueueAll: OfferQueue = { places: null, dirty: null, all: true };

/** Lean's `OfferQueue.mark`: the queue with the join slot `slot` at its place. */
function mark(ctx: Ctx, log: RunLog, state: State, queue: OfferQueue, slot: SlotKey): OfferQueue {
  const place = offerPlace(ctx, log, state, slot);
  return { ...queue, places: orderedInsert(queue.places, place, true, compareOfferPlace), dirty: orderedInsert(queue.dirty, slot, place, compareSlotKey) };
}

/** Lean's `OfferQueue.seed`: the queue holding every join slot of `state`. */
function seed(ctx: Ctx, log: RunLog, state: State): OfferQueue {
  return joinSlots(state).reduce((queue, slot) => mark(ctx, log, state, queue, slot), { places: null, dirty: null, all: false } as OfferQueue);
}

/**
 * Lean's `OfferQueue.markReported`: the queue once the unit `unit` ran and `log` recorded it, `ctx` the next unit's: every join
 * slot of each scope occurrence it reported (`reporting`, `parkedBy`), and of each holding resumes in `before`, the state
 * it ran from, or in `state`, the state it left, at its place in `state`. The scope occurrences are marked once each,
 * which marks what Lean's fold over them marks.
 */
export function offerQueueMarkReported(
  ctx: Ctx, log: RunLog, unit: UnitKey, before: State, state: State, queue: OfferQueue,
): OfferQueue {
  if (queue.all) return queue;
  const seen = new Set<ScopeOccurrenceId>();
  for (let at = state.reporting; at !== null; at = at.rest) seen.add(at.scope);
  for (const waiting of orderedGetD(state.slots.parkedBy, unit, compareUnitKey, [])) seen.add(waiting.scope);
  for (const [scope] of orderedEntries(before.slots.compensation.resumes)) seen.add(scope);
  for (const [scope] of orderedEntries(state.slots.compensation.resumes)) seen.add(scope);
  const scopes = [...seen];
  return scopes.reduce((into, scope) => scopeSlots(state, scope).reduce((marked, slot) => mark(ctx, log, state, marked, slot), into), queue);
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
 * Lean's `reofferIndexed`: `reoffer` read off the queue `queue` under the run log `log` (DC21), and the queue without the
 * slots it found refused: every slot, seeded first, when the queue marks all.
 */
export function reofferIndexed(hooks: Hooks, ctx: Ctx, log: RunLog, state: State, queue: OfferQueue): readonly [Result<Reoffered | null>, OfferQueue] {
  return sweep(hooks, ctx, state, queue.all ? seed(ctx, log, state) : queue);
}
