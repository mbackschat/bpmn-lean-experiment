/**
 * The parked joins a quiescent closure offers again, transcribed from `Kernel/Step/Offer.lean`: which parked join
 * `settle` in `step.ts` fires once no signal, token or idle scope occurrence is left (`reoffer`): the order it offers the
 * parked arrivals' joins in, the arrival it offers each join slot, and the unit key the offer runs as. Under
 * `BranchSchedule.orderInvariant` every join fires here as its slot's own unit (DC16), so each choice reads the join slot
 * and order positions, never the parking order; under `declarationDepthFirst` a Parallel join fires in place and the
 * offers keep parking order, read as order positions (DC14).
 */
import {
  BranchSchedule, assertNever, compareStrings, elementGateway, mergeSort, programElement, programTarget, type ElementId,
} from "../il/types.js";
import {
  SemanticCause, committed, compareOccurrenceId, compareScopeOccurrenceId, issuerFor, keyedGet, occurrenceIdParts, occurrenceOf,
  offersOccurrence, offerUnit,
  orderedCount, parkedLeastBy, parkedList, semanticFailure, type Issue, type OccurrenceId, type Parked, type Result,
  type ScopeOccurrenceId, type State, type UnitKey,
} from "../state.js";
import { ctxPositionLe, type Ctx, type Hooks } from "../hooks.js";

export type Reoffered = Readonly<{ gateway: ElementId; scope: ScopeOccurrenceId; occurrence: OccurrenceId; unit: UnitKey; state: State }>;

/**
 * Lean's `offerRound`: how many times the closure already offered the parked occurrence `occurrence` (`offerUnit`): the
 * offer units among its transitions, a count, which reads no order.
 */
export function offerRound(state: State, occurrence: OccurrenceId): number {
  return orderedCount(state.transitions, (unit) => offersOccurrence(state.issued, occurrence, unit));
}

/**
 * Lean's `slotOffer`: the arrival a join slot is offered among `slot`, the arrivals parked on one join in one scope
 * occurrence: the one of greatest order position, so the offer, and the unit it runs as, are the slot's whatever order the
 * closure parked them in (DC16); under `declarationDepthFirst`, whose order positions are the run order, the latest
 * parked (DC14).
 */
function slotOffer(ctx: Ctx, state: State, slot: readonly Parked[]): Parked | null {
  const le = ctxPositionLe(ctx, state);
  return parkedLeastBy((left, right) => le(right, left), slot);
}

/**
 * Lean's `offerParked`: the offer of the join slot of the parked arrival `waiting`, whose arrivals `slot` holds
 * (`reoffer`), when no slot offered before it fired: its join is offered the arrival `slotOffer` picks among the arrivals
 * of `slot` parked on that join in that scope occurrence, under the offer's unit, and fires when the offer queues a signal,
 * `null` when it does not; a parked flow leading to no gateway is an invariant failure.
 */
function offerParked(hooks: Hooks, ctx: Ctx, state: State, waiting: Parked, slot: readonly Parked[]): Result<Reoffered | null> {
  const target = programTarget(ctx.program, waiting.flow);
  const element = target === null ? null : programElement(ctx.program, target);
  const gateway = element === null ? null : elementGateway(element);
  const offeredArrival = slotOffer(ctx, state, slot
    .filter((other) => other.scope === waiting.scope && programTarget(ctx.program, other.flow) === target));
  const occurrence = offeredArrival === null ? null : occurrenceOf(state, offeredArrival.occurrence);
  if (gateway === null || occurrence === null) return semanticFailure(SemanticCause.Invariant, "parked-without-gateway");
  // the offer's issues are its unit's, so its key is the one `settle` runs it under (DC12)
  const unit = offerUnit(state.issued, occurrence.id, offerRound(state, occurrence.id));
  if (unit === null) return semanticFailure(SemanticCause.Invariant, "offer-unit-unkeyed");
  const offered = hooks.arriveGateway(ctx, gateway[0], gateway[1], occurrence, { ...state, issuing: issuerFor(state, unit), issueNext: 0 });
  if (!offered.ok) return offered;
  return committed(offered.value.batchSignals.length === 0 ? null
    : { gateway: gateway[0].id, scope: waiting.scope, occurrence: occurrence.id, unit, state: offered.value });
}

/**
 * Lean's `parkedPosition`: the order position of the parked arrival `waiting`, its key's issue for one whose occurrence
 * is gone; read by key, so a sort over the parked arrivals reads each once and in O(log S).
 */
function parkedPosition(state: State, waiting: Parked): Issue {
  return keyedGet(state.occurrences, waiting.occurrence, (occurrence) => occurrence.id, compareOccurrenceId)?.position
    ?? occurrenceIdParts(waiting.occurrence).ordinal;
}

/** Lean's `slotCompare`: the join slot order, by scope occurrence, then by gateway. */
function slotCompare(ctx: Ctx, left: Parked, right: Parked): number {
  const gateway = (waiting: Parked): string => programTarget(ctx.program, waiting.flow) ?? "";
  return compareScopeOccurrenceId(left.scope, right.scope) || compareStrings(gateway(left), gateway(right));
}

/** Lean's `List.splitBy` on `slotCompare` ties: `parked` cut into runs of adjacent entries of one join slot. */
function splitSlots<T>(ctx: Ctx, parked: readonly T[], arrival: (entry: T) => Parked): readonly (readonly T[])[] {
  const slots: T[][] = [];
  for (const entry of parked) {
    const last = slots.at(-1);
    const previous = last?.at(-1);
    if (last !== undefined && previous !== undefined && slotCompare(ctx, arrival(previous), arrival(entry)) === 0) last.push(entry);
    else slots.push([entry]);
  }
  return slots;
}

/**
 * Lean's `offerSlots`: the join slots `reoffer` offers, each as its parked arrivals, once each (DC14) and in the order it
 * offers them: under `declarationDepthFirst` parking order, read as the order positions of their first arrivals
 * (`parkedPosition`), since each arrival parks in the unit that issued its occurrence and the commit numbers positions in
 * that order; under `orderInvariant` by join slot (`slotCompare`), since parking order is the order the closure ran the
 * arrivals in and which ready join fires first decides what the next firing sees (DC16). Two arrivals of one slot are
 * offered alike, so a slot is offered once.
 */
function offerSlots(ctx: Ctx, state: State, parked: readonly Parked[]): readonly (readonly Parked[])[] {
  const schedule = ctx.program.options.branchSchedule;
  switch (schedule) {
    case BranchSchedule.DeclarationDepthFirst: {
      // each position is read once, then one sort by (slot, position) where two stable sorts did the same
      const le = ctxPositionLe(ctx, state);
      type Positioned = readonly [Parked, Issue];
      const positioned: readonly Positioned[] = parked.map((waiting) => [waiting, parkedPosition(state, waiting)]);
      const ordered = mergeSort(positioned, (left, right) => {
        const bySlot = slotCompare(ctx, left[0], right[0]);
        return bySlot === 0 ? le(left[1], right[1]) : bySlot < 0;
      });
      const slots = mergeSort(splitSlots(ctx, ordered, (entry) => entry[0]), (slot, other) => {
        const first = slot[0];
        const firstOther = other[0];
        return first === undefined || firstOther === undefined || le(first[1], firstOther[1]);
      });
      return slots.map((slot) => slot.map((entry) => entry[0]));
    }
    case BranchSchedule.OrderInvariant:
      return splitSlots(ctx, mergeSort(parked, (left, right) => slotCompare(ctx, left, right) <= 0), (waiting) => waiting);
  }
  return assertNever(schedule);
}

/**
 * The first parked join that fires when it is offered again, with its scope occurrence, its offer's unit and the state it
 * leaves. Table 13.3 activates an Inclusive join by the state, not by an arrival, and `settle` offers the parked joins
 * only once no signal, token or idle scope occurrence is left, so `positions` in `Feature.Flow` sees every position: a
 * completion still queued is no position it can see. Each join slot is offered one parked occurrence (`slotOffer`), in
 * `offerSlots`. Under `declarationDepthFirst` a Parallel join is ready only on an arrival, so offering it never fires it;
 * under `orderInvariant` every join fires here (`parksOnly` in `Feature.Flow`).
 */
export function reoffer(hooks: Hooks, ctx: Ctx, state: State): Result<Reoffered | null> {
  for (const slot of offerSlots(ctx, state, parkedList(state.slots.parked))) {
    const waiting = slot[0];
    if (waiting === undefined) continue;
    const offered = offerParked(hooks, ctx, state, waiting, slot);
    if (!offered.ok || offered.value !== null) return offered;
  }
  return committed(null);
}
