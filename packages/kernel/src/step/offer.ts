/**
 * The parked joins a quiescent closure offers again, transcribed from `Kernel/Step/Offer.lean`: which parked join
 * `settle` in `step.ts` fires once no signal, token or idle scope occurrence is left (`reoffer`): the order it offers the
 * parked arrivals' joins in, the arrival it offers each join slot, and the unit key the offer runs as. Under
 * `BranchSchedule.orderInvariant` every join fires here as its slot's own unit (DC16), so each choice reads the join slot
 * and order positions, never the parking order; under `declarationDepthFirst` a Parallel join fires in place and the
 * offers keep parking order, read as order positions (DC14).
 */
import {
  BranchSchedule, assertNever, elementGateway, mergeSort, programElement, programTarget, type ElementId,
} from "../il/types.js";
import {
  SemanticCause, committed, compareUnitKey, failedWith, issuerFor, occurrenceIdParts, occurrenceOf,
  offerUnit, orderedGetD, parkedLeastBy, semanticFailure, type Issue, type OccurrenceId, type Parked, type Result,
  type ScopeOccurrenceId, type State, type UnitKey,
} from "../state.js";
import { ctxPositionLe, type Ctx, type Hooks } from "../hooks.js";
import {
  type ParkedIndex, type ParkedPlace, type SlotKey, parkedBuckets, parkedFirst, parkedLast, parkedLastCommitted, parkedScopeBuckets,
  placeScopes, placeSlots,
} from "../state/parked-order.js";
import { placeArrival } from "../state/tree.js";

export { compareSlotKey, type SlotKey } from "../state/parked-order.js";

export type Reoffered = Readonly<{ gateway: ElementId; scope: ScopeOccurrenceId; occurrence: OccurrenceId; unit: UnitKey; state: State }>;

/**
 * Lean's `offerRound`: how many times the closure already offered the parked occurrence `occurrence` (`offerUnit`): the
 * offer units among its transitions, a count, which reads no order, read off the offer index under its round-0 unit.
 */
export function offerRound(state: State, occurrence: OccurrenceId): number {
  const base = offerUnit(state.issued, occurrence, 0);
  return base === null ? 0 : orderedGetD(state.offerRounds, base, compareUnitKey, 0);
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
export function offerParked(hooks: Hooks, ctx: Ctx, state: State, waiting: Parked, slot: readonly Parked[]): Result<Reoffered | null> {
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
  if (!offered.ok) return failedWith(offered.failure);
  const [arrived] = offered.value;
  return committed(arrived.batchSignals.length === 0 ? null
    : { gateway: gateway[0].id, scope: waiting.scope, occurrence: occurrence.id, unit, state: arrived });
}

/** Lean's `parkedPosition`: the order position of the parked arrival `waiting`, its key's issue for one whose occurrence is gone. */
function parkedPosition(state: State, waiting: Parked): Issue {
  return occurrenceOf(state, waiting.occurrence)?.position ?? occurrenceIdParts(waiting.occurrence).ordinal;
}

/**
 * Lean's `bucketCandidates`: a bucket's candidates for its join slot's least and greatest arrival, `first` its first place
 * in the parking order index: under `orderInvariant` its last place, of greatest order position (the places rank 0); under
 * `declarationDepthFirst` its first and last committed places and the first and last of the settle record, which places
 * its fresh ones by the run order (DC13, `runsOf`).
 */
function bucketCandidates(ctx: Ctx, state: State, first: ParkedPlace): Parked[] {
  return candidatePlaces(ctx, state.slots.parkedIndex, first).flatMap((place) => {
    const arrival = place === null ? null : placeArrival(state, place);
    return arrival === null ? [] : [arrival];
  });
}

/** `bucketCandidates`' places under the program's schedule. */
function candidatePlaces(ctx: Ctx, index: ParkedIndex, first: ParkedPlace): readonly (ParkedPlace | null)[] {
  const schedule = ctx.program.options.branchSchedule;
  switch (schedule) {
    case BranchSchedule.OrderInvariant:
      return [parkedLast(index, first.scope, first.element, first.flow)];
    case BranchSchedule.DeclarationDepthFirst:
      return [first, parkedLastCommitted(index, first.scope, first.element, first.flow),
        parkedFirst(ctx.parkedRuns, first.scope, first.element, first.flow), parkedLast(ctx.parkedRuns, first.scope, first.element, first.flow)];
  }
  return assertNever(schedule);
}

/**
 * Lean's `slotCandidates`: the arrivals the join slot `slot` is offered among, its buckets' candidates, its buckets read
 * off the buckets of its scope occurrence, so a slot reads one key range.
 */
function slotCandidates(ctx: Ctx, state: State, slot: SlotKey): Parked[] {
  return parkedScopeBuckets(state.slots.parkedIndex, slot.scope)
    .filter((first) => first.element === slot.element)
    .flatMap((first) => bucketCandidates(ctx, state, first));
}

/** Lean's `slotPick`: the arrival the join slot `slot` is offered (`slotOffer`). */
export function slotPick(ctx: Ctx, state: State, slot: SlotKey): Parked | null {
  return slotOffer(ctx, state, slotCandidates(ctx, state, slot));
}

/**
 * Lean's `slotPosition`: the order position of the join slot `slot` under `declarationDepthFirst`, its first arrival's
 * (`parkedPosition`), the least by its key's issue (`parkedLeastBy`, DC13).
 */
export function slotPosition(ctx: Ctx, state: State, slot: SlotKey): Issue {
  const first = parkedLeastBy(ctxPositionLe(ctx, state), slotCandidates(ctx, state, slot));
  return first === null ? 0 : parkedPosition(state, first);
}

/**
 * Lean's `scopeSlots`: the join slots of the scope occurrence `scope`, in key order: an arrival waits on its flow's
 * target, so a join slot is a run of the scope occurrence's buckets sharing a join.
 */
export function scopeSlots(state: State, scope: ScopeOccurrenceId): SlotKey[] {
  return placeSlots(parkedScopeBuckets(state.slots.parkedIndex, scope));
}

/**
 * Lean's `joinSlots`: the join slots holding a parked arrival, in key order: the scope occurrences holding one, read one
 * lookup per bucket, and the join slots of each (`scopeSlots`).
 */
export function joinSlots(state: State): SlotKey[] {
  return placeScopes(parkedBuckets(state.slots.parkedIndex)).flatMap((scope) => scopeSlots(state, scope));
}

/**
 * Lean's `offerKeys`: the join slots `reoffer` offers, once each (DC14) and in the order it offers them. Under
 * `declarationDepthFirst` parking order, read as the order positions of the slots' first arrivals (`slotPosition`), since
 * each arrival parks in the unit that issued its occurrence and the commit numbers positions in that order. Under
 * `orderInvariant` by join slot, in key order, since parking order is the order the closure ran the arrivals in and
 * which ready join fires first decides what the next firing sees (DC16).
 */
function offerKeys(ctx: Ctx, state: State): readonly SlotKey[] {
  const slots = joinSlots(state);
  const schedule = ctx.program.options.branchSchedule;
  switch (schedule) {
    case BranchSchedule.DeclarationDepthFirst: {
      const le = ctxPositionLe(ctx, state);
      const positions = slots.map((slot): readonly [SlotKey, Issue] => [slot, slotPosition(ctx, state, slot)]);
      return mergeSort(positions, (left, right) => le(left[1], right[1])).map((entry) => entry[0]);
    }
    case BranchSchedule.OrderInvariant:
      return slots;
  }
  return assertNever(schedule);
}

/** Lean's `offerSlots`: the arrival `reoffer` offers each join slot (`slotPick`), in `offerKeys`' order. */
function offerSlots(ctx: Ctx, state: State): Parked[] {
  return offerKeys(ctx, state).flatMap((slot) => {
    const offer = slotPick(ctx, state, slot);
    return offer === null ? [] : [offer];
  });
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
  for (const offer of offerSlots(ctx, state)) {
    const offered = offerParked(hooks, ctx, state, offer, [offer]);
    if (!offered.ok || offered.value !== null) return offered;
  }
  return committed(null);
}
