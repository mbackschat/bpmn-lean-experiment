/**
 * The finish of a Multi-Instance body and a compensation run's readiness, transcribed from `Kernel/Step/Finish.lean`:
 * which unit a body's finish and a run's readiness work run as (DC30). The instance whose completion makes a body finish
 * is the one the closure ran last among its siblings, so a finish run in that instance's unit is keyed by the order the
 * closure ran them in (probe P11). Under `BranchSchedule.orderInvariant` the finish therefore runs under the body's
 * finish root (`finishUnit`), keyed by the scope occurrence holding the body's instances, the body's element and the
 * number of the body's finishes the closure queued before it: `conclude` in `step.ts` queues it there, and `absorb` never
 * runs it in place. A compensation run's end, and the start of a handler that waits for two or more others, likewise
 * lands in whichever handler's completion ran last (probe P17 W2, W3), so `feature/compensation.ts` queues it as
 * `Signal.compensationReady`, which runs under the run's readiness root (`readyUnit`).
 */
import { BranchSchedule, assertNever } from "../il/types.js";
import {
  SemanticCause, UnitRootTag, committed, compareUnitKey, compensationsGet, finishUnit, issuerUnit, lookupRun, offerBase,
  orderedHas, readyUnit, runAnchor, semanticFailure,
  type MultiInstanceRun, type Result, type State, type UnitKey,
} from "../state.js";
import type { Ctx } from "../hooks.js";
import type { SignalRun } from "./stale.js";

/**
 * Lean's `finishOf?`: the record of the Multi-Instance body a queued signal's work completes, under `orderInvariant`: the
 * body's finish. Under `declarationDepthFirst` the finish stays in the completing unit, where CIB leaves the body in the
 * operation that ends its last instance (`ParallelMultiInstanceActivityBehavior:84-96`).
 */
export function finishOf(ctx: Ctx, state: State, work: SignalRun): MultiInstanceRun | null {
  switch (ctx.program.options.branchSchedule) {
    case BranchSchedule.DeclarationDepthFirst:
      return null;
    case BranchSchedule.OrderInvariant: {
      const [body, ...rest] = work.acts;
      return work.completion && body !== undefined && rest.length === 0
        ? lookupRun(state.slots.multiInstances, body) : null;
    }
  }
  return assertNever(ctx.program.options.branchSchedule);
}

/**
 * Lean's `offerFiring`: whether the running micro-step is a join firing offered under `orderInvariant`, a unit whose key
 * ends in an offer (`offerUnit`), whose completions all run as units of their own, a lone one included, so every firing
 * has one unit shape (DC22). Not `offerBase`, which also maps a compensation readiness root to its trigger's offers.
 * Under `declarationDepthFirst` a re-offered Inclusive join keeps its lone completion in place, as CIB continues the
 * arriving execution.
 */
export function offerFiring(ctx: Ctx, state: State): boolean {
  switch (ctx.program.options.branchSchedule) {
    case BranchSchedule.DeclarationDepthFirst:
      return false;
    case BranchSchedule.OrderInvariant: {
      // Below a root, `offerBase` holds exactly for a key ending in an offer step; at a root it also holds for a readiness
      // root, so the root's tag decides there.
      const unit = issuerUnit(state);
      return unit.parent !== null ? offerBase(unit) !== null : unit.root.tag === UnitRootTag.Offer;
    }
  }
  return assertNever(ctx.program.options.branchSchedule);
}

/**
 * Lean's `finishKey?`: the key a queued signal runs under instead of its place among the running batch's
 * ungrouped ones, a body's finish its finish root at the least ordinal neither queued nor run (`finishOrdinal`), `null`
 * for every other signal. It reads no unit, so the finish's key is the same whichever unit queued it.
 */
export function finishKey(ctx: Ctx, state: State, work: SignalRun): Result<UnitKey | null> {
  const run = finishOf(ctx, state, work);
  if (run === null) return committed(null);
  const key = freeKey(state, (ordinal) => finishUnit(state.issued, run.scope, run.element, ordinal));
  return key === null ? semanticFailure(SemanticCause.Invariant, "finish-unit-unkeyed") : committed(key);
}

/** Lean's `freeOrdinal`: the group key `key` names at the least ordinal neither queued nor run in the closure. */
function freeKey(state: State, key: (ordinal: number) => UnitKey | null): UnitKey | null {
  const taken = (found: UnitKey | null): boolean => found !== null &&
    (orderedHas(state.queuedSignals, found, compareUnitKey) || orderedHas(state.transitions, found, compareUnitKey));
  let ordinal = 0;
  while (taken(key(ordinal))) ordinal += 1;
  return key(ordinal);
}

/**
 * Lean's `readyKey?`: the key a compensation run's readiness signal runs under, the run's readiness root at the work's
 * own ordinal in the run (`readyUnit`, `runAnchor`), a join's index in the run's joins or, for the run's end, their
 * length, `null` for every other signal; a readiness without its run, or without a key, is an invariant failure. The
 * ordinal names what the work starts, never when the closure queued it, so the key reads neither a unit nor the order of
 * the handlers' completions (`compensation-readiness-schedules.test.ts`).
 */
function readyKey(state: State, work: SignalRun): Result<UnitKey | null> {
  if (work.ready === null) return committed(null);
  const [scope, trigger, ordinal] = work.ready;
  const run = compensationsGet(state.slots.compensation, { scope, trigger });
  if (run === null) return semanticFailure(SemanticCause.Invariant, "ready-run-missing");
  const key = readyUnit(state.issued, run.scope, runAnchor(run), ordinal);
  return key === null ? semanticFailure(SemanticCause.Invariant, "ready-unit-unkeyed") : committed(key);
}

/**
 * Lean's `groupKey?`: the group root a queued signal runs under instead of its place among the running batch's
 * ungrouped ones, a body's finish (`finishKey`) or a compensation run's readiness (`readyKey`), `null` for every other
 * signal.
 */
export function groupKey(ctx: Ctx, state: State, work: SignalRun): Result<UnitKey | null> {
  const finish = finishKey(ctx, state, work);
  return !finish.ok || finish.value !== null ? finish : readyKey(state, work);
}

/**
 * Lean's `groupsFresh`: whether the group roots `groups` of one batch are fresh, no two sharing a key and none queued
 * already, so `queueBatch` overwrites no queued signal. A body finishes once per closure, since finishing it twice needs
 * instances completing together under a completion condition, which admission refuses
 * (`multiInstance.concurrentInstances`, `admission-refusals-multi-instance.test.ts`); a run readies each join once and ends
 * once. A break is an invariant failure, never an overwrite; the law that no batch breaks it is issue #196's L2.
 */
export function groupsFresh(state: State, groups: readonly (UnitKey | null)[]): boolean {
  return groups.every((key, index) => key === null ||
    (!groups.slice(index + 1).some((other) => other !== null && compareUnitKey(other, key) === 0) &&
      !orderedHas(state.queuedSignals, key, compareUnitKey)));
}
