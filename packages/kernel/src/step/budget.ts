/**
 * The closure's budget, transcribed from `Kernel/Step/Budget.lean`: the bounds an input's closure runs within
 * (CIB-LIM-0016, O-T65), `closureBound` units after the input's own micro-step, which together scan at most
 * `closureWorkBound` state entries. `step.ts#settle` charges both through `spend`, in front of each unit and nowhere
 * else, so a closure is refused only when a unit would run beyond a bound, never when its budget is spent but nothing is
 * left to run.
 */
import { FailureTag, committed, entryCount, failed, type Result, type State } from "../state.js";
import { type Ctx } from "../hooks.js";

/** Lean's `closureBound`: the units an input's closure runs at most after the input's own micro-step, `Bounds.closureSteps`. */
export const closureBound = (ctx: Ctx): number => ctx.program.options.bounds.closureSteps;

/** Lean's `closureWorkBound`: the state entries (`entryCount`) a closure's units may run over together, `Bounds.closureWork`. */
export const closureWorkBound = (ctx: Ctx): number => ctx.program.options.bounds.closureWork;

/**
 * Lean's `spend`: the work a closure has left once its next unit runs from `state`, the unit's scan of `state` taking
 * `entryCount`; refused when `fuel`, the units the closure may still run, is spent or `state`'s entries exceed `work`.
 */
export function spend(fuel: number, work: number, state: State): Result<number> {
  if (fuel === 0) return failed(FailureTag.Unsupported, "closure-bound"); // dynamic-only(capacity CIB-LIM-0016): a closure's length depends on the run
  const left = work - entryCount(state);
  if (left < 0) return failed(FailureTag.Unsupported, "closure-bound"); // dynamic-only(capacity CIB-LIM-0016): so does its size
  return committed(left);
}
