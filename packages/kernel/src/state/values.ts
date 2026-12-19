/**
 * Admitting values, transcribed from `Kernel/State/Values.lean`: an input's values checked against the portable value
 * domain (`il/values.ts`) before its transition. Step and the features share it here because they never import each
 * other, through `hooks.ts`, which re-exports it.
 */
import { type Bounds, type Value } from "../il/types.js";
import { inValueDomain } from "../il/values.js";
import { FailureTag, committed, failed, failedWith, type Result } from "../state.js";

/** Refuse an input whose values leave the domain `bounds` sets, before its transition: rejected whole, never truncated. */
export function admitValues(bounds: Bounds, values: readonly Value[]): Result<null> {
  return values.every((value) => inValueDomain(bounds, value)) ? committed(null) : failed(FailureTag.Rejected, "value-outside-domain");
}

/** Lean's `admitValues bounds values *> next`, as `Kernel.Step` writes it: `next` runs only on values inside the domain. */
export function admitThen<T>(bounds: Bounds, values: readonly Value[], next: () => Result<T>): Result<T> {
  const admitted = admitValues(bounds, values);
  return admitted.ok ? next() : failedWith(admitted.failure);
}
