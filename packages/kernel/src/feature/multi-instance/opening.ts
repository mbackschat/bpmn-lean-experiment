/**
 * Multi-Instance Activities: the instances to begin, transcribed from `Kernel/Feature/MultiInstance/Opening.lean`.
 *
 * Which slots of a Multi-Instance body begin now, under the loop's mode: every waiting one of a parallel body, the
 * first waiting one of a sequential body once none runs. `feature/multi-instance.ts` enters and begins the slots this
 * module names.
 */
import { MultiInstanceMode, assertNever } from "../../il/types.js";
import { type MultiInstanceRun, orderedSize } from "../../state.js";

/** The feature's one match on the mode; every mode-specific rule reads it. */
export function sequential(mode: MultiInstanceMode): boolean {
  switch (mode) {
    case MultiInstanceMode.Parallel:
      return false;
    case MultiInstanceMode.Sequential:
      return true;
  }
  return assertNever(mode);
}

/**
 * The instances to begin now: every waiting one in parallel, else the first waiting one once none runs. Instances begin
 * in item order and never wait again, so the waiting ones are those from the begun count on, and the running ones are
 * the begun ones neither completed nor terminated.
 */
export function opening(mode: MultiInstanceMode, run: Pick<MultiInstanceRun, "iterations" | "begun" | "completed" | "terminated">): readonly number[] {
  const total = orderedSize(run.iterations);
  if (!sequential(mode)) return Array.from({ length: total - run.begun }, (_, offset) => run.begun + offset);
  return run.completed + run.terminated < run.begun || run.begun >= total ? [] : [run.begun];
}
