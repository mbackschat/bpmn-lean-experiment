/**
 * The runner of deferred actions, transcribed from `Kernel/Step/Deferred.lean`: what a deferred token does when the
 * closure reaches it. `step.ts` runs it as that token's micro-step. Each action is refused until its producer is built.
 */
import { assertNever } from "../il/types.js";
import { DeferredActionTag, FailureTag, failed, type DeferredAction, type Outcome } from "../state.js";

/** Lean's `Step.runDeferred`: run a deferred action, each refused by its own code. */
export function runDeferred(action: DeferredAction): Outcome {
  switch (action.tag) {
    case DeferredActionTag.Fire:
      return failed(FailureTag.Unsupported, "deferred-fire"); // dynamic-only(mechanism PLAN:G): no firing is queued behind another handler's work yet
    case DeferredActionTag.Cancel:
      return failed(FailureTag.Unsupported, "deferred-cancel"); // dynamic-only(mechanism PLAN:G): a modification's instruction, a command, which no admission sees
    case DeferredActionTag.Place:
      return failed(FailureTag.Unsupported, "deferred-place"); // dynamic-only(mechanism PLAN:G): a modification's instruction, a command, which no admission sees
  }
  return assertNever(action);
}
