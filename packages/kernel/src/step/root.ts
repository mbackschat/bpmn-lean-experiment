/**
 * The root start's work, transcribed from `Kernel/Step/Root.lean`: what a start input runs in the fresh instance
 * (`beginRoot`): once the root is open (`step/begin.ts#openRootStart`), the start Event begun, or stood as its
 * `asyncBefore` job (`standRoot`).
 */
import { programRootStart, type ElementId, type StartPayload } from "../il/types.js";
import { FailureTag, beginRequest, failed, root, type Outcome, type StartTrigger, type State } from "../state.js";
import type { Ctx, Hooks } from "../hooks.js";
import { begin, openRootStart } from "./begin.js";

/** Lean's `Step.standRoot`: the root's start Event `start` stood as its `asyncBefore` job (R-37) once the root is open. */
function standRoot(hooks: Hooks, ctx: Ctx, start: ElementId, payload: StartPayload, trigger: StartTrigger, state: State): Outcome {
  const opened = openRootStart(hooks, ctx, payload, trigger, state);
  return opened.ok ? hooks.standBefore(ctx, start, null, root, opened.value) : opened;
}

/** Lean's `Step.beginRoot`: the root's start Event `start`, begun or stood as its job once the root is open. */
export function beginRoot(hooks: Hooks, ctx: Ctx, start: ElementId, trigger: StartTrigger, state: State): Outcome {
  const payload = programRootStart(ctx.program, start);
  if (payload === null) return failed(FailureTag.Rejected, "no-start-event");
  if (payload.envelope.asyncBefore) return standRoot(hooks, ctx, start, payload, trigger, state);
  const opened = openRootStart(hooks, ctx, payload, trigger, state);
  return opened.ok ? begin(hooks, ctx, beginRequest({ element: start, scope: root }), opened.value) : opened;
}
