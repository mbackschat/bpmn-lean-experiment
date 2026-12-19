/**
 * The root start's work, transcribed from `Kernel/Step/Root.lean`: what a start input runs in the fresh instance
 * (`beginRoot`): once the root is open (`step/begin.ts#openRootStart`), the start Event begun, or stood as its
 * `asyncBefore` job (`standRoot`).
 */
import { programRootStart, type ElementId, type StartPayload } from "../il/types.js";
import { FailureTag, ListenerEvent, beginRequest, committed, failed, failedWith, root, type Outcome, type StartTrigger, type State } from "../state.js";
import { Listened, type Ctx, type Hooks } from "../hooks.js";
import { begin, markOffered, openRootStart } from "./begin.js";

/**
 * Lean's `Step.standRoot`: the root's start Event `start` stood as its `asyncBefore` job (R-37) once the root is open, the
 * instance's delayed writes marked offered unoffered, as CIB's job reloads the instance without them (CIB-INT-0100).
 */
function standRoot(hooks: Hooks, ctx: Ctx, start: ElementId, payload: StartPayload, trigger: StartTrigger, state: State): Outcome {
  const opened = openRootStart(hooks, ctx, payload, trigger, state);
  return opened.ok ? hooks.standBefore(ctx, start, null, root, markOffered(Listened.Ran, opened.value, opened.value)) : opened;
}

/**
 * Lean's `Step.beginRoot`: the root's start Event `start`, begun or stood as its job once the root is open; before a start
 * that begins, the root's Conditional starts are evaluated first without the instance's delayed writes
 * (`Hooks.evaluateRoot`), and an interrupting firing leaves the start Event unbegun and the writes offered to none;
 * otherwise the start Event's begin offers them (`step/begin.ts#offerDelayed`, CIB-INT-0100).
 */
export function beginRoot(hooks: Hooks, ctx: Ctx, start: ElementId, trigger: StartTrigger, state: State): Outcome {
  const payload = programRootStart(ctx.program, start);
  if (payload === null) return failed(FailureTag.Rejected, "no-start-event");
  if (payload.envelope.asyncBefore) return standRoot(hooks, ctx, start, payload, trigger, state);
  const opened = openRootStart(hooks, ctx, payload, trigger, state);
  if (!opened.ok) return opened;
  const heard = hooks.processListen(ctx, ListenerEvent.Start, opened.value);
  if (!heard.ok) return heard;
  const evaluation = hooks.evaluateRoot(ctx, heard.value);
  if (!evaluation.ok) return failedWith(evaluation.failure);
  const [evaluated, interrupted] = evaluation.value;
  return interrupted ? committed(markOffered(Listened.Ran, heard.value, evaluated))
    : begin(hooks, ctx, beginRequest({ element: start, scope: root }), evaluated);
}
