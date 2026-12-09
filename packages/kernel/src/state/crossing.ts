/**
 * Crossing a transaction boundary inside an input, transcribed from `Kernel/State/Crossing.lean`: the `asyncBefore` and
 * `asyncAfter` marks no job stands for (`marks`) and whether the input in progress crossed one (`crossed`), which the
 * kernel reads where a failure or an issuer meets such a boundary (`deferred` in `step/jobs.ts`, `recordedIssuer` in
 * `hooks.ts`). Part of the State layer, above `state.ts`; `hooks.ts` re-exports it. Under `BranchSchedule.OrderInvariant`
 * no admitted program carries such a mark (`Laws.AdmissionRegistry.unmarked_of_admit`).
 */
import {
  elementEnvelope, elementIncoming, elementJobAfter, elementJobBefore, elementOutgoing, programElement, type Program,
} from "../il/types.js";
import {
  activationRoleIsElement, activationRoleIsJob, type OccurrenceKey, orderedAny, type StartedFact, type State, Terminal,
} from "../state.js";

/**
 * Lean's `marks`: the `asyncBefore` and `asyncAfter` marks of the occurrence `key` that its closure crosses: a
 * Multi-Instance Activity's envelope marks its body, and its loop characteristics mark each instance (CIB-EXT-0027,
 * `BpmnParse#parseMultiInstanceLoopCharacteristics`). A mark a job stands for (PLAN:J design D) is none, as the job's run
 * is a transaction of its own; an element with no incoming flow begins without a job, and one with no outgoing flow
 * leaves none, so their marks stay.
 */
export function marks(program: Program, key: OccurrenceKey): readonly [boolean, boolean] {
  const found = programElement(program, key.element);
  const envelope = found === null ? null : elementEnvelope(found);
  // A job's anchor carries no asynchronous mark of its element.
  if (found === null || envelope === null || activationRoleIsJob(key.role)) return [false, false];
  // CIB skips loop marks on a compensation handler (`BpmnParse.java:2416`); admission refuses a Multi-Instance handler.
  const loop = activationRoleIsElement(key.role) ? envelope.multiInstance : null;
  if (loop !== null) return [loop.asyncBefore, loop.asyncAfter];
  // Only a looping element has a body; a body key naming another names no mark.
  if (!activationRoleIsElement(key.role)) {
    return envelope.multiInstance === null ? [false, false] : [envelope.asyncBefore, envelope.asyncAfter];
  }
  return [
    envelope.asyncBefore && !(elementJobBefore(found) && elementIncoming(found).length > 0),
    envelope.asyncAfter && !(elementJobAfter(found) && elementOutgoing(found).length > 0),
  ];
}

/**
 * Whether the input in progress has crossed a transaction boundary: begun an occurrence marked `asyncBefore`, or
 * completed one marked `asyncAfter`, by a mark no job stands for (`marks`), in a transition of the closure or the
 * micro-step's draft. The kernel reads the marks only here and where an effect records its issuer (`asyncBefore` in
 * `feature/work.ts`).
 */
export function crossed(program: Program, state: State): boolean {
  const marked = (started: readonly StartedFact[], ended: readonly (readonly [OccurrenceKey, Terminal])[]): boolean =>
    started.some((fact) => marks(program, fact.occurrence)[0]) ||
      ended.some(([key, terminal]) => terminal === Terminal.Completed && marks(program, key)[1]);
  return orderedAny(state.transitions, (_, transition) => marked(transition.started, transition.ended)) ||
    marked(state.draft.started, state.draft.ended);
}
