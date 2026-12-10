/**
 * Crossing a transaction boundary inside an input, transcribed from `Kernel/State/Crossing.lean`: the `asyncBefore` and
 * `asyncAfter` marks no job stands for (`marks`) and whether the input in progress crossed one (`crossed`), which the
 * kernel reads where a failure or an issuer meets such a boundary (`deferred` in `step/jobs.ts`, `recordedIssuer` in
 * `hooks.ts`), and where an effect records whether a crossed mark's job runs it (`crossedRun`). Part of the State layer, above `state.ts`; `hooks.ts` re-exports it. Under `BranchSchedule.OrderInvariant`
 * no admitted program carries such a mark (`Laws.AdmissionRegistry.unmarked_of_admit`).
 */
import {
  elementEnvelope, elementIncoming, elementJobAfter, elementJobBefore, elementOutgoing, programElement, type Program,
} from "../il/types.js";
import {
  activationRoleIsElement, activationRoleIsJob, type OccurrenceKey, orderedAny, type StartedFact, type State, Terminal,
} from "../state.js";

/**
 * Lean's `BoundaryMarks`: what a transaction boundary does to an occurrence: its `asyncBefore` (`before`) and
 * `asyncAfter` (`after`) marks no job stands for, and whether it is an instance its Multi-Instance body's job begins
 * (`bodyJob`).
 */
export interface BoundaryMarks {
  readonly before: boolean;
  readonly after: boolean;
  readonly bodyJob: boolean;
}

const untouched: BoundaryMarks = { before: false, after: false, bodyJob: false };

/**
 * Lean's `boundaryMarks`: the one reading of the occurrence `key`'s boundaries by its role and its element's loop
 * (guard 18's single dispatch owner; `marks`, `behind` and `crossedRun` read its fields). The marks its closure crosses: a Multi-Instance Activity's envelope marks its body,
 * and its loop characteristics mark each instance (CIB-EXT-0027, `BpmnParse#parseMultiInstanceLoopCharacteristics`). A
 * mark a job stands for (PLAN:J design D) is none, as the job's run is a transaction of its own; an element with no
 * incoming flow begins without a job, and one with no outgoing flow leaves none, so their marks stay. An instance's
 * `bodyJob`: its body is marked `asyncBefore` and its loop marks no instance `asyncBefore`, so CIB begins the body and its
 * instances in the body's job, which runs the instance's delegate and fails when it fails (`ExecuteJobHelper.java:56-64`);
 * such an instance's effect records no issuer (`behind`) and runs in a crossed mark's job (`crossedRun`).
 */
export function boundaryMarks(program: Program, key: OccurrenceKey): BoundaryMarks {
  const found = programElement(program, key.element);
  const envelope = found === null ? null : elementEnvelope(found);
  // A job's anchor carries no asynchronous mark of its element.
  if (found === null || envelope === null || activationRoleIsJob(key.role)) return untouched;
  const loop = envelope.multiInstance;
  if (!activationRoleIsElement(key.role)) {
    // Only a looping element has a body; a body key naming another names no mark.
    return loop === null ? untouched : { before: envelope.asyncBefore, after: envelope.asyncAfter, bodyJob: false };
  }
  // CIB skips loop marks on a compensation handler (`BpmnParse.java:2416`); admission refuses a Multi-Instance handler.
  if (loop !== null) {
    return { before: loop.asyncBefore, after: loop.asyncAfter, bodyJob: envelope.asyncBefore && !loop.asyncBefore };
  }
  return {
    before: envelope.asyncBefore && !(elementJobBefore(found) && elementIncoming(found).length > 0),
    after: envelope.asyncAfter && !(elementJobAfter(found) && elementOutgoing(found).length > 0),
    bodyJob: false,
  };
}

/** Lean's `marks`: the `asyncBefore` and `asyncAfter` marks of the occurrence `key` that its closure crosses. */
export function marks(program: Program, key: OccurrenceKey): readonly [boolean, boolean] {
  const read = boundaryMarks(program, key);
  return [read.before, read.after];
}

/**
 * Lean's `behind`: whether the occurrence `key` runs past an `asyncBefore` boundary that begins it: its own mark, or its
 * body's when it is an instance its body's job begins. An effect it opens records no issuer (`recordedIssuer`), as CIB's
 * job runs unauthenticated (`ExecuteJobsCmd.java:92-101`).
 */
export function behind(program: Program, key: OccurrenceKey): boolean {
  const read = boundaryMarks(program, key);
  return read.before || read.bodyJob;
}

/**
 * Whether the input in progress has crossed a transaction boundary: begun an occurrence marked `asyncBefore`, or
 * completed one marked `asyncAfter`, by a mark no job stands for (`marks`), in a transition of the closure or the
 * micro-step's draft. The kernel reads the marks only here and where an effect records its issuer (`behind`) or its run
 * (`crossedRun`).
 */
export function crossed(program: Program, state: State): boolean {
  const marked = (started: readonly StartedFact[], ended: readonly (readonly [OccurrenceKey, Terminal])[]): boolean =>
    started.some((fact) => marks(program, fact.occurrence)[0]) ||
      ended.some(([key, terminal]) => terminal === Terminal.Completed && marks(program, key)[1]);
  return orderedAny(state.transitions, (_, transition) => marked(transition.started, transition.ended)) ||
    marked(state.draft.started, state.draft.ended);
}

/**
 * Lean's `crossedRun`: whether CIB runs the occurrence `key`, which the input in progress reaches, inside the job of a
 * mark the kernel crosses other than its own `asyncBefore`: its Multi-Instance body's (`bodyJob`), or one the input
 * crossed before it (`crossed`), on its path or on a parallel one, which the kernel does not tell apart. A synchronous
 * failure there fails that job in CIB, so an effect records it (`EffectDetail.crossedRun`) and its failure is
 * `unsupported` (`effectResult` in `feature/work.ts`, CIB-LIM-0145). Its own `asyncBefore` begins a job of its own,
 * whose run a failure fails alone, as the kernel's effect incident does.
 */
export function crossedRun(program: Program, state: State, key: OccurrenceKey): boolean {
  const read = boundaryMarks(program, key);
  return !read.before && (read.bodyJob || crossed(program, state));
}
