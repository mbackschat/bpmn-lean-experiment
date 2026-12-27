/**
 * Crossing a transaction boundary inside an input, transcribed from `Kernel/State/Crossing.lean`: the `asyncBefore` and
 * `asyncAfter` marks no job stands for (`marks`), whether an occurrence begins behind its own (`behind`) and whether the
 * input in progress crossed one (`crossed`), which the kernel reads where a failure or an issuer meets such a boundary
 * (`deferred` in `step/jobs.ts`, `ctxRecordedIssuer` in `hooks.ts`), where a Signal is thrown (`throwSignal` in
 * `feature/propagation/throws.ts`). Part of the State layer, above `state.ts`; `hooks.ts` re-exports it. Under every profile the only such
 * mark an admitted program carries is an effect host's `asyncBefore` (`Laws.AdmissionRegistry.effectHostMarked_of_admit`),
 * and under `BranchSchedule.OrderInvariant` none (`Laws.AdmissionRegistry.unmarked_of_admit`).
 */
import {
  elementEnvelope, elementEvent, elementIncoming, elementInstanceStanding, elementIsCompensationActivity, elementJobAfter,
  elementJobBefore, elementStandsHandler, elementStandsParent, programElement, type Element, type Program,
} from "../il/types.js";
import {
  ActivationRole, activate, activationRoleIsElement, activationRoleIsFlowNode, instanceOf, keyOf, type Occurrence, type OccurrenceKey,
  orderedAny, type StartedFact, type State, Terminal,
} from "../state.js";

/**
 * Lean's `BoundaryMarks`: what a transaction boundary does to an occurrence: its `asyncBefore` (`before`) and
 * `asyncAfter` (`after`) marks no job stands for.
 */
export interface BoundaryMarks {
  readonly before: boolean;
  readonly after: boolean;
}

const untouched: BoundaryMarks = { before: false, after: false };

/**
 * Lean's `roleMarks`: the one reading of the boundaries of an occurrence of `element` by its role and the element's loop
 * (guard 18's single dispatch owner; `boundaryMarks` and `crossable` read it). The marks its closure crosses: a
 * Multi-Instance Activity's envelope marks its body, and its loop characteristics mark each instance (CIB-EXT-0027,
 * `BpmnParse.java:2412-2426`). A mark a job stands for (PLAN:J design D) is none, as the job's run is a transaction of its
 * own, its body's job for a looping element, and an instance's own job where the instance is staged behind it
 * (`programStagesInstances`); an element with no incoming flow begins without a job, so its
 * `asyncBefore` stays, while one with no outgoing flow leaves its `finish` job, so every `asyncAfter` on an element or
 * a Multi-Instance body is a job's. A compensation handler's marks are none: CIB begins a handler without
 * asking its marks and ends it without them, so it stands no job and runs inside the command that throws the
 * compensation (CIB-LIM-0042); a looping Sub-Process handler's instances stand their loop's marks as jobs
 * (`elementInstanceStanding`), so none crosses one. An intermediate or End Event's marks read as an Activity's: its jobs
 * stand for them (`elementJobBefore`, `elementJobAfter`), so only an `asyncBefore` of an Event its scope begins without a
 * flow would stay, which admission refuses (`job.asynchronous.implicitStart`).
 */
export function roleMarks(found: Element, role: ActivationRole): BoundaryMarks {
  const envelope = elementEnvelope(found);
  const event = envelope !== null ? null : elementEvent(found);
  if (event !== null) {
    // An Event has no body, and a job's anchor carries no asynchronous mark of its element.
    if (!activationRoleIsElement(role)) return untouched;
    return {
      before: event[1].envelope.asyncBefore && !(elementJobBefore(found) && elementIncoming(found).length > 0),
      after: event[1].envelope.asyncAfter && !elementJobAfter(found),
    };
  }
  if (envelope === null || elementIsCompensationActivity(found)) return untouched;
  // A job's anchor and an Error exit's trigger carry no asynchronous mark of their element.
  if (!activationRoleIsFlowNode(role)) return untouched;
  const loop = envelope.multiInstance;
  if (!activationRoleIsElement(role)) {
    // Only a looping element has a body; a body key naming another names no mark.
    if (loop === null) return untouched;
    const stood = elementJobBefore(found) && elementIncoming(found).length > 0;
    return { before: envelope.asyncBefore && !stood, after: envelope.asyncAfter && !elementJobAfter(found) };
  }
  // An instance's `asyncAfter` stands its job (R-04, `instanceCompleted` in `feature/multi-instance.ts`).
  if (loop !== null) return { before: loop.asyncBefore && !elementInstanceStanding(found), after: false };
  // A Compensation Event Sub-Process's `asyncBefore` stands its job in its handler context, and the handler begins only in
  // that job's run (R-07, `elementStandsHandler`).
  return {
    before: envelope.asyncBefore && !(elementJobBefore(found) && elementIncoming(found).length > 0) && !elementStandsHandler(found)
      && !elementStandsParent(found),
    after: envelope.asyncAfter && !elementJobAfter(found),
  };
}

/** Lean's `boundaryMarks`: what the boundaries of the occurrence `key` do to it (`roleMarks`). */
export function boundaryMarks(program: Program, key: OccurrenceKey): BoundaryMarks {
  const found = programElement(program, key.element);
  return found === null ? untouched : roleMarks(found, key.role);
}

/** Lean's `marks`: the `asyncBefore` and `asyncAfter` marks of the occurrence `key` that its closure crosses. */
export function marks(program: Program, key: OccurrenceKey): readonly [boolean, boolean] {
  const read = boundaryMarks(program, key);
  return [read.before, read.after];
}

/**
 * Lean's `behind`: whether the occurrence `key` runs past an `asyncBefore` boundary of its own that no job of the kernel
 * stands for: in an admitted program an effect host's, its own or its loop's, whose effect's wait stands for CIB's job
 * (CIB-EXT-0001). An effect it opens records no issuer (`ctxRecordedIssuer`), as CIB's job runs unauthenticated
 * (`ExecuteJobsCmd.java:92-101`), and the crossing of a non-looping host's own mark numbers that job (`stateCrossJob`).
 */
export function behind(program: Program, key: OccurrenceKey): boolean {
  return boundaryMarks(program, key).before;
}

/**
 * Lean's `State.crossJob`: the begun occurrence `occurrence` crossing its own `asyncBefore` (`behind`) numbers CIB's job
 * for it on its element's job counter, in the process instance of its scope occurrence, as `openJob` numbers a job that
 * stands: CIB creates that `async-before` job where the occurrence begins, in an admitted program an effect host's whose
 * effect's wait stands for it (CIB-EXT-0001), and ranks it among every continuation job of the element (CIB-OP-0008), so
 * an `asyncAfter` job the completion leaves numbers after it. An instance's mark, its loop's, is CIB's job at the inner
 * activity, which ranks apart from the Multi-Instance body's jobs the element's job counter holds, so it numbers none.
 */
export function stateCrossJob(program: Program, state: State, occurrence: Occurrence): State {
  const element = programElement(program, occurrence.element);
  const envelope = element === null ? null : elementEnvelope(element);
  const looping = envelope !== null && envelope.multiInstance !== null;
  if (!behind(program, keyOf(state, occurrence)) || looping) return state;
  return activate(state, instanceOf(state, occurrence.scope), occurrence.element, ActivationRole.Job)[0];
}

/** Lean's `crossable`: whether any occurrence of `program` could carry a mark no job stands for (`roleMarks`). */
export function crossable(program: Program): boolean {
  const marked = ({ before, after }: BoundaryMarks): boolean => before || after;
  return program.elements.some((element) =>
    marked(roleMarks(element, ActivationRole.Element)) || marked(roleMarks(element, ActivationRole.MultiInstanceBody)));
}

/**
 * Whether the input in progress has crossed a transaction boundary: begun an occurrence marked `asyncBefore`, or
 * completed one marked `asyncAfter`, by a mark no job stands for (`marks`), in a transition of the closure or the
 * micro-step's draft. The kernel reads the marks only here and where an effect host opens its effect (`behind`). A
 * program no occurrence of which could carry one is answered without the scan (`crossable`), which grows with the closure
 * and would run again at every Signal throw of it.
 */
export function crossed(program: Program, state: State): boolean {
  const marked = (started: readonly StartedFact[], ended: readonly (readonly [OccurrenceKey, Terminal])[]): boolean =>
    started.some((fact) => marks(program, fact.occurrence)[0]) ||
      ended.some(([key, terminal]) => terminal === Terminal.Completed && marks(program, key)[1]);
  return crossable(program) && (orderedAny(state.transitions, (_, transition) => marked(transition.started, transition.ended)) ||
    marked(state.draft.started, state.draft.ended));
}
