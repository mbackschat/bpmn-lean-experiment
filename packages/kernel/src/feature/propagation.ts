/**
 * Propagation: throw Events and the search for a catcher, transcribed from `Kernel/Feature/Propagation.lean`.
 *
 * Owns matching on `Throw` and `Raised`. What a throw Event does when it arrives (`arriveThrow`) is
 * `feature/propagation/throws.ts`'s; an Error, Escalation or Cancel throw there queues a raise of its event from the
 * scope occurrence it ran in, which this module takes (`raise`). Which catchers each level of the search offers, and the
 * refusals that rest on where the raise runs, are `feature/propagation/candidates.ts`'s.
 *
 * The search for a catcher (BPMN 2.0.2 §13.5.3, §13.5.4) visits, in order: the boundaries of the Activity that raised
 * it, if any; then, for each scope occurrence from the raising one outward, the Event Sub-Processes the occurrence's
 * element declares, then the boundaries on that element. At each of those candidate sets the catch trigger with the
 * lowest `Ctx.catches` precedence wins, document order breaking ties, so an exact code is preferred over a catch-all at
 * the same level (CIB `ErrorEventDefinition#getPrecedence`) but never over a nearer catcher. Under
 * `CompensationHandlerFailure.failsInstance` the search never passes the scope occurrence of a compensation handler: what
 * reaches it uncaught is the handler's outcome; under `propagatesFromHandler` it goes on through the handler's model
 * scopes, not the trigger's (`searchScopes`, CIB-INT-0038). A Multi-Instance
 * instance's scope occurrence offers no boundaries of its own: they belong to the body, whose scope occurrence is the
 * next one out (`BpmnParse:3291-3295`, BPMN 2.0.2 §13.5.3). A Sub-Process's Event Sub-Processes are offered once, in its
 * instance's scope occurrence, never again in a Multi-Instance instance's or body's or a compensation context that wraps
 * it (`wrapsOwnScope`).
 *
 * A boundary that catches begins its occurrence and leaves on its flows. A caught Cancel hands its scope occurrence to
 * `feature/compensation.ts` through `Signal.compensate`, with what follows once its handlers have completed.
 *
 * An Error that finds no catcher does what the profile selects (`UnhandledError`): the standards reading fails the
 * process instance, CIB ends only the throwing path, which the thrower's leave ends, and is refused for a thrower that
 * is an instance of its own Multi-Instance loop. An Escalation that finds no catcher lets its thrower leave and changes
 * nothing else; a Cancel that finds none has no selected meaning.
 */
import {
  CompensationHandlerFailureTag,
  ErrorExitCompensation,
  ErrorPathOutputs,
  RaisedCallOutputs,
  UnhandledError,
  assertNever,
  elementEnvelope,
  elementParameters,
  triggerIsCompensation,
  elementEvent,
  elementScope,
  programElement,
  type Boundary,
  type ElementId, type FlowId,
} from "../il/types.js";
import {
  scopeOccurrenceParent,
  FailureTag,
  InstanceStatus,
  RaisedTag,
  ResumeTag,
  SignalTag,
  WriteRule,
  scopeSource,
  beginRequest,
  calledRoot,
  carryUnoffered,
  committed,
  completeSignal,
  failed,
  failedWith,
  leaveFlows,
  leaveRaised,
  raisedIsCancel,
  root,
  signal,
  visible,
  type Binding,
  type Compensable,
  type InstanceFailure,
  type OccurrenceId,
  type Origin,
  type Outcome,
  type Raised,
  type Result,
  type ScopeOccurrence,
  type ScopeOccurrenceId,
  type State,
  SemanticCause,
  semanticFailure,
  ownVariables,
  occurrenceOf,
  localScope,
  scopeOf,
  orderedSize,
  outputValues,
  exitOwner,
  stands,
  callerFrame,
  occurrenceSource,
} from "../state.js";
import {
  ScopeRole, boundaryFire, clearInside, disarm, failExit, ctxLastPath, ctxOutputReads, ctxPositionLe, ctxRequireMappingsWith, ctxRerunsOutputs,
  ctxRunsAsInstance, insideHas, lastWrites, withdrawHeld, type Ctx,
} from "../hooks.js";
import { best, boundariesOf, contextCatcher, decidedOnly, levelCandidates } from "./propagation/candidates.js";
import { throwLeave, throwerRef } from "./propagation/throws.js";

export { arriveThrow } from "./propagation/throws.js";

/**
 * An Escalation's thrower leaves once the search has decided, unless its catcher interrupts and so cancels it with the
 * scope that holds it: CIB starts the catcher's handler and only then leaves the throw, and only when the catcher does
 * not interrupt (`ThrowEscalationEventActivityBehavior.java:44-48`). Only an Escalation's search calls this;
 * `arriveThrow` leaves an Error or a Cancel throw before raising it.
 */
function throwerLeaves(ctx: Ctx, origin: Origin, state: State): State {
  const standing = origin.thrower === null ? undefined : occurrenceOf(state, origin.thrower) ?? undefined;
  const element = programElement(ctx.program, origin.element);
  const event = element === null ? null : elementEvent(element);
  return standing === undefined || event === null
    ? state
    : signal(state, completeSignal(standing.id, throwLeave(event[1]), outputValues([]), WriteRule.Outward));
}

/**
 * What Propagation asks of the features it may not import (ARCHITECTURE-SPEC "Modules and build shape"), which
 * `registry.ts` fills. `mappedErrorOutputs` (`Work.mappedErrorOutputs`): what the Activity `origin.host`, still running
 * after its business Error, writes at once as it leaves, once the search has decided, given the values its own boundary
 * installs through its frame. `writeCaught`: a catcher's code and message variables, written at once from its event
 * scope outward (`Data.writeOutputs`), so that the outputs that run next read them. `callOutputs`: what a raised Error or
 * Escalation that reaches the root of a called instance writes into the caller, the Call's output mappings under CIB-EXT-0034
 * (`Work.raisedCallOutputs`; docs/kernel/semantics/SCOPES-SEMANTICS-SPEC.md, PC-SCOPE-06 item 2), applied before the search
 * goes on so that an outer Call's pass reads it. `dropRuns` (`Compensation.dropWithin`): the compensation runs inside a
 * scope occurrence an interrupting catcher has decided to interrupt go at once, as its items do (`withdrawOccurrence`),
 * so that a handler's leave queued before the interruption advances no run the interruption removes.
 * `handlerRecord` (`Compensation.runningRecord`): the record whose handler or group runs in a compensation handler's
 * context, which the search reads there under `propagatesFromHandler`. `handlerFailed` (`Compensation.handlerFailed`):
 * the trigger and the handler an Error that stopped at a handler's context names in the instance's failure, read from
 * the state whose scope role stopped the search. `exitRetained` (`Compensation.exitRetained`): the innermost level an
 * Error from the origin, caught at the scope occurrence, leaves that still retains records, the scope occurrence
 * included when the flag says a boundary's catch interrupts it. `standBefore` (`Flow.standBefore`): the job a caught
 * boundary marked `asyncBefore` stands in the scope occurrence it fires in (R-37).
 */
export interface PropagationHooks {
  readonly mappedErrorOutputs: (ctx: Ctx, origin: Origin, installed: readonly Binding[], state: State) => Outcome;
  readonly writeCaught: (ctx: Ctx, scope: ScopeOccurrenceId, writes: readonly Binding[], state: State) => Outcome;
  readonly callOutputs: (ctx: Ctx, root: ScopeOccurrence, state: State) => Outcome;
  readonly dropRuns: (ctx: Ctx, scope: ScopeOccurrenceId, state: State) => State;
  readonly handlerRecord: (ctx: Ctx, context: ScopeOccurrenceId, state: State) => Compensable | null;
  readonly handlerFailed: (ctx: Ctx, context: ScopeOccurrenceId, origin: Origin, state: State) => Result<InstanceFailure["related"]>;
  readonly exitRetained: (ctx: Ctx, origin: Origin, catcher: ScopeOccurrenceId, inclusive: boolean, state: State) => ScopeOccurrenceId | null;
  readonly standBefore: (ctx: Ctx, element: ElementId, incoming: FlowId | null, scope: ScopeOccurrenceId, state: State) => Outcome;
}

export const defaultPropagationHooks: PropagationHooks = {
  mappedErrorOutputs: (_ctx, _origin, _installed, state) => committed(state),
  writeCaught: (_ctx, _scope, _writes, state) => committed(state),
  callOutputs: (_ctx, _root, state) => committed(state),
  dropRuns: (_ctx, _scope, state) => state,
  handlerRecord: () => null,
  handlerFailed: () => committed([]),
  exitRetained: () => null,
  standBefore: () => semanticFailure(SemanticCause.Invariant, "propagation-standBefore"), // a registry without the hook
};

/**
 * Lean's `standCaught`: a caught boundary marked `asyncBefore` stands its job in `scope`, the scope occurrence it fires
 * in, after the firing's writes and its host's cancellation, as CIB makes the boundary's start a job once the catch is
 * decided (`PvmExecutionImpl.java:632-648`) and as a boundary a subscription fires does (`Subscriptions.standBoundary`);
 * the job's run fires the boundary afresh (`Subscriptions.fireJob`). The job opens on no signal, so it commutes with the
 * thrower's leave a caller queues first.
 */
function standCaught(hooks: PropagationHooks, ctx: Ctx, boundary: Boundary, scope: ScopeOccurrenceId, state: State): Outcome {
  return stands(state, scope) ? hooks.standBefore(ctx, boundary.id, null, scope, state)
    : semanticFailure(SemanticCause.Invariant, "boundary-scope-gone");
}

/**
 * Lean's `uncarried`: a catch whose catcher carries none of the raise's unoffered writes (`Origin.offers`) to a begin, so
 * `Signal.raise` offers them itself (`Hooks.raise`).
 */
function uncarried(outcome: Outcome): Result<readonly [State, boolean]> {
  return outcome.ok ? committed([outcome.value, false] as const) : failedWith(outcome.failure);
}

/** Lean's `cancelHost`: the cancellation of a caught interrupting boundary's host, as `boundaryFire` cancels it. */
function cancelHost(host: OccurrenceId | null, state: State): State {
  return host === null ? state : signal(state, { tag: SignalTag.Cancel, occurrence: host });
}

/**
 * Lean's `Propagation.exitDetour`: R-22's detour at an interrupting catch of an Error under `compensatesContained`, the
 * catch decided at `catcher` by `element`, a boundary of its element (`inclusive`, leaving `catcher` too) or an Event
 * Sub-Process it declares. The innermost level the Error leaves that still retains records fails first (`failExit`),
 * and the catch waits for its re-raise, which records this catch; a re-raise is offered only the catch it carries
 * (`decidedOnly`), so every detour of one throw records the same one.
 */
function exitDetour(hooks: PropagationHooks, ctx: Ctx, raised: Raised, origin: Origin, catcher: ScopeOccurrenceId,
  element: ElementId, inclusive: boolean, state: State): State | null {
  switch (ctx.program.options.errorExitCompensation) {
    case ErrorExitCompensation.Drops:
      return null;
    case ErrorExitCompensation.CompensatesContained: {
      const error = errorOf(raised);
      if (error === null) return null;
      const level = hooks.exitRetained(ctx, origin, catcher, inclusive, state);
      if (level === null) return null;
      const held = withdrawHeld(hooks.dropRuns(ctx, level, state), level);
      const owner = exitOwner(held, level);
      return owner === null ? null
        : failExit(held, ctxPositionLe(ctx, held), level, owner, error.code, error.message, { scope: catcher, element });
    }
  }
  return assertNever(ctx.program.options.errorExitCompensation);
}

/**
 * The Activity `origin.host` that raised a business Error leaves, with its Error-path outputs, once the search has
 * decided: after every Call output pass and the catcher's variables, before the interrupted host's outputs, the
 * catcher's start, a compensation handler's failure or the unhandled outcome. CIB's search starts at the task's own
 * execution, which a Service Task with output parameters is (`BpmnParse.java:4803-4814`), and destroys it only when the
 * catcher starts or the path ends: an interrupting boundary's `deleteCascade` destroys it before its host
 * (`PvmAtomicOperationCancelActivity.java:60`, `PvmAtomicOperationDeleteCascade.java:37-66`), an interrupting Event
 * Sub-Process's `clearScope` with its event scope's other children (`PvmAtomicOperationInterruptScope.java:30-48`,
 * `PvmExecutionImpl.java:345-359`), and an uncaught Error's `end(true)` after the walk
 * (`BpmnExceptionHandler.java:129-137`); each runs the task's output parameters as it destroys the execution
 * (`ExecutionEntity.java:521-525`, CIB-EXT-0016). A raise without a host has nothing to leave: a throw Event left
 * before raising, or leaves through `throwerLeaves`.
 *
 * `removed` is the scope occurrence what follows the decision clears: the root when the instance ends, the event scope
 * of an interrupting catcher, `null` when nothing is cleared. An Activity inside it is cancelled with it, so it queues no
 * leave of its own, which would run first and advance a compensation run that ends with the region. A raising Scope
 * whose catcher removes its own scope occurrence (`ownStart`) does not leave, its own Event Sub-Process running inside
 * it or its boundary taking it.
 */
function hostLeaves(hooks: PropagationHooks, ctx: Ctx, origin: Origin, removed: ScopeOccurrenceId | null, state: State): Outcome {
  const host = origin.host;
  if (host === null) return committed(state);
  if (removed !== null && removed === ownStart(ctx, origin, state)) return committed(state);
  const written = hooks.mappedErrorOutputs(ctx, origin, [], state);
  if (!written.ok || (removed !== null && insideHas(written.value, removed, origin.scope))) return written;
  return committed(raisedLeave(host, written.value));
}

/**
 * The scope occurrence a raising Scope owns, while it stands: CIB runs a Sub-Process's start and end listeners on its own
 * scope execution and searches their error from there (`BpmnExceptionHandler.propagateException`), so the Sub-Process's
 * own Event Sub-Processes are offered first, before its boundaries, which follow at the same level since an Error Event
 * Sub-Process start precedes a boundary (`BpmnParse.java:1221`, `ErrorEventDefinition.comparator`). `null` for any other
 * raise, whose search starts at its scope occurrence, and for an Error exit's re-raise, whose catch its throw decided
 * outside the level the Error left (`Origin.decided`; no listener raise carries one).
 */
export function ownStart(ctx: Ctx, origin: Origin, state: State): ScopeOccurrenceId | null {
  if (origin.host === null || origin.decided !== null) return null;
  const element = programElement(ctx.program, origin.element);
  if (element === null || elementScope(element) === null || scopeOf(state, origin.scope) === null) return null;
  return localScope(state, origin.host);
}

/** The leave of the Activity `host`, which raised: its completion as raised, with nothing left to write. */
function raisedLeave(host: OccurrenceId, state: State): State {
  return signal(state, completeSignal(host, leaveRaised, outputValues([]), WriteRule.Outward));
}

/**
 * An Error's code and message, any other event's none: Lean's `.error code message` arm, which `handledFailure` and
 * `exitDetour` each match there, shared here so that the module keeps one switch site for it (guard 18).
 */
function errorOf(raised: Raised): { readonly code: string; readonly message: string | null } | null {
  switch (raised.tag) {
    case RaisedTag.Error:
      return raised;
    case RaisedTag.Escalation:
    case RaisedTag.Cancel:
      return null;
  }
  return assertNever(raised);
}

/** The failure an instance ends with that a handler of `raised` ends: an Error's, naming its thrower; any other event's none. */
function handledFailure(state: State, raised: Raised, origin: Origin): InstanceFailure | null {
  const error = errorOf(raised);
  return error === null ? null : { code: error.code, message: error.message, occurrence: throwerRef(state, origin), related: [] };
}

/**
 * An Error no catcher takes. BPMN 2.0.2 Table 10.88 leaves the outcome unspecified, "a common one being termination of
 * the Process instance": `failsInstance` ends the instance failed, naming the thrower. `endsThrowingPath` is CIB's
 * `execution.end(true)` (`BpmnExceptionHandler#propagateError`, CIB-INT-0013): the thrower's leave, already queued, ends
 * its path, and the instance goes on or completes as what remains says; a Sub-Process instance of a Multi-Instance loop
 * then completes normally and its loop counts it as completed, as a called instance returns normally. A thrower that is
 * itself an instance of its own loop is refused: its raised leave ends no occurrence that would complete the instance
 * for its loop, where CIB's `end(true)` does (`PvmAtomicOperationActivityEnd.java:91-106`). A thrower with output
 * parameters ending its instance's last path rolls the command back under `RootOutputsRerun.RollsBack`
 * (`ctxRerunsOutputs`, CIB-LIM-0006).
 */
function unhandledError(hooks: PropagationHooks, ctx: Ctx, code: string, message: string | null, origin: Origin,
  start: State): Outcome {
  const selected = ctx.program.options.unhandledError;
  switch (selected) {
    case UnhandledError.FailsInstance: {
      const left = hostLeaves(hooks, ctx, origin, root, start);
      return left.ok
        ? committed(signal(left.value, {
          tag: SignalTag.EndInstance,
          status: InstanceStatus.Failed,
          failure: { code, message, occurrence: throwerRef(left.value, origin), related: [] },
        }))
        : left;
    }
    case UnhandledError.EndsThrowingPath: {
      const left = hostLeaves(hooks, ctx, origin, null, start);
      if (!left.ok) return left;
      const state = left.value;
      if (ctxRunsAsInstance(ctx, state, origin.element, origin.scope)) {
        return failed(FailureTag.Unsupported, "unhandled-error-leaves-multi-instance-instance"); // dynamic-only(extension CIB-INT-0013): what its effect reports
      }
      return origin.thrower !== null && ctxRerunsOutputs(ctx, state, origin.element, origin.scope, origin.thrower)
        ? failed(FailureTag.RolledBack, "instance-end-reruns-outputs")
        : committed(state);
    }
  }
  return assertNever(selected);
}

/**
 * The search found no catcher: it ended at `handler`, the scope occurrence of a compensation handler, which an Error
 * fails, or it passed its instance's root. Either way a raising Activity writes its outputs first, and leaves unless the
 * instance ends (`hostLeaves`). An Escalation that passed the root changes nothing but its thrower's leave (§10.5.1:
 * "execution continues at the location of throwing"; CIB-INT-0021), and so does one the search stopped with at a
 * compensation handler's context, a project interpretation (A4, cold-reviewed 2026-12-08): the stop is the profile's
 * (COMPH-FAIL-01), past which the search offers nothing, and failing the handler would make an Escalation critical; the
 * handler goes on and its run continues when it completes. A Cancel always finds a catcher: admission admits a Cancel End only directly in a Transaction with a Cancel boundary
 * (`throw.cancel.outsideTransaction`, `throw.cancel.uncaught`), which the search reaches first.
 */
function exhausted(hooks: PropagationHooks, ctx: Ctx, raised: Raised, origin: Origin, handler: ScopeOccurrenceId | null,
  start: State): Outcome {
  switch (raised.tag) {
    case RaisedTag.Error: {
      if (handler === null) return unhandledError(hooks, ctx, raised.code, raised.message, origin, start);
      const left = hostLeaves(hooks, ctx, origin, root, start);
      if (!left.ok) return left;
      const state = left.value;
      const related = hooks.handlerFailed(ctx, handler, origin, start);
      return related.ok
        ? committed(signal(state, {
          tag: SignalTag.EndInstance, status: InstanceStatus.Failed,
          failure: { code: raised.code, message: raised.message, occurrence: throwerRef(state, origin), related: related.value },
        }))
        : related;
    }
    case RaisedTag.Escalation: {
      const left = hostLeaves(hooks, ctx, origin, null, start);
      return left.ok ? committed(throwerLeaves(ctx, origin, left.value)) : left;
    }
    case RaisedTag.Cancel:
      return semanticFailure(SemanticCause.Invariant, "cancel-uncaught");
  }
  return assertNever(raised);
}

/**
 * The search decided at a catcher whose event scope is `scope`: write its code and message variables from there
 * outward, at once, then let a raising Activity leave (`hostLeaves`). CIB sets the variables on the execution of the
 * boundary's host or of the Event Sub-Process's enclosing scope (`BpmnExceptionHandler.java:146-153`, CIB-EXT-0028)
 * before it destroys anything, so the outputs that run next read them where `setVariable` left them: in a local of their
 * name on the event scope's chain, else at the nearest owner or the root. A raising Activity's outputs therefore read
 * them behind its own locals and behind the locals of every scope between it and the event scope, and never when the
 * event scope lies in another instance, a Call's boundary or a catcher in a caller. Admission refuses the variables
 * unless the profile selects them. `removed` is what the catcher interrupts, if it does (`hostLeaves`).
 */
function catchDecided(hooks: PropagationHooks, ctx: Ctx, origin: Origin, scope: ScopeOccurrenceId, writes: readonly Binding[],
  removed: ScopeOccurrenceId | null, state: State): Outcome {
  const written = writes.length === 0 ? committed(state) : hooks.writeCaught(ctx, scope, writes, state);
  return written.ok ? hostLeaves(hooks, ctx, origin, removed, written.value) : written;
}

/**
 * Under `ErrorPathOutputs.mapped` a Scope an Error or Escalation boundary interrupts writes its output mappings, after
 * the catch variables and after a raising Activity inside it has left: CIB sets the variables on the Scope's execution
 * and then destroys the executions below it, leaf first, and the Scope's own last, each running its output parameters
 * (`BpmnExceptionHandler.java:146-153`, `PvmAtomicOperationDeleteCascade.java:37-66`, `ExecutionEntity.java:521-525`,
 * `OutputParameter.execute`, CIB-EXT-0016). Both writes have applied (`catchDecided`), so the mappings read the state as
 * they find it. `destroy` runs the same parameter list as a normal completion (`IoMapping.java:44-48`), so the outputs
 * read as `completeScope`'s do: under `OutputContext.ActivityScope` a later one reads an earlier one's write.
 */
function interruptedOutputs(ctx: Ctx, occurrence: ScopeOccurrence, parent: ScopeOccurrenceId, state: State): Outcome {
  const element = occurrence.element === null ? null : programElement(ctx.program, occurrence.element);
  const called = calledRoot(state, occurrence.id);
  const mappings = (called ? (element === null ? null : elementEnvelope(element))?.outputs
    : (element === null ? null : elementScope(element))?.[1].envelope.outputs) ?? [];
  const selected = ctx.program.options.errorPathOutputs;
  switch (selected) {
    case ErrorPathOutputs.Mapped: {
      if (mappings.length === 0) return committed(state);
      const frame = occurrence.occurrence === null ? null : localScope(state, occurrence.occurrence);
      const own = called ? (frame === null ? [] : ownVariables(state, frame)) : ownVariables(state, occurrence.id);
      const source = called && occurrence.occurrence !== null ? occurrenceSource(state, occurrence.occurrence) : scopeSource(state, occurrence.id);
      const above = scopeOccurrenceParent(occurrence);
      const outer = above === null ? [] : visible(state, ctx.program, above);
      const reads = ctxOutputReads(ctx, state.logicalTimeMs, own, [], outer);
      const outputs = ctxRequireMappingsWith(ctx, reads, mappings);
      if (!outputs.ok) return outputs;
      return committed(signal(state, {
        tag: SignalTag.Write, scope: parent, writes: outputs.value,
        writer: { rule: WriteRule.Outward, source },
      }));
    }
    case ErrorPathOutputs.None:
      return committed(state);
  }
  return assertNever(selected);
}

/**
 * The scope occurrence a Cancel caught at `occurrence` rolls back (I15): the nearest scope occurrence of the Transaction
 * on the chain from the raise outward, which is `occurrence` itself, or, when `occurrence` is a Multi-Instance
 * Transaction's body, whose instances offer no boundaries, the cancelling instance's. The other instances go on until
 * its run completes; leaving the Activity then cancels them with their runs (D12) and drops the records completed
 * instances retained in the body, never compensated.
 */
function cancelledScope(origin: Origin, occurrence: ScopeOccurrence, state: State): ScopeOccurrenceId {
  let current: ScopeOccurrenceId | null = origin.scope;
  for (let fuel = orderedSize(state.scopes) + 1; fuel > 0 && current !== null; fuel -= 1) {
    const at: ScopeOccurrenceId = current;
    const entry = scopeOf(state, at) ?? undefined;
    if (entry === undefined) return occurrence.id;
    if (entry.element === occurrence.element) return entry.id;
    current = scopeOccurrenceParent(entry);
  }
  return occurrence.id;
}

/**
 * Leave `occurrence`, held in `parent`, through its caught boundary. A Cancel boundary on a Transaction first cancels
 * the interior of the Transaction, or of its cancelling instance (`cancelledScope`), and runs the compensation handlers
 * retained there, and only then takes the boundary's flows (BPMN 2.0.2 §10.3.5 Transaction: the boundary "will direct
 * the flow after the Transaction has been rolled back and all compensation has been completed"); a Cancel raise has no
 * host. From the Cancel on, a Transaction it rolls back as a whole is Terminating, which has no "Activity Interrupted"
 * edge (§13.3.2 Figure 13.2), so the items attached to its occurrence, its Timer, Message, Signal and Conditional
 * boundaries, are disarmed at once (I18), as CIB's Cancel End interrupt deletes their jobs and subscriptions
 * (`ExecutionEntity.java:575-588`); a Multi-Instance body's stay armed while one instance rolls back (D12). An
 * interrupting Error or Escalation boundary writes its catch variables from the host, lets a raising Activity
 * leave (`catchDecided`), and writes the host's output mappings (`interruptedOutputs`; CIB-EXT-0016 for both, as
 * `deleteCascade` destroys the host either way, `PvmAtomicOperationCancelActivity.java:60`). A Call's host is its
 * occurrence in the caller, the called root's `parent`, not the called instance: CIB sets the variables on the
 * execution of the boundary's event scope, the Call's (`BpmnExceptionHandler.java:146-153`, CIB-EXT-0028). Only an
 * Escalation boundary is non-interrupting (`boundary.error.nonInterrupting`): it writes its code variable from the
 * host's parent, CIB's flow scope of the boundary (`EscalationHandler.java:80-97`), and its thrower then leaves.
 */
function leaveOccurrence(
  hooks: PropagationHooks,
  ctx: Ctx,
  raised: Raised,
  origin: Origin,
  occurrence: ScopeOccurrence,
  parent: ScopeOccurrenceId,
  boundary: Boundary,
  writes: readonly Binding[],
  state: State,
): Result<readonly [State, boolean]> {
  if (raisedIsCancel(raised)) {
    // dynamic-only(mechanism CIB-LIM-0139): admission refuses every boundary's `asyncBefore` (`job.asynchronous.boundary`);
    // a Cancel boundary takes its flows only as its compensation's resume, which names no job.
    if (boundary.envelope.asyncBefore) return failed(FailureTag.Unsupported, "job.asynchronous.cancelBoundary");
    const rolledBack = cancelledScope(origin, occurrence, state);
    const terminating = occurrence.occurrence !== null && rolledBack === occurrence.id ? disarm(state, occurrence.occurrence) : state;
    return committed([signal(clearInside(terminating, ctxPositionLe(ctx, terminating), rolledBack), {
      tag: SignalTag.Compensate,
      scope: rolledBack,
      activity: null,
      trigger: throwerRef(state, origin),
      leave: occurrence.occurrence,
      resume: { tag: ResumeTag.Occur, element: boundary.id, scope: parent, leave: leaveFlows(boundary.outgoing) },
    }), false] as const);
  }
  if (boundary.interrupting) {
    const detoured = exitDetour(hooks, ctx, raised, origin, occurrence.id, boundary.id, true, state);
    if (detoured !== null) return committed([detoured, false] as const);
    const host = calledRoot(state, occurrence.id) ? callerFrame(state, occurrence, parent) : occurrence.id;
    const decided = catchDecided(hooks, ctx, origin, host, writes, occurrence.id,
      withdrawHeld(hooks.dropRuns(ctx, occurrence.id, state), occurrence.id));
    if (!decided.ok) return failedWith(decided.failure);
    const written = interruptedOutputs(ctx, occurrence, parent, decided.value);
    if (!written.ok) return failedWith(written.failure);
    if (boundary.envelope.asyncBefore) return uncarried(standCaught(hooks, ctx, boundary, parent, cancelHost(occurrence.occurrence, written.value)));
    const [carrying, carried] = carryUnoffered(written.value, origin.offers ?? []);
    return committed([boundaryFire(boundary, occurrence.occurrence, null, parent, [], carried, carrying), true] as const);
  }
  const decided = catchDecided(hooks, ctx, origin, parent, writes, null, state);
  if (!decided.ok) return failedWith(decided.failure);
  return boundary.envelope.asyncBefore ? uncarried(standCaught(hooks, ctx, boundary, parent, throwerLeaves(ctx, origin, decided.value)))
    : committed([throwerLeaves(ctx, origin, boundaryFire(boundary, occurrence.occurrence, null, parent, [], origin.offers ?? [], decided.value)),
      true] as const);
}

/**
 * Whether the thrower of `origin` is one CIB makes a scope, read off its own IL facts (CIB-EXT-0034): it carries
 * `camunda:inputOutput` parameters of any kind (`elementParameters`, `BpmnParse.java:4799-4814`) or a boundary other
 * than a compensation one (`:3290-3301`, where a compensation boundary takes the Activity as its event scope without
 * making it one). A Multi-Instance thrower raises in its instance's scope occurrence, never directly at the root.
 */
function throwerIsScope(ctx: Ctx, origin: Origin): boolean {
  const element = programElement(ctx.program, origin.element);
  if (element === null) return false;
  const [inputs, outputs] = elementParameters(element);
  return inputs.length > 0 || outputs.length > 0 ||
    (elementEnvelope(element)?.boundaries.some((boundary) => !triggerIsCompensation(boundary.subscription.trigger)) ?? false);
}

/**
 * Under `RaisedCallOutputs.AtCalledRoot` (CIB-EXT-0034) a called root the search visits passes its Call's outputs,
 * except where the root's own Event Sub-Process `catches` a raise of a thrower that is no scope (`throwerIsScope`)
 * running directly at the root beside another path (`ctxLastPath`). CIB's walk then starts at the thrower's concurrent
 * execution, not the process-instance execution (`tree/ActivityExecutionHierarchyWalker.java:52-54`), and stops at that
 * catch before its propagator (`tree/OutputVariablesPropagator.java:34-48`) sees the root
 * (`BpmnExceptionHandler.java:111-117`), so nothing passes (retained `error-caught-at-busy-root`). A thrower CIB makes a
 * scope starts the walk at its own execution, whose flow scope maps onto the process-instance execution (`:55-58`), so
 * the outputs pass; so do they for a thrower alone at the root, which runs on that execution, and for a catcher further
 * out, the Call's own boundary included (retained `caught-at-busy-called-root`). An Error End Event has left before its
 * raise; an Escalation throw and a raising Activity still stand, and `ctxLastPath` passes them.
 */
function passCallOutputs(
  hooks: PropagationHooks,
  ctx: Ctx,
  origin: Origin,
  catches: boolean,
  occurrence: ScopeOccurrence,
  state: State,
): Outcome {
  const selected = ctx.program.options.raisedCallOutputs;
  switch (selected) {
    case RaisedCallOutputs.AtCalledRoot:
      if (!calledRoot(state, occurrence.id)) return committed(state);
      if (catches && origin.scope === occurrence.id && !throwerIsScope(ctx, origin) &&
        !(origin.thrower !== null && ctxLastPath(ctx, state, occurrence.id, origin.thrower))) return committed(state);
      return hooks.callOutputs(ctx, occurrence, state);
    case RaisedCallOutputs.None:
      return committed(state);
  }
  return assertNever(selected);
}

/** Whether a search passes a compensation handler's context on through the handler's model scopes. */
function propagatesFromHandler(ctx: Ctx): boolean {
  const failure = ctx.program.options.compensationHandlerFailure;
  switch (failure.tag) {
    case CompensationHandlerFailureTag.PropagatesFromHandler:
      return true;
    case CompensationHandlerFailureTag.FailsInstance:
    case CompensationHandlerFailureTag.Selected:
      return false;
  }
  return assertNever(failure);
}

/**
 * A non-interrupting boundary of a compensated subject that caught at its handler's context writes its catch variables
 * from `scope`, the scope occurrence holding the subject's record, which declares the subject and is no compensation
 * context (`contextCatcher`), fires into it, and the thrower leaves, as `leaveOccurrence` lets one write from and leave
 * into its host's parent.
 */
function contextFires(hooks: PropagationHooks, ctx: Ctx, origin: Origin, scope: ScopeOccurrenceId, boundary: Boundary,
  writes: readonly Binding[], state: State): Result<readonly [State, boolean]> {
  const decided = catchDecided(hooks, ctx, origin, scope, writes, null, state);
  if (!decided.ok) return failedWith(decided.failure);
  return boundary.envelope.asyncBefore ? uncarried(standCaught(hooks, ctx, boundary, scope, throwerLeaves(ctx, origin, decided.value)))
    : committed([throwerLeaves(ctx, origin, boundaryFire(boundary, null, null, scope, [], origin.offers ?? [], decided.value)), true] as const);
}

/**
 * Search outward from `start`; the fuel bounds the walk by the number of scope occurrences, and `jumped` is set when the
 * search reached the current scope occurrence from a compensation handler's context, `carried` then naming the handler
 * the raise runs in. The search ends at the scope occurrence of a compensation handler (COMPH-FAIL-01), except under
 * `PropagatesFromHandler`, where it goes on through the handler's model scopes (CIB-INT-0038): CIB runs the handler in
 * a compensating execution under the throwing one, which carries its variables (`CompensationUtil.java:62-75`), but
 * walks the handler's model flow scopes, each mapped onto an execution
 * (`tree/ActivityExecutionHierarchyWalker.java:44-73`). So the context offers what `contextCatcher` offers of the
 * completed subject, and the search goes on from the scope occurrence holding the subject's record
 * (`Compensable.scope`), where every Event Sub-Process is a candidate (`jumpCandidates`), never from the context's
 * parent, the trigger's scope occurrence; a group's context passes on the handler it was reached from. That scope
 * occurrence is the subject's parent's, a group's context or, for a Multi-Instance instance's record, the body's, unless
 * `ImplicitCompensation.Refused` moved the record outward when a Sub-Process without a handler completed; no profile
 * selects both. A Multi-Instance instance contributes no boundaries. Each called root it visits passes the Call's
 * outputs (`passCallOutputs`) before any catcher there or further out begins, caught or not (CIB registers
 * `tree/OutputVariablesPropagator.java:34-43` as a pre-visitor of both searches).
 */
function searchScopes(
  hooks: PropagationHooks,
  ctx: Ctx,
  raised: Raised,
  origin: Origin,
  start: State,
  bound: number,
  from: ScopeOccurrenceId | null,
): Result<readonly [State, boolean]> {
  let state = start;
  let current = from;
  let jumped = false;
  let carried: ElementId | null = null;
  for (let fuel = bound; fuel > 0 && current !== null; fuel -= 1) {
    const at = current;
    const occurrence = scopeOf(state, at) ?? undefined;
    if (occurrence === undefined) return semanticFailure(SemanticCause.Invariant, "raise-from-missing-scope");
    const role = ctx.scopeRole(state, occurrence.id);
    if (role === ScopeRole.CompensationHandler) {
      if (!propagatesFromHandler(ctx)) return uncarried(exhausted(hooks, ctx, raised, origin, occurrence.id, state));
      const record = hooks.handlerRecord(ctx, occurrence.id, state);
      if (record === null) return semanticFailure(SemanticCause.Invariant, "compensation-context-without-record");
      const raising: ElementId | null = record.handler ?? (jumped ? carried : null);
      const caught = contextCatcher(ctx, raised, state, record, raising);
      if (!caught.ok) return failedWith(caught.failure);
      if (caught.value !== null) return contextFires(hooks, ctx, origin, record.scope, caught.value[0], caught.value[1], state);
      jumped = true;
      carried = raising;
      current = record.scope;
      continue;
    }
    const handlers = decidedOnly(origin, (scope) => scope === occurrence.id, ([element]) => element, levelCandidates(ctx, origin, state, occurrence, jumped));
    const handled = best(ctx, raised, ([, subscription]) => subscription.trigger, handlers);
    const attached = decidedOnly(origin, (scope) => scope === occurrence.id, (boundary) => boundary.id,
      occurrence.element === null || scopeOccurrenceParent(occurrence) === null || role === ScopeRole.MultiInstanceInstance
        ? []
        : boundariesOf(ctx, occurrence.element));
    const caught = best(ctx, raised, (boundary) => boundary.subscription.trigger, attached);
    const passed = passCallOutputs(hooks, ctx, origin, handled !== null, occurrence, state);
    if (!passed.ok) return failedWith(passed.failure);
    state = passed.value;
    if (handled !== null) {
      const [[element, , interrupting], writes] = handled;
      const detoured = interrupting ? exitDetour(hooks, ctx, raised, origin, occurrence.id, element, false, state) : null;
      if (detoured !== null) return committed([detoured, false] as const);
      const dropped = interrupting ? withdrawHeld(hooks.dropRuns(ctx, occurrence.id, state), occurrence.id) : state;
      const decided = catchDecided(hooks, ctx, origin, occurrence.id, writes, interrupting ? occurrence.id : null, dropped);
      if (!decided.ok) return failedWith(decided.failure);
      const [carrying, carried] = interrupting ? carryUnoffered(decided.value, origin.offers ?? []) : [decided.value, origin.offers ?? []] as const;
      const begun = signal(carrying, {
        tag: SignalTag.Begin,
        request: beginRequest({ element, scope: occurrence.id, handled: handledFailure(decided.value, raised, origin), offers: carried }),
      });
      return committed([interrupting ? begun : throwerLeaves(ctx, origin, begun), true] as const);
    }
    const parent = scopeOccurrenceParent(occurrence);
    if (caught !== null && parent !== null) {
      return leaveOccurrence(hooks, ctx, raised, origin, occurrence, parent, caught[0], caught[1], state);
    }
    jumped = false;
    current = scopeOccurrenceParent(occurrence);
  }
  return uncarried(exhausted(hooks, ctx, raised, origin, null, state));
}

/**
 * `Signal.raise`. An Activity that raised the event (`origin.host`) is still running: its own boundaries are searched
 * first, and a catching one installs its variables through the Activity's frame before the Activity leaves with its
 * mapped Error-path outputs, as CIB sets them on the task's execution before destroying it
 * (`BpmnExceptionHandler.java:146-154`, CIB-EXT-0028). Otherwise the search goes on outward with the Activity still
 * standing, and it leaves where the search decides (`hostLeaves`). A catcher that continues at once carries the writes the
 * raise left unoffered (`Origin.offers`), and an interrupting one the micro-step's own (`carryUnoffered`, CIB-EXT-0028),
 * to its begin; the answer says whether one did (`uncarried`).
 */
export function raise(hooks: PropagationHooks, ctx: Ctx, raised: Raised, origin: Origin, state: State): Result<readonly [State, boolean]> {
  const own = ownStart(ctx, origin, state);
  const hostBoundaries = decidedOnly(origin, (scope) => origin.host !== null && exitOwner(state, scope)?.id === origin.host,
    (boundary) => boundary.id,
    ctxRunsAsInstance(ctx, state, origin.element, origin.scope) || own !== null ? [] : boundariesOf(ctx, origin.element));
  const caught = origin.host === null ? null : best(ctx, raised, (boundary) => boundary.subscription.trigger, hostBoundaries);
  if (caught !== null && origin.host !== null) {
    const written = hooks.mappedErrorOutputs(ctx, origin, lastWrites(caught[1]), state);
    if (!written.ok) return failedWith(written.failure);
    if (caught[0].envelope.asyncBefore) return uncarried(standCaught(hooks, ctx, caught[0], origin.scope, raisedLeave(origin.host, written.value)));
    const [carrying, carried] = carryUnoffered(written.value, origin.offers ?? []);
    return committed([boundaryFire(caught[0], null, null, origin.scope, [], carried, raisedLeave(origin.host, carrying)), true] as const);
  }
  return searchScopes(hooks, ctx, raised, origin, state, orderedSize(state.scopes) + 1, own ?? origin.scope);
}
