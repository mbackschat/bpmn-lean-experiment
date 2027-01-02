/**
 * Scopes: Sub-Processes, Transactions and Event Sub-Processes, transcribed from `Kernel/Feature/Scopes.lean`.
 *
 * Owns matching on `ScopeKind`. Entering a Scope evaluates its input mappings against the variables visible from the
 * parent occurrence and makes them the new occurrence's local variables; its begin then opens the Scope's boundaries and
 * Event Sub-Process starts (R-69), and its behaviour begins its start Event inside the occurrence. A re-entered Scope is a fresh occurrence with a
 * fresh activation and freshly evaluated locals.
 *
 * An idle Scope evaluates its output mappings against the variables visible inside the occurrence and completes through
 * the pipeline, which leaves the occurrence, writes the outputs from the parent outward and takes the Scope's outgoing
 * flows. A Transaction that completes normally completes like an embedded Sub-Process; its cancellation belongs to
 * `feature/propagation.ts` and `feature/compensation.ts`.
 */
import {
  ScopeKindTag,
  assertNever,
  elementActivity,
  elementBeginsImplicitly,
  elementHeader,
  elementScope,
  elementStart,
  programChildren,
  programStandsParent,
  type ElementId,
  type Header,
  type ScopePayload,
  type Subscription,
} from "../il/types.js";
import {
  FailureTag,
  SignalTag,
  WriteRule,
  beginRequest,
  committed,
  completeSignal,
  enterScope,
  recordOwned,
  failed,
  failedWith,
  leaveOutgoing,
  leaveRaised,
  signal,
  visible,
  compareScopeOccurrenceId,
  continuationBody,
  orderedHas,
  type Leave,
  InstanceStatus,
  type Occurrence,
  type OccurrenceId,
  type Outcome,
  type Result,
  type ScopeOccurrence,
  type ScopeOccurrenceId,
  type State,
  SemanticCause,
  semanticFailure,
  OutputsTag,
} from "../state.js";
import {
  clearInside, ctxEvaluateMappings, ctxInterruptInside, ctxInterruptionEndsInstance, ctxOutputReads, ctxPositionLe, hold,
  outsideContext, type Ctx, type ScopeEntry,
} from "../hooks.js";

/** `Ctx.eventStart`: the start subscription and interrupting flag of an Event Sub-Process. */
export function eventStart(payload: ScopePayload): readonly [Subscription, boolean] | null {
  const kind = payload.kind;
  switch (kind.tag) {
    case ScopeKindTag.EventSubProcess:
      return [kind.start, kind.interrupting];
    case ScopeKindTag.Embedded:
    case ScopeKindTag.Transaction:
      return null;
  }
  return assertNever(kind);
}

/**
 * The start Event that begins an occurrence of `scope`: the triggered start of an Event Sub-Process, the none start of
 * any other Scope.
 */
function innerStart(ctx: Ctx, scope: ElementId, payload: ScopePayload): ElementId | null {
  const starts = programChildren(ctx.program, scope).flatMap((child) => {
    const start = elementStart(child);
    return start === null ? [] : [start];
  });
  const kind = payload.kind;
  switch (kind.tag) {
    case ScopeKindTag.EventSubProcess:
      return starts.find(([, start]) => start.subscription !== null)?.[0].id ?? null;
    case ScopeKindTag.Embedded:
    case ScopeKindTag.Transaction:
      return starts.find(([, start]) => start.subscription === null)?.[0].id ?? null;
  }
  return assertNever(kind);
}

/**
 * The children that begin when a Scope without a start Event is entered (`elementBeginsImplicitly`). A Gateway or Event
 * among them is refused (`scope.implicitStart` at admission).
 */
function implicitStart(ctx: Ctx, scope: ElementId): Result<readonly ElementId[]> {
  const begun: ElementId[] = [];
  for (const child of programChildren(ctx.program, scope)) {
    if (!elementBeginsImplicitly(child)) continue;
    if (elementActivity(child) === null && elementScope(child) === null) return failed(FailureTag.Unsupported, "scope-implicit-start");
    begun.push(elementHeader(child).id);
  }
  return committed(begun);
}

/**
 * Enter the Scope's occurrence with its input mappings, read outside the Scope (`outsideContext`), as locals, answering the
 * scope occurrence it entered, or, where a
 * Data Association's source is unavailable, do what `unavailable` says. Its boundaries and Event Sub-Process starts are
 * opened by its begin after the entry (R-69, `step/begin.ts#scopeEntry`), its start Event begun by `behaveSubProcess`
 * after them.
 */
function enter(
  ctx: Ctx, header: Header, payload: ScopePayload, occurrence: Occurrence,
  unavailable: () => Result<readonly [State, ScopeOccurrenceId | null]>, state: State,
): Result<readonly [State, ScopeOccurrenceId | null]> {
  const locals = ctxEvaluateMappings(ctx, outsideContext(state, ctx.program, header.id, occurrence.scope), payload.envelope.inputs);
  if (!locals.ok) return failedWith(locals.failure);
  if (locals.value === null) return unavailable();
  return committed(enterScope(recordOwned(state, occurrence, locals.value), header.id, occurrence.scope, locals.value, occurrence.id));
}

/**
 * `Hooks.behaveSubProcess`: begin the entered Scope's start Event inside the scope occurrence `scope` it entered, the
 * reservation `entry.inner` for a triggered Event Sub-Process, or the children a Scope without a start Event begins.
 */
export function behaveSubProcess(
  ctx: Ctx, header: Header, payload: ScopePayload, entry: ScopeEntry, scope: ScopeOccurrenceId, state: State,
): Outcome {
  const start = innerStart(ctx, header.id, payload);
  if (start !== null) {
    return committed(signal(state, { tag: SignalTag.Begin, request: beginRequest({ element: start, scope, reserved: entry.inner }) }));
  }
  const begun = implicitStart(ctx, header.id);
  if (!begun.ok) return begun;
  if (begun.value.length === 0) return semanticFailure(SemanticCause.Invariant, "scope-without-start-event");
  return committed(begun.value.reduce(
    (current, element) => signal(current, { tag: SignalTag.Begin, request: beginRequest({ element, scope }) }), state));
}

/**
 * Lean's `heldStart`: an Event Sub-Process whose InputSet is unavailable at its trigger waits held on the state its
 * interruption made, which its release enters (R-24); the start Event's reservation goes with the hold, never carried
 * across a commit, so the release begins a fresh one. An interrupting one (`interrupts`) drops it here, by clearing its
 * scope occurrence once more of all but its own occurrence: queued, the cancellation would stand behind the work of a
 * caller's handler of the same Signal, which removes the called process and the reservation with it. An unbegun
 * reservation goes without a journal entry either way (`clearInside`, `cancelOccurrence`). Only a closed Timer hands a
 * non-interrupting one a reservation (`feature/subscriptions.ts#afterFiring`), as its input's first work, so nothing
 * stands ahead of the queued cancellation.
 */
function heldStart(ctx: Ctx, interrupts: boolean, occurrence: Occurrence, inner: OccurrenceId | null, state: State): State {
  if (inner === null) return hold(state, occurrence);
  if (interrupts) return hold(clearInside(state, ctxPositionLe(ctx, state), occurrence.scope, [occurrence.id]), occurrence);
  return signal(hold(state, occurrence), { tag: SignalTag.Cancel, occurrence: inner });
}

/**
 * `Hooks.enterSubProcess`: a Scope's occurrence began. An interrupting Event Sub-Process first withdraws the boundaries
 * of the Sub-Process whose scope occurrence it interrupts (`withdrawHost`, CIB-INT-0044), then clears that occurrence,
 * its other Event Sub-Process starts included (BPMN 2.0.2 §13.5.4), keeping its own occurrence and its start Event's
 * reservation. A triggered start's firing withdrew both already (`feature/subscriptions.ts#fireEventStart`); a start a
 * raised Error or Escalation begins (`feature/propagation.ts`) withdraws them here. Whether it interrupts is
 * `Ctx.eventStart`'s reading, never the IL's declared flag, which a Compensation start does not apply
 * (`feature/subscriptions.ts#startInterrupts`). Under `InterruptedScopeEnd.Terminated` the cleared
 * occurrence is marked, which is how the Sub-Process leaves once idle (`completeScope`). Where the handler's end ends the
 * instance (`ctxInterruptionEndsInstance`), the Error that began it is recorded with the clearing (`State.handledError`), so a
 * second such begin that clears the first handler replaces its Error too, whichever was raised first.
 */
export function enterSubProcess(
  ctx: Ctx, header: Header, payload: ScopePayload, occurrence: Occurrence, entry: ScopeEntry, state: State,
): Result<readonly [State, ScopeOccurrenceId | null]> {
  const kind = payload.kind;
  switch (kind.tag) {
    case ScopeKindTag.Embedded:
    case ScopeKindTag.Transaction:
      return enter(ctx, header, payload, occurrence, () => committed([hold(state, occurrence), null]), state);
    case ScopeKindTag.EventSubProcess: {
      if (occurrence.incoming !== null) return semanticFailure(SemanticCause.Invariant, "flow-into-event-subprocess");
      const read = ctx.eventStart(payload);
      if (read === null) return semanticFailure(SemanticCause.Invariant, "event-subprocess-without-start-reading");
      const keep = entry.inner === null ? [occurrence.id] : [occurrence.id, entry.inner];
      // An Event Sub-Process that stands its `asyncBefore` begins only in its job's run, behind the clearing its firing queued (R-06).
      const interrupts = read[1] && !programStandsParent(ctx.program, header.id);
      const cleared = interrupts
        ? ctxInterruptInside(ctx, occurrence.scope, keep, entry.handled, state) : state;
      return enter(ctx, header, payload, occurrence, () => committed([heldStart(ctx, interrupts, occurrence, entry.inner, cleared), null]), cleared);
    }
  }
  return assertNever(kind);
}

/**
 * How an idle Scope's owner leaves: by its outgoing flows, but an instance of a loop whose work an interrupting Event
 * Sub-Process ended as a terminated one, which its body counts and passes over (BPMN 2.0.2 §13.3.7).
 */
function leaveOf(owner: Occurrence, interrupted: boolean): Leave {
  return interrupted && continuationBody(owner.continuation) !== null ? leaveRaised : leaveOutgoing;
}

/**
 * An idle Scope completes through its owner, whose outputs `step/outputs.ts` resolves (`OutputsTag.Scope`). An
 * interrupting Event Sub-Process of the root whose end ends the instance (`ctxInterruptionEndsInstance`) then ends it:
 * failed with the Error it handled (`State.handledError`), else terminated (BPMN 2.0.2 §13.5.4, §13.2).
 */
export function completeScope(
  ctx: Ctx,
  _header: Header,
  payload: ScopePayload,
  scope: ScopeOccurrence,
  owner: Occurrence,
  state: State,
): Outcome {
  const interrupted = orderedHas(state.interrupted, scope.id, compareScopeOccurrenceId);
  const left = signal(state, completeSignal(owner.id, leaveOf(owner, interrupted), { tag: OutputsTag.Scope, scope: scope.id },
    WriteRule.Outward));
  if (ctx.eventStart(payload)?.[1] !== true || !ctxInterruptionEndsInstance(ctx, owner.scope)) return committed(left);
  const failure = state.handledError;
  const status = failure === null ? InstanceStatus.Terminated : InstanceStatus.Failed;
  return committed(signal(left, { tag: SignalTag.EndInstance, status, failure }));
}
