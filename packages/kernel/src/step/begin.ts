/**
 * The begin pipeline, transcribed from `Kernel/Step/Begin.lean`: what a begin makes of its occurrence, in R-69's stage
 * order. The counter it numbers on (`roleOf`), the feature it is handed to, or for a Multi-Instance body the
 * Multi-Instance feature (`dispatch`), and, for the families whose entry creates subscriptions, the stages of the
 * begin's own micro-step: the entry (`Hooks.enterActivity`, `Hooks.enterSubProcess`, `Hooks.enterBody`), an Event
 * Sub-Process start's values (`writeStart`), the offer of the writes made so far to the items already open
 * (`offerBegun`), the opening of every subscription the entry created with its first Conditional evaluation
 * (`Hooks.armBegun`), and the behaviour, which runs only while no firing of that evaluation interrupts the occurrence
 * (`afterEntry`). The start listeners' stage is empty: the kernel admits no listener. Every begin, queued, deferred or a
 * held occurrence's release (`step/release.ts#rearrive`), runs through it, and so does a staged instance's release
 * (R-01), whose staging opened nothing. The one module besides `step.ts` that calls pipeline hooks (`Hooks.writeOutputs`,
 * `Hooks.written`, guard 17).
 */
import {
  ElementTag, EventRoleTag, assertNever, elementEnvelope, elementHeader, programElement, programSourceType,
  type ActivityPayload, type Element, type Envelope, type GatewayPayload, type Header, type MultiInstance, type Program,
  type ScopePayload, type StartPayload,
} from "../il/types.js";
import {
  ActivationRole, SemanticCause, WriteRule, activationRoleIsBody, beginOccurrence, committed, continuationBody, failedWith,
  localScope, root, scopeOf, semanticFailure, type BeginRequest, type Binding, type Occurrence, type OccurrenceId,
  type Outcome, type ScopeOccurrenceId, type StartTrigger, type State,
} from "../state.js";
import type { Ctx, Hooks, ScopeEntry } from "../hooks.js";
import { deferred } from "./jobs.js";
import { requireScope } from "./stale.js";

/** The loop characteristics of a body occurrence, read from any element's envelope. */
export function bodyLoop(element: Element, occurrence: Occurrence): readonly [Envelope, MultiInstance] | null {
  if (!activationRoleIsBody(occurrence.role)) return null;
  const envelope = elementEnvelope(element);
  return envelope === null || envelope.multiInstance === null ? null : [envelope, envelope.multiInstance];
}

/**
 * An Event Sub-Process start's values (`BeginRequest.writes`), written outward from the scope occurrence its begun
 * occurrence `occurrence` entered, never from the parent, so a name the Event Sub-Process declares an item for lands in
 * that item (BPMN 2.0.2 §10.4.2), any other at its nearest owner, as CIB's `setVariables` on the parent's execution does
 * (CIB-EXT-0025). They are written in the begin's own micro-step, after an interrupting start's clearing and the entry,
 * before the subscriptions the entry created are opened (R-69, D5: CIB sets the payload before it creates the scope,
 * `PvmExecutionImpl.java:856-874`). The entered scope occurrence exists because admission refuses a looping Event
 * Sub-Process (`scope.multiInstance`) under every profile (CIB-LIM-0174); `start-writes-without-scope` is therefore
 * unreachable.
 */
export function writeStart(hooks: Hooks, ctx: Ctx, occurrence: OccurrenceId, writes: readonly Binding[], state: State): Outcome {
  if (writes.length === 0) return committed(state);
  const scope = localScope(state, occurrence);
  return scope === null ? semanticFailure(SemanticCause.Invariant, "start-writes-without-scope") : hooks.writeOutputs(ctx, scope, writes, WriteRule.Outward, state);
}

/**
 * Lean's `offerBegun`, R-69's stage 4a: offer the micro-step's writes no stage offered yet, an Event Sub-Process's start
 * values among them (`writeStart`), to the open Conditional items (`Hooks.written`), and mark them offered
 * (`Draft.offered`), so `step.ts#conclude` does not offer them again. It runs before the begin opens its own items, which
 * see those writes at their first evaluation instead (`Hooks.armBegun`): a write is offered only to the items open when
 * it was made. CIB dispatches the variable events it delayed to the Conditionals outside the begun scope, skipped as
 * starting, before it evaluates the begun scope's own (`PvmExecutionImpl.java:2215-2223`). The releases those writes make
 * stay `conclude`'s (`queueReleases`), which reads every write.
 */
export function offerBegun(hooks: Hooks, ctx: Ctx, state: State): Outcome {
  const offered = hooks.written(ctx, state.writes.slice(state.draft.offered), state);
  if (!offered.ok) return offered;
  return committed({ ...offered.value, draft: { ...offered.value.draft, offered: state.writes.length } });
}

/**
 * Stages 2 to 5 of a begin whose entry proceeded: offer the writes made so far to the items already open (stage 4a,
 * `offerBegun`); open the begun occurrence's boundaries when `boundaries` asks and the Event Sub-Process starts of the
 * scope occurrence `opened` its entry entered, evaluating their Conditionals once (stages 2 and 4b, `Hooks.armBegun`);
 * then the behaviour `behave`, unless a firing of that evaluation interrupts the occurrence
 * (`PvmAtomicOperationActivityExecute.java:42-61`). A stage-4a firing is queued, and its removal behind it, so it
 * suppresses no behaviour. With nothing to open the behaviour runs on the entered state, and `step.ts#conclude` offers
 * the writes.
 */
export function afterEntry(
  hooks: Hooks, ctx: Ctx, occurrence: Occurrence, boundaries: boolean, opened: ScopeOccurrenceId | null,
  behave: (state: State) => Outcome, state: State,
): Outcome {
  if (!boundaries && opened === null) return behave(state);
  const offered = offerBegun(hooks, ctx, state);
  if (!offered.ok) return offered;
  const armed = hooks.armBegun(ctx, occurrence, boundaries, opened, offered.value);
  if (!armed.ok) return failedWith(armed.failure);
  const [after, interrupted] = armed.value;
  return interrupted ? committed(after) : behave(after);
}

/**
 * Whether a begin opens the boundaries of an occurrence whose element carries `envelope`: any it declares, but on a
 * Multi-Instance instance, whose boundaries are its body's.
 */
export function opensBoundaries(envelope: Envelope): boolean {
  return envelope.boundaries.length > 0 && envelope.multiInstance === null;
}

/**
 * Whether a start Event begun in the standing scope occurrence `scope` starts its instance: one begun in the root or a
 * called root, whose Event Sub-Process starts CIB's `PvmAtomicOperationProcessStart` opens and evaluates
 * (`dispatchEvent(null)`) before it runs the start Event, and runs it only while no firing affected the instance (lines
 * 62-77). Only an instance's start begins a start Event there: an Event Sub-Process's or a Sub-Process's lies in the
 * scope occurrence its begin entered.
 */
export function startsInstance(state: State, scope: ScopeOccurrenceId): boolean {
  const entry = scopeOf(state, scope);
  return entry !== null && (entry.id === root || entry.calledInstance !== null);
}

/**
 * The begin of a start Event's occurrence: for an instance's start, `afterEntry` over the root's Event Sub-Process starts
 * with the start Event's arrival as its behaviour; any other start Event arrives at once.
 */
export function beginStart(
  hooks: Hooks, ctx: Ctx, header: Header, payload: StartPayload, trigger: StartTrigger, occurrence: Occurrence, state: State,
): Outcome {
  return afterEntry(hooks, ctx, occurrence, false, startsInstance(state, occurrence.scope) ? occurrence.scope : null,
    (current) => hooks.arriveStart(ctx, header, payload, trigger, occurrence, current), state);
}

/**
 * The begin of a Gateway occurrence: its arrival, then, for an Event-Based Gateway, `afterEntry` over its arms with no
 * behaviour left (CIB creates the arms' subscriptions as the gateway's activity starts and evaluates their Conditionals
 * in `PvmAtomicOperationActivityExecute`; `EventBasedGatewayActivityBehavior.execute` does nothing).
 */
export function beginGateway(hooks: Hooks, ctx: Ctx, header: Header, payload: GatewayPayload, occurrence: Occurrence, state: State): Outcome {
  const arrived = hooks.arriveGateway(ctx, header, payload, occurrence, state);
  if (!arrived.ok) return failedWith(arrived.failure);
  const [after, arms] = arrived.value;
  return afterEntry(hooks, ctx, occurrence, arms, null, committed, after);
}

/**
 * The begin of an Activity occurrence of any work kind: its entry, then, unless held, `afterEntry` over its boundaries
 * with its behaviour (CIB's `PvmAtomicOperationActivityExecute` runs for every activity behaviour).
 */
export function beginActivity(hooks: Hooks, ctx: Ctx, header: Header, payload: ActivityPayload, occurrence: Occurrence, state: State): Outcome {
  const entry = hooks.enterActivity(ctx, header, payload, occurrence, state);
  if (!entry.ok) return failedWith(entry.failure);
  const [entered, inputs] = entry.value;
  if (inputs === null) return committed(entered);
  return afterEntry(hooks, ctx, occurrence, opensBoundaries(payload.envelope), null,
    (current) => hooks.behaveActivity(ctx, header, payload, occurrence, inputs, state, current), entered);
}

/**
 * The begin of a Scope occurrence: its entry, an Event Sub-Process start's values (`writeStart`), then `afterEntry` over
 * its boundaries and the starts of the scope occurrence it entered, with its behaviour.
 */
export function beginScope(
  hooks: Hooks, ctx: Ctx, header: Header, payload: ScopePayload, occurrence: Occurrence, entry: ScopeEntry,
  writes: readonly Binding[], state: State,
): Outcome {
  const entered = hooks.enterSubProcess(ctx, header, payload, occurrence, entry, state);
  if (!entered.ok) return failedWith(entered.failure);
  const [after, scope] = entered.value;
  if (scope === null) return committed(after);
  const written = writeStart(hooks, ctx, occurrence.id, writes, after);
  if (!written.ok) return written;
  return afterEntry(hooks, ctx, occurrence, opensBoundaries(payload.envelope), scope,
    (current) => hooks.behaveSubProcess(ctx, header, payload, entry, scope, current), written.value);
}

/**
 * The begin of a Multi-Instance body: its entry, then `afterEntry` over its boundaries, with its count read and its
 * instances' begins as its behaviour. Its body scope occurrence has no Event Sub-Process starts of its own: each
 * instance's are opened by the instance's begin.
 */
export function beginBody(
  hooks: Hooks, ctx: Ctx, header: Header, envelope: Envelope, loop: MultiInstance, occurrence: Occurrence, state: State,
): Outcome {
  const entered = hooks.enterBody(ctx, header, envelope, loop, occurrence, state);
  if (!entered.ok) return failedWith(entered.failure);
  const [after, scope] = entered.value;
  if (scope === null) return committed(after);
  return afterEntry(hooks, ctx, occurrence, envelope.boundaries.length > 0, null,
    (current) => hooks.behaveBody(ctx, header, envelope, loop, occurrence, scope, current), after);
}

function toElement(
  hooks: Hooks, ctx: Ctx, element: Element, occurrence: Occurrence, entry: ScopeEntry, trigger: StartTrigger,
  writes: readonly Binding[], written: (arrived: () => Outcome) => Outcome, state: State,
): Outcome {
  switch (element.tag) {
    case ElementTag.Activity:
      return written(() => beginActivity(hooks, ctx, element.header, element.payload, occurrence, state));
    case ElementTag.Scope:
      return beginScope(hooks, ctx, element.header, element.payload, occurrence, entry, writes, state);
    case ElementTag.Gateway:
      return written(() => beginGateway(hooks, ctx, element.header, element.payload, occurrence, state));
    case ElementTag.Start:
      if (occurrence.incoming !== null) return semanticFailure(SemanticCause.Invariant, "flow-into-start-event");
      return written(() => beginStart(hooks, ctx, element.header, element.payload, trigger, occurrence, state));
    case ElementTag.Event: {
      const { header, payload } = element;
      const role = payload.role;
      switch (role.tag) {
        case EventRoleTag.Catch:
          return written(() => hooks.arriveCatch(ctx, header, payload, role.subscription, occurrence, state));
        case EventRoleTag.Throw:
          return written(() => hooks.arriveThrow(ctx, header, payload, role.record, occurrence, state));
        case EventRoleTag.LinkCatch:
        case EventRoleTag.LinkThrow:
          return written(() => hooks.arriveLink(ctx, header, payload, occurrence, state));
      }
      return assertNever(role);
    }
  }
  return assertNever(element);
}

/**
 * Dispatch a begun occurrence to its element's feature, through the begin pipeline for an Activity, a Scope and a
 * Multi-Instance body; each instance of a body runs as an ordinary occurrence of the element. A begin of any other family
 * carries no start values: only an Event Sub-Process's begin does (`feature/subscriptions.ts#fireEventStart`), so one
 * elsewhere is the invariant failure `writeStart` would raise.
 */
export function dispatch(
  hooks: Hooks, ctx: Ctx, occurrence: Occurrence, entry: ScopeEntry, trigger: StartTrigger, writes: readonly Binding[], state: State,
): Outcome {
  const written = (arrived: () => Outcome): Outcome =>
    writes.length === 0 ? arrived() : semanticFailure(SemanticCause.Invariant, "start-writes-without-scope");
  const element = programElement(ctx.program, occurrence.element);
  if (element === null) return semanticFailure(SemanticCause.Invariant, "begin-without-element");
  const loop = bodyLoop(element, occurrence);
  if (loop !== null) return written(() => beginBody(hooks, ctx, elementHeader(element), loop[0], loop[1], occurrence, state));
  return toElement(hooks, ctx, element, occurrence, entry, trigger, writes, written, state);
}

/** The counter an occurrence numbers under: a Multi-Instance Activity's body apart from its instances. */
export function roleOf(program: Program, request: BeginRequest): ActivationRole {
  const element = programElement(program, request.element);
  const loops = (element === null ? null : elementEnvelope(element))?.multiInstance != null;
  return continuationBody(request.continuation) === null && loops ? ActivationRole.MultiInstanceBody : ActivationRole.Element;
}

/**
 * Lean's `Step.beginActs`: the occurrence a begin acts on (`SignalRun.acts`). A staged instance's release (R-01) begins
 * its reservation where it stands, as a completion completes its occurrence, so it runs only while that reservation
 * stands (`gone` in `step/stale.ts`); any other begin acts on none, beginning a reservation it names where it finds it, or
 * a fresh occurrence (`beginOccurrence`).
 */
export function beginActs(request: BeginRequest): readonly OccurrenceId[] {
  return continuationBody(request.continuation) !== null && request.reserved !== null ? [request.reserved] : [];
}

/** Begin the occurrence `request` names and run its begin pipeline (`dispatch`). */
export function begin(hooks: Hooks, ctx: Ctx, request: BeginRequest, state: State): Outcome {
  const sourceType = programSourceType(ctx.program, request.element);
  if (sourceType === null) return semanticFailure(SemanticCause.Invariant, "begin-without-element");
  const missing = requireScope(state, request.scope);
  if (missing !== null) return missing;
  const [begun, occurrence] = beginOccurrence(state, request, roleOf(ctx.program, request), sourceType);
  return deferred(ctx.program, begun, dispatch(hooks, ctx, occurrence, { inner: request.inner }, request.trigger, request.writes, begun));
}
