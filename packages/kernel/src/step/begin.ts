/**
 * Where a begin goes, transcribed from `Kernel/Step/Begin.lean`: the counter a begin request's occurrence numbers
 * on (`roleOf`), the feature it is handed to, or for a Multi-Instance body the Multi-Instance hook (`dispatch`), and
 * the occurrence a queued begin acts on (`beginActs`). Every begin, queued or deferred, reaches its feature through
 * `dispatch` (R-69).
 */
import {
  ElementTag, EventRoleTag, assertNever, elementEnvelope, elementHeader, programElement, type Element, type Envelope,
  type MultiInstance, type Program,
} from "../il/types.js";
import {
  ActivationRole, SemanticCause, activationRoleIsBody, continuationBody, semanticFailure, type BeginRequest, type Occurrence, type OccurrenceId, type Outcome,
  type StartTrigger, type State,
} from "../state.js";
import type { Ctx, Hooks, ScopeEntry } from "../hooks.js";

/** The loop characteristics of a body occurrence, read from any element's envelope. */
export function bodyLoop(element: Element, occurrence: Occurrence): readonly [Envelope, MultiInstance] | null {
  if (!activationRoleIsBody(occurrence.role)) return null;
  const envelope = elementEnvelope(element);
  return envelope === null || envelope.multiInstance === null ? null : [envelope, envelope.multiInstance];
}

function toElement(hooks: Hooks, ctx: Ctx, element: Element, occurrence: Occurrence, entry: ScopeEntry, trigger: StartTrigger, state: State): Outcome {
  switch (element.tag) {
    case ElementTag.Activity:
      return hooks.arriveActivity(ctx, element.header, element.payload, occurrence, state);
    case ElementTag.Scope:
      return hooks.arriveScope(ctx, element.header, element.payload, occurrence, entry, state);
    case ElementTag.Gateway:
      return hooks.arriveGateway(ctx, element.header, element.payload, occurrence, state);
    case ElementTag.Start:
      if (occurrence.incoming !== null) return semanticFailure(SemanticCause.Invariant, "flow-into-start-event");
      return hooks.arriveStart(ctx, element.header, element.payload, trigger, occurrence, state);
    case ElementTag.Event: {
      const { header, payload } = element;
      switch (payload.role.tag) {
        case EventRoleTag.Catch:
          return hooks.arriveCatch(ctx, header, payload, payload.role.subscription, occurrence, state);
        case EventRoleTag.Throw:
          return hooks.arriveThrow(ctx, header, payload, payload.role.record, occurrence, state);
        case EventRoleTag.LinkCatch:
        case EventRoleTag.LinkThrow:
          return hooks.arriveLink(ctx, header, payload, occurrence, state);
      }
      return assertNever(payload.role);
    }
  }
  return assertNever(element);
}

/**
 * Dispatch a begun occurrence to its element's feature. The body of a Multi-Instance element goes to the
 * Multi-Instance hook; each of its instances runs as an ordinary occurrence of the element.
 */
export function dispatch(hooks: Hooks, ctx: Ctx, occurrence: Occurrence, entry: ScopeEntry, trigger: StartTrigger, state: State): Outcome {
  const element = programElement(ctx.program, occurrence.element);
  if (element === null) return semanticFailure(SemanticCause.Invariant, "begin-without-element");
  const loop = bodyLoop(element, occurrence);
  if (loop !== null) return hooks.arriveMultiInstance(ctx, elementHeader(element), loop[0], loop[1], occurrence, state);
  return toElement(hooks, ctx, element, occurrence, entry, trigger, state);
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
