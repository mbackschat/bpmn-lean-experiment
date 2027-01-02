/**
 * Flow: the Inclusive join's reach, transcribed from `Kernel/Feature/Flow/Reach.lean`.
 *
 * Whether a token still upstream in a scope occurrence can reach an empty incoming flow of an Inclusive join (BPMN 2.0.2
 * §13.4.3, Table 13.3): the flows each position continues on (`successors`, `leaving`, Links included), the search over
 * them (`reaches`), and the positions a join reads off the reach index (`positions`). Part of `feature/flow.ts`.
 */
import {
  InclusiveJoinReach,
  assertNever,
  elementEnvelope,
  elementEvent,
  elementIncoming,
  elementOutgoing,
  eventPayloadLinkCatch,
  eventPayloadLinkThrow,
  programBoundary,
  programElement,
  programSiblings,
  programTarget,
  type Element,
  type ElementId,
  type EventPayload,
  type FlowId,
  type Header,
  type Program,
} from "../../il/types.js";
import { type ReachKey, reachKeyParts, reachKeys, ReachKeyTag, type ScopeOccurrenceId, type State } from "../../state.js";
import { type Ctx } from "../../hooks.js";

/**
 * The flows a position held by `element` continues on: its outgoing flows and, under the standards reach, its Boundary
 * Events' flows, since an attached Event can still fire (BPMN 2.0.2 §10.5.4); CIB's `isReachable` follows outgoing
 * transitions only (CIB-INT-0020).
 */
function leaving(ctx: Ctx, element: Element): readonly FlowId[] {
  const envelope = elementEnvelope(element);
  if (envelope === null) return elementOutgoing(element);
  switch (ctx.program.options.inclusiveJoinReach) {
    case InclusiveJoinReach.WithBoundaries:
      return [...envelope.outgoing, ...envelope.boundaries.flatMap((boundary) => boundary.outgoing)];
    case InclusiveJoinReach.OutgoingOnly:
      return envelope.outgoing;
  }
  return assertNever(ctx.program.options.inclusiveJoinReach);
}

/** The Link catch Events named `name` on the level of `header`'s element. */
export function linkCatches(program: Program, header: Header, name: string): readonly (readonly [Header, EventPayload])[] {
  return programSiblings(program, header).flatMap((element) => {
    const event = elementEvent(element);
    return event !== null && eventPayloadLinkCatch(event[1]) === name ? [event] : [];
  });
}

/** The flows a token continues on after reaching `element`; a throwing Link continues at its catching Links. */
function successors(ctx: Ctx, element: Element): readonly FlowId[] {
  const event = elementEvent(element);
  const name = event === null ? null : eventPayloadLinkThrow(event[1]);
  if (event === null || name === null) return leaving(ctx, element);
  return linkCatches(ctx.program, event[0], name).flatMap(([, payload]) => payload.outgoing);
}

/** The flows a position of `element` continues on: its successors, none when the program declares no such element (Lean's
 * `(ctx.program.element? element).map (successors ctx)`). */
function successorsOf(ctx: Ctx, element: ElementId): readonly FlowId[] {
  const found = programElement(ctx.program, element);
  return found === null ? [] : successors(ctx, found);
}

/**
 * The flows a token on `flow` continues on in the reach query: none past the join `gateway`, and none after a flow the
 * program does not declare.
 */
function reachNext(ctx: Ctx, gateway: ElementId, flow: FlowId): readonly FlowId[] {
  const target = programTarget(ctx.program, flow);
  return target === null || target === gateway ? [] : successorsOf(ctx, target);
}

/**
 * Whether a token on one of `start` can reach one of `targets` without passing through `gateway`: the search of
 * `Feature.Flow.reachSearch`, which expands each declared flow once and needs no fuel, so a duplicate start entry costs
 * one membership test and the answer depends only on the members of `start` (DC3).
 */
export function reaches(ctx: Ctx, gateway: ElementId, targets: readonly FlowId[], start: readonly FlowId[]): boolean {
  const declared = new Set(ctx.program.flows.map((flow) => flow.id));
  const seen = new Set<FlowId>();
  const frontier = [...start];
  for (let index = 0; index < frontier.length; index += 1) {
    const flow = frontier[index] as FlowId;
    if (targets.includes(flow)) return true;
    if (seen.has(flow) || !declared.has(flow)) continue;
    seen.add(flow);
    frontier.push(...reachNext(ctx, gateway, flow));
  }
  return false;
}

/**
 * Lean's `positionFlows`: the flows a position held at `id` continues on: at `gateway` itself, the join whose reach is asked,
 * the join's own incoming flows, as CIB reads an execution standing at the join as one that can reach it (`isReachable` of
 * an activity and itself, `InclusiveGatewayActivityBehavior.java:141-143`), which only a job at the join is, its `asyncBefore`
 * job waiting with the arrival (R-36); at any other element its successors; at a boundary, which only the boundary's
 * `finish` job holds (`openItemPositionElement`), the boundary's own flows, none. An `after` job stands on its flow
 * (`openItemReachKey`).
 */
function positionFlows(ctx: Ctx, gateway: ElementId, id: ElementId): readonly FlowId[] {
  if (id === gateway) {
    const join = programElement(ctx.program, gateway);
    return join === null ? [] : elementIncoming(join);
  }
  const found = programElement(ctx.program, id);
  if (found !== null) return successors(ctx, found);
  return programBoundary(ctx.program, id)?.[1].outgoing ?? [];
}

/**
 * Lean's `reachFlows`: the flows a position of key `key` continues on: a flow its own, an element or boundary as
 * `positionFlows` reads it, and a parked arrival its flow target's successors, none when that is `gateway`, the join whose
 * reach is asked.
 */
function reachFlows(ctx: Ctx, gateway: ElementId, key: ReachKey): readonly FlowId[] {
  const [tag, name] = reachKeyParts(key);
  switch (tag) {
    case ReachKeyTag.Flow:
      return [name as FlowId];
    case ReachKeyTag.Element:
      return positionFlows(ctx, gateway, name as ElementId);
    case ReachKeyTag.Parked:
      return reachNext(ctx, gateway, name as FlowId);
  }
  return assertNever(tag);
}

/**
 * The flows from which the remaining work of scope occurrence `scope` continues, excluding the tokens parked at
 * `gateway`: queued tokens, the elements of open items and child scope occurrences, tokens parked at other joins, the
 * held occurrences and the compensation runs' resumes, by the flows each continues on. Read off the reach indexes
 * (`State.reachIn` and `Compensations.resumes`, DC21), so one read costs the scope occurrence's distinct position keys,
 * not its positions. A passive item keeps nothing alive and is no position; an attached item, a boundary's or an
 * Event-Based Gateway arm's subscription, is a position of its host (`openItemPositionElement`), which covers a boundary's
 * flows as far as `leaving` follows them.
 */
export function positions(ctx: Ctx, state: State, gateway: ElementId, scope: ScopeOccurrenceId): readonly FlowId[] {
  return [...reachKeys(state.reachIn, scope), ...reachKeys(state.slots.compensation.resumes, scope)].flatMap((key) => reachFlows(ctx, gateway, key));
}
