/**
 * Flow: starts, gateways and Links, transcribed from `Kernel/Feature/Flow.lean`.
 *
 * Owns matching on `GatewayKind` and `Leave`, and is the only module that adds flow tokens (guard 17): every
 * occurrence leaves through `outflow`. Gateway semantics follow BPMN 2.0.2 §13.4:
 *
 * - Exclusive (§13.4.2): the first true candidate in document order, else the default.
 * - Parallel (§13.4.1): a gateway with more than one incoming flow waits until every incoming flow holds a token in the
 *   same scope occurrence, consumes one token from each and emits on every outgoing flow.
 * - Inclusive (§13.4.3): a join fires once at least one incoming flow holds a token and no token still upstream in the
 *   same scope occurrence can reach an incoming flow that holds none; it consumes one token from each filled flow. A
 *   split takes every true candidate, else the default.
 * - Event-Based (§13.4.4): the gateway's occurrence stays open and its begin opens the arms
 *   (`step/begin.ts#gatewayEntry`); the arm that fires completes it.
 *
 * Each token that reaches a join is its own occurrence, parked in `state.slots.parked` until the join fires; then every
 * consumed occurrence completes, one with the outgoing flows and the others with none, since a join ends one activity
 * instance per joined execution (CIB `ParallelGatewayActivityBehavior`, `PvmExecutionImpl.leaveActivityViaTransitions`).
 * An element's own selection (`ownFlows`) is an inclusive choice over its outgoing flows, which only an Activity's or a
 * Scope's may condition. A diverging gateway or an Activity that finds no outgoing flow rolls the command back.
 *
 * A parked Inclusive join also fires when no token arrives at it: Table 13.3 activates it by the state, and `settle`
 * offers the parked joins again once the closure is otherwise quiescent (`readyJoins` in `step/offer.ts`). Under
 * `BranchSchedule.orderInvariant` every join, Parallel and Inclusive, fires only there, as the join slot's own unit
 * (DC16): an arrival only parks, so which arrivals a firing consumes never depends on the order the closure ran them in.
 */
import { programJobPrioritySource,
  BranchSchedule,
  ConditionOrder,
  GatewayKindTag,
  ValueTag,
  assertNever,
  elementEnvelope,
  elementBodyStanding,
  elementDeclares,
  elementHeader,
  elementIsCompensationActivity,
  elementJobAfter,
  elementJobBefore,
  elementOutgoing,
  eventPayloadLinkThrow,
  programBoundary,
  programElement,
  programFlow,
  programOutgoing,
  programTarget,
  compareStrings,
  type Element,
  type ElementId,
  type EventPayload,
  type FlowId,
  type GatewayPayload,
  type Header,
} from "../il/types.js";
import {
  FailureTag,
  LeaveTag,
  SignalTag,
  WriteRule,
  committed,
  completeSignal,
  emit,
  failed,
  failedWith,
  leaveFlows,
  leaveOutgoing,
  signal,
  type EvalContext,
  type Issue,
  type Leave,
  type Occurrence,
  type Outcome,
  type Parked,
  type Result,
  type ScopeOccurrenceId,
  type State,
  SemanticCause,
  semanticFailure, type OccurrenceId, parkedLeastBy, orderedHas, compareOccurrenceId,
  occurrenceIdParts, ownScope, orderedGet, compareScopeOccurrenceId, reachKey, ReachKeyTag,
  requested,
  ItemSiteTag,
  JobPhaseTag,
  OpenKindTag,
  childrenOf,
  openSubscription,
  sourceTabled,
  jobPhaseView,
  type JobPhase,
  activationRoleIsBody,
  activationRoleIsElement,
  outputValues,
  type FlowSource,
} from "../state.js";
import { EvaluationTag, TakeOrder, ctxPositionLe, ctxRerunsOutputs, evalContext, jobPriority, type Ctx } from "../hooks.js";
import { park, unpark } from "../state/summarized.js";
import { committedParked, freshParked, leastParked } from "../state/tree.js";
import { linkCatches, positions, reaches } from "./flow/reach.js";

function signalComplete(state: State, id: OccurrenceId, leave: Leave): State {
  return signal(state, completeSignal(id, leave, outputValues([]), WriteRule.Outward));
}

/**
 * A candidate's condition, read from its Sequence Flow; an unconditioned candidate holds. A failing or non-Boolean
 * condition rolls the command back, as CIB's `UelExpressionCondition` does (CIB-OP-0004); Simple Boolean never fails.
 */
function condition(ctx: Ctx, context: EvalContext, candidate: FlowId): Result<boolean> {
  const flow = programFlow(ctx.program, candidate);
  if (flow === null) return semanticFailure(SemanticCause.Invariant, "gateway-candidate-without-flow");
  if (flow.condition === null) return committed(true);
  const evaluation = ctx.evaluate(context, flow.condition);
  switch (evaluation.tag) {
    case EvaluationTag.Value: {
      const result = evaluation.result;
      switch (result.tag) {
        case ValueTag.Bool:
          return committed(result.value);
        case ValueTag.Double:
        case ValueTag.Date:
          // dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
          return failed(FailureTag.Unsupported, "value-kind");
        case ValueTag.Null:
        case ValueTag.Int:
        case ValueTag.Decimal:
        case ValueTag.String:
        case ValueTag.StringList:
        case ValueTag.List:
        case ValueTag.Map:
        case ValueTag.Opaque:
          return failed(FailureTag.RolledBack, "condition-not-boolean");
      }
      return assertNever(result);
    }
    case EvaluationTag.Failure:
      return failed(FailureTag.RolledBack, evaluation.code);
    case EvaluationTag.Unsupported:
      return failed(FailureTag.Unsupported, evaluation.code);
    case EvaluationTag.Request:
      return requested(evaluation.request);
  }
  return assertNever(evaluation);
}

/** The candidates whose condition holds, in order; the first failure stops the filter. */
function holding(ctx: Ctx, context: EvalContext, candidates: readonly FlowId[], firstOnly: boolean): Result<readonly FlowId[]> {
  const chosen: FlowId[] = [];
  for (const candidate of candidates) {
    const held = condition(ctx, context, candidate);
    if (!held.ok) return failedWith(held.failure);
    if (held.value) {
      chosen.push(candidate);
      if (firstOnly) break;
    }
  }
  return committed(chosen);
}

/**
 * The flows an inclusive choice takes: every candidate whose condition holds, else the default; with neither the command
 * rolls back with `noFlow`. A choice without candidates takes all of `outgoing`, which are unconditioned.
 */
function inclusiveChoice(
  ctx: Ctx,
  context: EvalContext,
  candidates: readonly FlowId[],
  fallback: FlowId | null,
  outgoing: readonly FlowId[],
  noFlow: string,
): Result<readonly FlowId[]> {
  if (candidates.length === 0) return committed(outgoing);
  const chosen = holding(ctx, context, candidates, false);
  if (!chosen.ok || chosen.value.length > 0) return chosen;
  return fallback === null ? failed(FailureTag.RolledBack, noFlow) : committed([fallback]);
}

/**
 * The flows an element's own selection takes. Several outgoing flows of an Activity form a parallel split, conditioned
 * ones an inclusive split, and a mix of both (BPMN 2.0.2 §13.3.1, Figure 13.1): every flow whose condition holds or that
 * has none, the default only when no other flow is taken (§10.3.1 `default`), and, when it takes none, Table 13.3's
 * exception, read as a rollback (CIB-INT-0012; CIB `BpmnActivityBehavior#performOutgoingBehavior`). Admission puts
 * conditions and a default only on Activities' and Scopes' flows, so every other element takes all its flows.
 */
function ownFlows(ctx: Ctx, element: Element, context: EvalContext): Result<readonly FlowId[]> {
  const fallback = elementEnvelope(element)?.defaultFlow ?? null;
  const outgoing = elementOutgoing(element);
  return inclusiveChoice(ctx, context, outgoing.filter((flow) => flow !== fallback), fallback, outgoing, "activity-no-outgoing-flow");
}

/**
 * Lean's `lastFirst`: whether a leave of `takes` flows takes them last first (`Ctx.takeOrder`): an `Undecided` order is
 * refused once it has two or more takes to order, and decides nothing for one.
 */
function lastFirst(order: TakeOrder, takes: number): Result<boolean> {
  switch (order) {
    case TakeOrder.Declared:
      return committed(false);
    case TakeOrder.LastFirst:
      return committed(true);
    case TakeOrder.Undecided:
      // dynamic-only(mechanism CIB-EXT-0027): which resumption a leave descends from is known only in the run
      return takes <= 1 ? committed(false) : failed(FailureTag.Unsupported, "take-order-undecided");
  }
  return assertNever(order);
}

/** Lean's `taking`: `items` in the order a leave takes them, reversed when it takes its flows last first. */
function taking<T>(last: boolean, items: readonly T[]): readonly T[] {
  return last ? [...items].reverse() : items;
}

/**
 * The order a split's tokens are queued in. `Step.settle` takes the newest token first under
 * `BranchSchedule.declarationDepthFirst`, so flows taken in declaration order are queued reversed and the first-declared
 * branch runs first, each to its next wait, join or end, as CIB reverses its outgoing executions for a LIFO queue
 * (CIB-OP-0016); flows taken last first are queued as declared, so the last-declared branch runs first, as CIB's takes
 * at a command's top each run their branch before the next take (CIB-EXT-0027).
 */
function queued(ctx: Ctx, last: boolean, flows: readonly FlowId[]): readonly FlowId[] {
  switch (ctx.program.options.branchSchedule) {
    case BranchSchedule.OrderInvariant:
      return flows;
    case BranchSchedule.DeclarationDepthFirst:
      return taking(!last, flows);
  }
  return assertNever(ctx.program.options.branchSchedule);
}

/**
 * Whether `occurrence`, leaving by no flow, ends its instance by a rerun CIB rolls back (`ctxRerunsOutputs`): its
 * element has no outgoing flow, as CIB's `end(true)` requires (`BpmnActivityBehavior.java:118-126`).
 */
function endsByRerun(ctx: Ctx, occurrence: Occurrence, state: State): boolean {
  const element = programElement(ctx.program, occurrence.element);
  return element !== null && elementOutgoing(element).length === 0 &&
    ctxRerunsOutputs(ctx, state, occurrence.element, occurrence.scope, occurrence.id);
}

/** The source a job at `phase` persists on its anchor (`openJob`): `source` for one that releases a flow, none for any other. */
export function jobSource(source: FlowSource | null, phase: JobPhase): FlowSource | null {
  return jobPhaseView(phase).flow === null ? null : source;
}

/**
 * Lean's `openJob`: the job of an asynchronous continuation of `element` in `scope` at `phase` (PLAN:J design D), a
 * subscription on the element's job counter, due on arrival as CIB creates it without a due date. The element is one the
 * scope occurrence's level declares, or a boundary of one, which leaves in its host's scope occurrence, never the host's
 * own (R-36's D9), each read off the element the program finds under the child's identity, as every other reading of a
 * boundary's host. Any other is an invariant failure, never a job placed elsewhere. A job that releases a flow persists
 * `source` on its anchor (`released`), which the token its run releases names (`leaveSource`, R-18's A1); a source the
 * commit could not number (`sourceTabled`) is an invariant failure.
 */
function openJob(
  ctx: Ctx, scope: ScopeOccurrenceId, source: FlowSource | null, state: State, element: ElementId, phase: JobPhase,
): Outcome {
  const declares = (child: Element): boolean => {
    const found = programElement(ctx.program, elementHeader(child).id);
    return found !== null && elementDeclares(found, element);
  };
  if (!childrenOf(state, ctx.program, scope).some(declares)) return semanticFailure(SemanticCause.Invariant, "job-unplaced");
  const released = jobSource(source, phase);
  if (released !== null && !sourceTabled(state, released)) return semanticFailure(SemanticCause.Invariant, "job-source-unnumbered");
  const priority = jobPriority(ctx, evalContext(state, ctx.program, scope), programJobPrioritySource(ctx.program, element, false));
  if (!priority.ok) return failedWith(priority.failure);
  const detail = {
    phase, dueMs: state.logicalTimeMs, retries: null, failures: 0, ...(priority.value === null ? {} : { priority: priority.value }),
    cancellable: false, incidentHeld: false,
  };
  return committed(openSubscription(state, { tag: OpenKindTag.Job, detail }, element, scope, { tag: ItemSiteTag.Job }, released)[0]);
}

/** Open the jobs `jobs` one after another, stopping at the first failure. */
function openJobs(
  ctx: Ctx, scope: ScopeOccurrenceId, source: FlowSource | null, state: State, jobs: readonly (readonly [ElementId, JobPhase])[],
): Outcome {
  let current = state;
  for (const [element, phase] of jobs) {
    const opened = openJob(ctx, scope, source, current, element, phase);
    if (!opened.ok) return opened;
    current = opened.value;
  }
  return committed(current);
}

/**
 * Lean's `leavesByJobs`: whether `occurrence` leaves by its `asyncAfter` jobs: an occurrence of an element's own counter
 * whose element stands them, a looping element's Multi-Instance body, which its marks stand at, and any other element's
 * own, but no compensation handler's, as CIB ends one without asking its marks (CIB-LIM-0042); and a boundary's own
 * occurrence where the boundary is marked, on the boundary's own job counter (R-36).
 */
function leavesByJobs(ctx: Ctx, occurrence: Occurrence): boolean {
  const element = programElement(ctx.program, occurrence.element);
  if (element === null) {
    return (programBoundary(ctx.program, occurrence.element)?.[1].envelope.asyncAfter ?? false) &&
      activationRoleIsElement(occurrence.role);
  }
  return elementJobAfter(element) && !elementIsCompensationActivity(element) &&
    (elementBodyStanding(element) ? activationRoleIsBody(occurrence.role) : activationRoleIsElement(occurrence.role));
}

/**
 * Lean's `leaveSource`: the source a token `occurrence` leaves by carries, which its flow's `take` listeners name (R-18):
 * an element occurrence's or a Multi-Instance body's own activation and role; for an `asyncAfter` job's anchor, the
 * source of the occurrence whose completion opened the job (`released`), gone since, so CIB's take listener in the job
 * names that activity instance (`PvmAtomicOperationTransitionNotifyListenerTake.java:27-29`).
 */
export function leaveSource(occurrence: Occurrence): FlowSource | null {
  return activationRoleIsElement(occurrence.role) || activationRoleIsBody(occurrence.role)
    ? { activation: occurrence.activation, role: occurrence.role }
    : occurrence.released;
}

/**
 * Lean's `leaveBy`: the flows `occurrence` leaves by, released in its scope occurrence: an occurrence that leaves by its
 * `asyncAfter` jobs (`leavesByJobs`) leaves a job per flow instead (`JobPhaseTag.After`), or, where its element or boundary
 * has no outgoing flow, one `JobPhaseTag.Finish` job, CIB's deferred `ACTIVITY_END`; otherwise a token per flow, one into
 * an element that stands its `asyncBefore` as a job included, whose arrival opens that job (`standBefore`). A job's anchor
 * numbers on the job counter, so the token its run releases passes the `asyncAfter` it stood for. The jobs open, and the
 * tokens queue, in the order the leave takes its flows (`Ctx.takeOrder`, `lastFirst`), as CIB creates a take's job when
 * its take runs (CIB-EXT-0027).
 */
function leaveBy(ctx: Ctx, occurrence: Occurrence, flows: readonly FlowId[], state: State): Outcome {
  const resolved = lastFirst(ctx.takeOrder(state, occurrence.id), flows.length);
  if (!resolved.ok) return failedWith(resolved.failure);
  const last = resolved.value;
  if (leavesByJobs(ctx, occurrence)) {
    const phases: readonly JobPhase[] = flows.length === 0 && programOutgoing(ctx.program, occurrence.element)?.length === 0
      ? [{ tag: JobPhaseTag.Finish }]
      : taking(last, flows.map((flow): JobPhase => ({ tag: JobPhaseTag.After, flow })));
    return openJobs(ctx, occurrence.scope, leaveSource(occurrence), state, phases.map((phase) => [occurrence.element, phase] as const));
  }
  return committed(emit(state, queued(ctx, last, flows), occurrence.scope, leaveSource(occurrence)));
}

/**
 * Lean's `standBefore`, `Hooks.standBefore`: `element` stands its `asyncBefore` as a job (`JobPhaseTag.Before`) in place of
 * its begin, where a token taken on `incoming` reached it (`Step.arrive`) or, by no flow, at an instance's start
 * (`Step.standRoot`). CIB creates a flow's when the take's `TRANSITION_CREATE_SCOPE` runs
 * (`AtomicOperationInvocation.java:102`), after the takes queued before it ran their branches, and never for a take whose
 * execution an earlier branch ended (`AtomicOperationInvocation.java:78-81`): a removal clears the token with its scope
 * occurrence, so no number is spent (R-72).
 */
export function standBefore(ctx: Ctx, element: ElementId, incoming: FlowId | null, scope: ScopeOccurrenceId, state: State): Outcome {
  return openJob(ctx, scope, null, state, element, { tag: JobPhaseTag.Before, incoming });
}

/**
 * `Hooks.outflow`: the only place flow tokens are added. An element's own selection is `ownFlows`, read after the
 * completion's writes. An element with no outgoing flow ends its path, which rolls the command back where it ends its
 * instance with output parameters CIB runs again (`ctxRerunsOutputs`, CIB-LIM-0006): CIB leaves such an Activity with
 * `end(true)` (`BpmnActivityBehavior.java:118-126`), a Sub-Process when its interior completes, by a Terminate End
 * inside under `AbnormalScopeEnd.CompletesNormally` too (CIB-INT-0007). The leave arrives as `Flows` with nothing selected
 * where `ConditionOrder.BeforeOutputs` selected before the writes, so both arms check it.
 */
export function outflow(ctx: Ctx, occurrence: Occurrence, leave: Leave, state: State): Outcome {
  switch (leave.tag) {
    case LeaveTag.Flows:
      return leave.selected.length === 0 && endsByRerun(ctx, occurrence, state)
        ? failed(FailureTag.RolledBack, "instance-end-reruns-outputs")
        : leaveBy(ctx, occurrence, leave.selected, state);
    case LeaveTag.Outgoing: {
      const element = programElement(ctx.program, occurrence.element);
      if (element === null) return semanticFailure(SemanticCause.Invariant, "outflow-without-element");
      if (elementOutgoing(element).length === 0 && endsByRerun(ctx, occurrence, state)) {
        return failed(FailureTag.RolledBack, "instance-end-reruns-outputs");
      }
      const selected = ownFlows(ctx, element, evalContext(state, ctx.program, occurrence.scope));
      return selected.ok ? leaveBy(ctx, occurrence, selected.value, state) : failedWith(selected.failure);
    }
    case LeaveTag.Raised:
      return semanticFailure(SemanticCause.Invariant, "outflow-of-raised-occurrence");
  }
  return assertNever(leave);
}

function exclusive(ctx: Ctx, candidates: readonly FlowId[], fallback: FlowId | null, occurrence: Occurrence, state: State): Outcome {
  const chosen = holding(ctx, evalContext(state, ctx.program, occurrence.scope), candidates, true);
  if (!chosen.ok) return failedWith(chosen.failure);
  const flow = chosen.value[0] ?? fallback;
  return flow === null
    ? failed(FailureTag.RolledBack, "exclusive-gateway-no-outgoing-flow")
    : committed(signalComplete(state, occurrence.id, leaveFlows([flow])));
}

/** The flows an inclusive split takes. A gateway that lists no candidates is a pure join. */
function inclusiveFlows(
  ctx: Ctx,
  candidates: readonly FlowId[],
  fallback: FlowId | null,
  outgoing: readonly FlowId[],
  scope: ScopeOccurrenceId,
  state: State,
): Result<readonly FlowId[]> {
  return inclusiveChoice(ctx, evalContext(state, ctx.program, scope), candidates, fallback, outgoing, "inclusive-gateway-no-outgoing-flow");
}

/**
 * `Hooks.select`. Under `ConditionOrder.beforeOutputs` a completion's outgoing conditions are evaluated before its
 * output writes, from inside the scope occurrence it still owns, which holds an Activity's locals (CIB-INT-0011); under
 * BPMN order `outflow` resolves the leave after the writes.
 */
export function select(ctx: Ctx, occurrence: Occurrence, leave: Leave, state: State): Result<Leave> {
  switch (ctx.program.options.conditionOrder) {
    case ConditionOrder.AfterOutputs:
      return committed(leave);
    case ConditionOrder.BeforeOutputs:
      return selectBeforeOutputs(ctx, occurrence, leave, state);
  }
  return assertNever(ctx.program.options.conditionOrder);
}

function selectBeforeOutputs(ctx: Ctx, occurrence: Occurrence, leave: Leave, state: State): Result<Leave> {
  switch (leave.tag) {
    case LeaveTag.Flows:
    case LeaveTag.Raised:
      return committed(leave);
    case LeaveTag.Outgoing: {
      const element = programElement(ctx.program, occurrence.element);
      if (element === null) return semanticFailure(SemanticCause.Invariant, "outflow-without-element");
      const inside = ownScope(state, occurrence.id, occurrence.scope);
      const chosen = ownFlows(ctx, element, evalContext(state, ctx.program, inside));
      return chosen.ok ? committed(leaveFlows(chosen.value)) : failedWith(chosen.failure);
    }
  }
  return assertNever(leave);
}

/** Lean's `filled`: the incoming flows holding an arrival parked in `scope`, read off the reach index (`Parked.reach`). */
function filled(state: State, incoming: readonly FlowId[], scope: ScopeOccurrenceId): readonly FlowId[] {
  const here = orderedGet(state.reachIn, scope, compareScopeOccurrenceId) ?? null;
  return incoming.filter((flow) => orderedHas(here, reachKey(ReachKeyTag.Parked, flow), compareStrings));
}

/**
 * Lean's `consumed`: the occurrences a firing join consumes, one on each filled flow: the one of least order position
 * (DC14, DC15 (b)), which under `declarationDepthFirst`, whose order positions are the run order, is the first parked, as
 * CIB takes them. An arrival waits at its flow's target, so each flow's arrivals are one bucket of the parking order index:
 * under `orderInvariant` its least place (`leastParked`); under `declarationDepthFirst` its committed least, which
 * precedes every fresh position, else the least fresh one by the run order, read off the settle record and the running
 * unit's reports (`freshParked`).
 */
function consumedAt(ctx: Ctx, state: State, incoming: readonly FlowId[], scope: ScopeOccurrenceId): readonly Parked[] {
  return incoming.flatMap((flow) => {
    const element = programTarget(ctx.program, flow);
    const waiting = element === null ? null : leastOn(ctx, state, scope, element, flow);
    return waiting === null ? [] : [waiting];
  });
}

/** `consumedAt`'s read of one flow's bucket under the program's schedule. */
function leastOn(ctx: Ctx, state: State, scope: ScopeOccurrenceId, element: ElementId, flow: FlowId): Parked | null {
  const schedule = ctx.program.options.branchSchedule;
  switch (schedule) {
    case BranchSchedule.OrderInvariant:
      return leastParked(state, scope, element, flow);
    case BranchSchedule.DeclarationDepthFirst:
      return committedParked(state, scope, element, flow) ?? freshParked(state, ctx.parkedRuns, ctxPositionLe(ctx, state), scope, element, flow);
  }
  return assertNever(schedule);
}

/**
 * Lean's `continuing`: the consumed occurrence a firing join continues with, the others ending with none: under
 * `declarationDepthFirst` the offered `occurrence` when consumed, else the last consumed; under `orderInvariant` the
 * consumed one of greatest order position (DC16), which no arrival order decides.
 */
function continuing(ctx: Ctx, state: State, occurrence: OccurrenceId, consumed: readonly Parked[]): OccurrenceId {
  const schedule = ctx.program.options.branchSchedule;
  switch (schedule) {
    case BranchSchedule.DeclarationDepthFirst:
      return consumed.some((entry) => entry.occurrence === occurrence) ? occurrence : consumed.at(-1)?.occurrence ?? occurrence;
    case BranchSchedule.OrderInvariant: {
      const le = ctxPositionLe(ctx, state);
      return parkedLeastBy((left, right) => le(right, left), consumed)?.occurrence ?? occurrence;
    }
  }
  return assertNever(schedule);
}

/**
 * Lean's `parksOnly`: whether an arrival at a join only parks (DC16): under `orderInvariant` every join fires as its
 * slot's own unit, which `settle` in `step.ts` runs once the closure is otherwise quiescent; under
 * `declarationDepthFirst` the arrival that makes the join ready fires it in place, as CIB continues the arriving
 * execution in its own operation.
 */
function parksOnly(ctx: Ctx): boolean {
  const schedule = ctx.program.options.branchSchedule;
  switch (schedule) {
    case BranchSchedule.OrderInvariant:
      return true;
    case BranchSchedule.DeclarationDepthFirst:
      return false;
  }
  return assertNever(schedule);
}

/**
 * Park the occurrence at a join, unless `offerParked` in `step/offer.ts` offers one already parked, and fire when `ready` holds
 * and the arrival may fire it (`parksOnly`); a gateway with one incoming flow passes it on. When the join fires, the
 * continuing occurrence (`continuing`) leaves with the flows and the other consumed ones end with none.
 */
function join(
  ctx: Ctx,
  occurrence: Occurrence,
  incoming: readonly FlowId[],
  state: State,
  ready: (parked: State) => boolean,
  flows: (state: State) => Result<readonly FlowId[]>,
): Outcome {
  const flow = occurrence.incoming;
  if (flow === null) return semanticFailure(SemanticCause.Invariant, "gateway-without-flow");
  if (incoming.length <= 1) {
    const selected = flows(state);
    return selected.ok ? committed(signalComplete(state, occurrence.id, leaveFlows(selected.value))) : failedWith(selected.failure);
  }
  const offered = orderedHas(state.slots.parked, occurrence.id, compareOccurrenceId);
  // An arrival parks on the join its flow leads to, which keys its occurrence, so a join slot is one key range of the
  // parked arrivals (Lean's `ParkedTargets`).
  if (!offered && programTarget(ctx.program, flow) !== occurrenceIdParts(occurrence.id).element) {
    return semanticFailure(SemanticCause.Invariant, "join-arrival-off-target");
  }
  const parked = offered ? state : park(state, { occurrence: occurrence.id, flow, scope: occurrence.scope });
  if ((!offered && parksOnly(ctx)) || !ready(parked)) return committed(parked);
  const consumed = consumedAt(ctx, parked, incoming, occurrence.scope);
  const unparked = unpark(parked, consumed);
  const selected = flows(unparked);
  if (!selected.ok) return failedWith(selected.failure);
  const firing = continuing(ctx, parked, occurrence.id, consumed);
  const others = consumed.map((entry) => entry.occurrence).filter((id) => id !== firing);
  const ended = others.reduce((current, id) => signalComplete(current, id, leaveFlows([])), unparked);
  return committed(signalComplete(ended, firing, leaveFlows(selected.value)));
}

/**
 * What an occurrence runs at its Gateway: an Exclusive Gateway's choice, or a Parallel or Inclusive join; `null` at an
 * Event-Based Gateway, which waits on its arms: what CIB's behaviour does there, the first evaluation of its Conditional
 * arms (`EventBasedGatewayActivityBehavior.java:31-46`), is the begin's (`Hooks.evaluateBegun`). The one reading of the
 * kind, so what opens arms and what runs cannot part.
 */
function gatewayRun(ctx: Ctx, header: Header, payload: GatewayPayload, occurrence: Occurrence): ((state: State) => Outcome) | null {
  const scope = occurrence.scope;
  const kind = payload.kind;
  switch (kind.tag) {
    case GatewayKindTag.Exclusive:
      return (state) => exclusive(ctx, kind.candidates, kind.default, occurrence, state);
    case GatewayKindTag.Parallel:
      return (state) => join(ctx, occurrence, payload.incoming, state,
        (parked) => filled(parked, payload.incoming, scope).length === payload.incoming.length,
        () => committed(payload.outgoing));
    case GatewayKindTag.Inclusive:
      return (state) => join(ctx, occurrence, payload.incoming, state,
        (parked) => {
          const full = filled(parked, payload.incoming, scope);
          const empty = payload.incoming.filter((flow) => !full.includes(flow));
          return !reaches(ctx, header.id, empty, positions(ctx, parked, header.id, scope));
        },
        (current) => inclusiveFlows(ctx, kind.candidates, kind.default, payload.outgoing, scope, current));
    case GatewayKindTag.EventBased:
      // Admission admits only a non-instantiating gateway (`gateway.eventBased.instantiate`).
      return null;
  }
  return assertNever(kind);
}

/** `Hooks.opensArms`: a Gateway that runs nothing waits on its arms, which its begin opens. */
export function opensArms(ctx: Ctx, header: Header, payload: GatewayPayload, occurrence: Occurrence): boolean {
  return gatewayRun(ctx, header, payload, occurrence) === null;
}

/** `Hooks.arriveGateway`: what the occurrence runs at its Gateway (`gatewayRun`). */
export function arriveGateway(ctx: Ctx, header: Header, payload: GatewayPayload, occurrence: Occurrence, state: State): Outcome {
  const run = gatewayRun(ctx, header, payload, occurrence);
  return run === null ? committed(state) : run(state);
}

/**
 * A throwing Link continues at the catching Link of the same name in the same process level or Sub-Process (BPMN 2.0.2
 * §10.5.6); a catching Link reached by a flow passes the token on.
 */
export function arriveLink(ctx: Ctx, header: Header, payload: EventPayload, occurrence: Occurrence, state: State): Outcome {
  const name = eventPayloadLinkThrow(payload);
  if (name === null) return committed(signalComplete(state, occurrence.id, leaveOutgoing));
  const catches = linkCatches(ctx.program, header, name);
  const [only] = catches;
  if (only === undefined) return semanticFailure(SemanticCause.Invariant, "link-without-catch");
  if (catches.length > 1) return semanticFailure(SemanticCause.Invariant, "link-ambiguous-catch");
  return committed(signalComplete(state, occurrence.id, leaveFlows(only[1].outgoing)));
}
