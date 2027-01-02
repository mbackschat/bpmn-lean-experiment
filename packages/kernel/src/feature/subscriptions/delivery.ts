/**
 * Subscriptions: deliveries, transcribed from `Kernel/Feature/Subscriptions/Delivery.lean`: which open item a `deliver`
 * input fires (`Hooks.delivered`), the Message subscription or Signal catch its occurrence names, once the delivery's
 * own rules admit it. `step.ts` fires the item; this module only finds it, and owns what a delivered payload and a
 * Signal's variables write once `feature/subscriptions.ts#admitFiring` admits the firing, and where a Message's local and
 * triggered-scope variables land at each receiver (CIB-EXT-0025).
 */
import {
  DeliveryVariables, ExpressionTag, MappingDialect, SignalDelivery, SignalPayload, assertNever, elementScope, mappingExpression,
  programElement, programStandsParent, type Boundary, type ElementId, type Mapping, type Value,
} from "../../il/types.js";
import {
  DeliveryTriggerTag,
  FailureTag,
  FiredTag,
  SignalReach,
  committed,
  failed,
  failedWith,
  type Binding,
  type DeliveryInput,
  type DeliveryTrigger,
  type Fired,
  localScope,
  type OccurrenceId,
  type OpenItem,
  ownVariables,
  type Result,
  type SignalAddress,
  SignalTag,
  type State,
  WriteRule,
  scopeSource,
  signal,
} from "../../state.js";
import { admitValues, ctxFrameWrite, ctxLastPath, ctxRequireMappings, itemOf, type Ctx } from "../../hooks.js";

/**
 * The open item `data` fires and its firing, or why the delivery is refused. A Message carries variables only under
 * `DeliveryVariables.Installs` (CIB-EXT-0025) and a Signal only to a receiver of a broadcast; a targeted Signal needs
 * `occurrenceTargeted`. Only a Message sets local or triggered-scope variables, as only CIB's correlation builder offers
 * them (`MessageCorrelationBuilder#setVariablesLocal`, `#setVariablesToTriggeredScope`); where they land is the
 * receiver's (`firedTargets` below). CIB sets a correlation's own variables first and its local
 * ones after (`EventHandlerImpl.java:56-70`), where the kernel writes the own ones outward when the firing completes,
 * after the local ones, so a name in both is refused rather than given the opposite value
 * (`delivery-variables-target-clash`). A delivery on the unspecified channel carries no variables: CIB resumes an
 * addressless Receive Task by an execution signal, whose variables the profile leaves out (CIB-INT-0004).
 */
export function delivered(ctx: Ctx, data: DeliveryInput, state: State): Result<readonly [OpenItem, Fired]> {
  const carries = data.trigger.tag === DeliveryTriggerTag.Message
    ? ctx.program.options.deliveryVariables === DeliveryVariables.Installs
    : data.trigger.reach === SignalReach.Broadcast;
  const otherTargets = data.localVariables.length > 0 || data.triggeredScopeVariables.length > 0;
  if (data.variables.length > 0 && !carries) return failed(FailureTag.Rejected, "delivery-variables-not-admitted");
  switch (data.trigger.tag) {
    case DeliveryTriggerTag.Message: {
      if (otherTargets && !carries) return failed(FailureTag.Rejected, "delivery-variables-not-admitted");
      if (data.trigger.channel.messageId === null && (otherTargets || data.variables.length > 0)) {
        // dynamic-only(interpretation CIB-INT-0004): a delivery's lists are its caller's
        return failed(FailureTag.Unsupported, "delivery-variables-unspecified-message");
      }
      const item = itemOf(ctx, state, data.occurrence, (view) => view.channel);
      if (item === null) return failed(FailureTag.Rejected, "unknown-message-subscription");
      const targeted = [...data.localVariables, ...data.triggeredScopeVariables];
      const admitted = admitValues(ctx.program.options.bounds, targeted.map(([, value]) => value));
      if (!admitted.ok) return failedWith(admitted.failure);
      if (data.variables.some(([name]) => targeted.some(([other]) => other === name))) {
        // dynamic-only(mechanism CIB-EXT-0025): an input, which no admission sees
        return failed(FailureTag.Unsupported, "delivery-variables-target-clash");
      }
      return committed([item, { tag: FiredTag.Message, delivery: data }] as const);
    }
    // Table 10.88 only broadcasts a Signal: one its caller targets needs `occurrenceTargeted` (CIB-EXT-0042).
    case DeliveryTriggerTag.Signal: {
      if (otherTargets) return failed(FailureTag.Rejected, "delivery-variables-not-admitted");
      const targeted = data.trigger.reach === SignalReach.Targeted;
      if (targeted && ctx.program.options.signalDelivery === SignalDelivery.BroadcastOnly) {
        return failed(FailureTag.Rejected, "signal-delivery-targeted");
      }
      const item = itemOf(ctx, state, data.occurrence, (view) => view.signal);
      return item === null
        ? failed(FailureTag.Rejected, "unknown-signal-subscription")
        : committed([item, { tag: FiredTag.Signal, firing: { trigger: data.trigger, payload: data.payload, variables: data.variables } }] as const);
    }
  }
  return assertNever(data.trigger);
}

/** Bind the delivered payload to every data output an output mapping reads, then evaluate the mappings. */
export function payloadBindings(ctx: Ctx, nowMs: number, outputs: readonly Mapping[], payload: Value): Result<readonly Binding[]> {
  const outputsRead = outputs.flatMap((mapping): Binding[] => {
    const source = mappingExpression(mapping.source);
    if (source === null) return [];
    switch (source.tag) {
      case ExpressionTag.Variable:
        return [[source.name, payload]];
      case ExpressionTag.Literal:
      case ExpressionTag.SimpleBoolean:
      case ExpressionTag.Juel:
      case ExpressionTag.Foreign:
      case ExpressionTag.Unread:
        return [];
      case ExpressionTag.Script:
        return [];
    }
    return assertNever(source);
  });
  return ctxRequireMappings(ctx, { variables: outputsRead, nowMs, bounds: ctx.program.options.bounds }, outputs);
}

/** The address a delivery names, when it delivers a Signal. */
export function signalDelivered(trigger: DeliveryTrigger): SignalAddress | null {
  switch (trigger.tag) {
    case DeliveryTriggerTag.Signal:
      return trigger.address;
    case DeliveryTriggerTag.Message:
      return null;
  }
  return assertNever(trigger);
}

/**
 * What a Signal's variables install in the receiving scope: under `SignalPayload.Variables` all of them, as CIB's
 * `setVariables` on the receiving execution does (CIB-EXT-0043, `EventHandlerImpl.java:56-58`); under `None` a Signal
 * carries no data (BPMN 2.0.2 §10.5.1), so a delivery that brings variables is rejected rather than dropped.
 */
export function signalVariables(ctx: Ctx, variables: readonly Binding[]): Result<readonly Binding[]> {
  switch (ctx.program.options.signalPayload) {
    case SignalPayload.Variables: {
      const admitted = admitValues(ctx.program.options.bounds, variables.map(([, value]) => value));
      return admitted.ok ? committed(variables) : failedWith(admitted.failure);
    }
    case SignalPayload.None:
      return variables.length === 0 ? committed([]) : failed(FailureTag.Rejected, "signal-variables-not-admitted");
  }
  return assertNever(ctx.program.options.signalPayload);
}

/**
 * Lean's `hostLocalFree`: a boundary's firing on `host` writes none of `values` that the host's own frame holds. CIB sets
 * them on the host's execution (`EventHandlerImpl.java:56-58`), so such a name is the host's local, which the kernel's
 * write outward from the boundary's scope occurrence would miss (CIB-LIM-0192). Admission refuses the mapped payload
 * outputs it sees (`boundary.payloadHostLocal`).
 */
export function hostLocalFree(state: State, host: OccurrenceId, values: readonly Binding[]): Result<null> {
  const frame = localScope(state, host);
  const held = frame === null ? [] : ownVariables(state, frame).map(([name]) => name);
  // dynamic-only(mechanism CIB-LIM-0192): a delivered variable's name is the delivery's, which admission cannot see
  return values.some(([name]) => held.includes(name)) ? failed(FailureTag.Unsupported, "boundary-payload-host-local") : committed(null);
}

/**
 * Lean's `firedTargets`: the variables a firing sets on its receiver's own scope and on the scope it triggers
 * (CIB-EXT-0025); only a Message delivery carries them (`MessageCorrelationBuilder#setVariablesLocal`,
 * `#setVariablesToTriggeredScope`).
 */
export function firedTargets(fired: Fired): readonly [readonly Binding[], readonly Binding[]] {
  switch (fired.tag) {
    case FiredTag.Message: return [fired.delivery.localVariables, fired.delivery.triggeredScopeVariables];
    case FiredTag.Timer: return [[], []];
    case FiredTag.Signal: return [[], []];
    case FiredTag.Condition: return [[], []];
  }
  return assertNever(fired);
}

/**
 * Lean's `catchTargets`: what a Message delivery's local and triggered-scope values write at a catch, before its firing
 * closes anything: the catch's frame (`ctxFrameWrite`), the triggered ones last, as CIB sets both locally on an
 * `intermediateMessageCatch` (`EventHandlerImpl.java:60-66`). At an Event-Based Gateway's arm CIB sets them on the
 * gateway's execution, which the arm's cancellation deletes unread (`PvmAtomicOperationCancelActivity.java:51-65`), so
 * they are refused there (CIB-LIM-0197).
 */
export function catchTargets(ctx: Ctx, gateway: OccurrenceId | null, item: OpenItem, fired: Fired, state: State): Result<State> {
  const [locals, triggered] = firedTargets(fired);
  if (gateway === null) return ctxFrameWrite(ctx, item.id.occurrence, [...locals, ...triggered], state);
  // dynamic-only(extension CIB-LIM-0197): a delivery's lists are its caller's
  if (locals.length > 0 || triggered.length > 0) return failed(FailureTag.Unsupported, "delivery-variables-gateway-arm");
  return committed(state);
}

/**
 * Lean's `boundaryTargets`: what a Message delivery's local and triggered-scope values write at a boundary, before its
 * firing touches the host. CIB sets the local ones on the host's execution, the subscription's
 * (`BpmnParse.java:3448-3455`), the Multi-Instance body's where the boundary hangs on one (`:3289-3298`): the host's frame
 * (`ctxFrameWrite`), but none for an interrupting boundary, whose host CIB then deletes with them, read only by the
 * host's cancellation-time end listeners, which admission refuses. It sets the triggered ones on the host's parent
 * execution as the boundary starts (`PvmAtomicOperationCancelActivity.java:60-65`): the scope occurrence `item.scope`
 * where the host was its last path (`ctxLastPath`), CIB's scope execution, after the host's cancellation, which only
 * those listeners could tell apart (CIB-LIM-0197). Beside another path, which a non-interrupting boundary always is, CIB
 * keeps them on a concurrent execution (`PvmAtomicOperationCreateConcurrentExecution.java:44-48`, CIB-LIM-0099), so they
 * are refused.
 */
export function boundaryTargets(
  ctx: Ctx, boundary: Boundary, host: OccurrenceId, item: OpenItem, fired: Fired, state: State,
): Result<State> {
  const [locals, triggered] = firedTargets(fired);
  if (triggered.length === 0) return boundary.interrupting ? committed(state) : ctxFrameWrite(ctx, host, locals, state);
  if (boundary.interrupting && ctxLastPath(ctx, state, item.scope, host)) {
    return committed(signal(state, {
      tag: SignalTag.Write, scope: item.scope, writes: triggered,
      writer: { rule: WriteRule.Own, source: scopeSource(state, item.scope) },
    }));
  }
  // dynamic-only(mechanism CIB-LIM-0099): whether another path is live is the run's
  return failed(FailureTag.Unsupported, "delivery-variables-triggered-scope-beside-path");
}

/**
 * Lean's `eventStartTargets`: what a Message delivery's local and triggered-scope values do at an Event Sub-Process's
 * start, before its firing closes anything: CIB sets the local ones on the subscription's execution, the scope occurrence
 * `item.scope` the start fires in (`EventHandlerImpl.java:60-62`), so they are written there as its own; the triggered
 * ones ride the begin (`BeginRequest.locals`). An Event Sub-Process that stands its own `asyncBefore`
 * (`programStandsParent`, R-06) starts from its job, which the in-memory map CIB keeps the values in does not reach
 * (`PvmExecutionImpl.java:177`, a field no persistence maps; witnessed by
 * `scenarios/open-rows/event-subprocess-async-payload`'s `element-marked`, CIB-LIM-0197), and one with a Data Input
 * Association input may wait held (R-24, `enter` in `feature/scopes.ts`), which no begin's locals cross, so both refuse a
 * triggered list.
 */
export function eventStartTargets(ctx: Ctx, eventSubProcess: ElementId, item: OpenItem, fired: Fired, state: State): Result<State> {
  const [locals, triggered] = firedTargets(fired);
  const element = programElement(ctx.program, eventSubProcess);
  const scope = element === null ? null : elementScope(element);
  const mayHold = scope !== null && scope[1].envelope.inputs.some((input) => input.dialect === MappingDialect.DataAssociation);
  if (triggered.length > 0 && programStandsParent(ctx.program, eventSubProcess)) {
    // dynamic-only(extension CIB-LIM-0197): a delivery's lists are its caller's
    return failed(FailureTag.Unsupported, "delivery-variables-triggered-scope-async-event-subprocess");
  }
  if (triggered.length > 0 && mayHold) {
    // dynamic-only(mechanism CIB-EXT-0025): a delivery's lists are its caller's
    return failed(FailureTag.Unsupported, "delivery-variables-triggered-scope-held");
  }
  if (locals.length === 0) return committed(state);
  return committed(signal(state, {
    tag: SignalTag.Write, scope: item.scope, writes: locals, writer: { rule: WriteRule.Own, source: scopeSource(state, item.scope) },
  }));
}
