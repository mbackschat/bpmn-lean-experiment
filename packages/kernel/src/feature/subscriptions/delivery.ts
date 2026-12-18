/**
 * Subscriptions: deliveries, transcribed from `Kernel/Feature/Subscriptions/Delivery.lean`: which open item a `deliver`
 * input fires (`Hooks.delivered`), the Message subscription or Signal catch its occurrence names, once the delivery's
 * own rules admit it. `step.ts` fires the item; this module only finds it, and owns what a delivered payload and a
 * Signal's variables write once `feature/subscriptions.ts#admitFiring` admits the firing.
 */
import {
  DeliveryVariables, ExpressionTag, SignalDelivery, SignalPayload, assertNever, mappingExpression, type Mapping, type Value,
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
  type State,
} from "../../state.js";
import { admitValues, ctxRequireMappings, itemOf, type Ctx } from "../../hooks.js";

/**
 * The open item `data` fires and its firing, or why the delivery is refused. A Message carries variables only under
 * `DeliveryVariables.Installs` (CIB-EXT-0025) and a Signal only to a receiver of a broadcast; a targeted Signal needs
 * `occurrenceTargeted`. Only a Message sets local or triggered-scope variables, as only CIB's correlation builder offers
 * them (`MessageCorrelationBuilder#setVariablesLocal`, `#setVariablesToTriggeredScope`); both are refused until H3.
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
      const item = itemOf(ctx, state, data.occurrence, (view) => view.channel);
      if (item === null) return failed(FailureTag.Rejected, "unknown-message-subscription");
      // dynamic-only(mechanism PLAN:H3): an input, which no admission sees; a delivery's local variables are H3's
      if (data.localVariables.length > 0) return failed(FailureTag.Unsupported, "delivery-variables-local");
      // dynamic-only(mechanism PLAN:H3): an input, which no admission sees; a triggered scope's variables are H3's
      if (data.triggeredScopeVariables.length > 0) return failed(FailureTag.Unsupported, "delivery-variables-triggered-scope");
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
 * Lean's `hostLocalFree`, applied to the admitted firing `admitted` of a boundary on `host`: it fails when a value names
 * a local of the host's own frame, as CIB sets the values on the host's execution (`EventHandlerImpl.java:56-58`), where
 * such a name is that local, which the kernel's write outward from the boundary's scope occurrence would miss
 * (CIB-LIM-0192). Admission refuses the mapped payload outputs it sees (`boundary.payloadHostLocal`).
 */
export function hostLocalFree(
  host: OccurrenceId, admitted: Result<readonly [State, readonly Binding[]]>,
): Result<readonly [State, readonly Binding[]]> {
  if (!admitted.ok) return admitted;
  const [state, values] = admitted.value;
  const frame = localScope(state, host);
  const held = frame === null ? [] : ownVariables(state, frame).map(([name]) => name);
  // dynamic-only(mechanism CIB-LIM-0192): a delivered variable's name is the delivery's, which admission cannot see
  return values.some(([name]) => held.includes(name)) ? failed(FailureTag.Unsupported, "boundary-payload-host-local") : admitted;
}
