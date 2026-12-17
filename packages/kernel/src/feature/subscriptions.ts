/**
 * Subscriptions: catch Events, boundaries, Event Sub-Process starts and Event-Based Gateway arms, transcribed from
 * `Kernel/Feature/Subscriptions.lean`.
 *
 * Owns matching on `Trigger`; `il/timer.ts#resolve` owns resolving a `TimerSchedule`. A Timer, Message or Signal trigger
 * opens one item; the triggers that `feature/propagation.ts` delivers (Error, Escalation, Compensation, Cancel) open nothing
 * and are found through `catches`.
 *
 * Firing rules: a Timer fires only at exactly its deadline, which becomes the logical time; a Message fires only on its
 * own channel, with a payload exactly when the subscription writes one and its correlation accepted; a Signal fires only
 * on its own address; either carries variables only where the profile installs them. Anything else is `rejected` and changes nothing.
 *
 * A subscription's item holds a reservation (`openSubscription`) that its firing begins. A boundary item is attached to
 * its host occurrence; the arms of one Event-Based Gateway are attached to the gateway's occurrence. A firing that ends
 * other items (a gateway arm its siblings, an interrupting boundary its host's items, an interrupting Event Sub-Process
 * start its parent scope's) withdraws them in its own micro-step, though the completion or cancellation that ends them
 * is queued: several Conditional items can be true in one step, and a firing queued after this one must find them
 * closed (BPMN 2.0.2 §10.5.6: a gateway takes only its first event).
 */
import {
  untypedNull,
  MalformedTimer,
  MessageNames,
  SignalNames,
  TimerScheduleTag,
  TriggerTag,
  ValueSourceTag,
  ValueTag,
  assertNever,
  compareStrings,
  elementEnvelope,
  elementEvent,
  elementGateway,
  elementScope,
  elementStart,
  eventPayloadCatch,
  programBoundary,
  programChildren,
  programElement,
  programOutgoing,
  programStandingStart,
  programTarget,
  valueSourceLiteral,
  type Boundary,
  type ElementId,
  type EventPayload,
  type GatewayPayload,
  type Header,
  type ConditionTrigger,
  type ProfileOptions,
  type Program,
  type SignalTrigger,
  type Subscription,
  type TimerTrigger,
  type Trigger,
  type Value,
  type ValueSource,
} from "../il/types.js";
import {
  scopeOccurrenceParent,
  ContinuationTag,
  FailureTag,
  FiredTag,
  StartTriggerTag,
  OpenKindTag,
  RaisedTag,
  SignalAddressTag,
  SignalTag,
  WriteRule,
  beginRequest,
  closeItem,
  committed,
  completeSignal,
  failed,
  failedWith,
  initial,
  leaveFlows,
  JobPhaseTag,
  type JobDetail,
  leaveOutgoing,
  messageChannelEquals,
  occurrenceOf,
  openItemKey,
  openKindView,
  timerIncidentOpen,
  type WaitView,
  openSubscription,
  ownScope,
  optionalChannelEquals,
  raisedIsCancel,
  root,
  signal,
  signalAddressMatches,
  type Binding,
  type CorrelationMatch,
  type EvalContext,
  type Fired,
  type Occurrence,
  type OpenItem,
  type OpenKind,
  type Outcome,
  type Raised,
  type Result,
  type ScopeOccurrenceId,
  type SignalAddress,
  type StartInput,
  type State,
  type TimerDetail,
  calledRoot,
  childrenOf,
  visible,
  SemanticCause,
  semanticFailure,
  inOpenOrder, itemAt, type OccurrenceId,
  scopeHead,
  scopeOf,
  ownedBy,
  requested,
  type ItemSite, ItemSiteTag, itemByElement, itemsIn, openItemPassive,
} from "../state.js";
import {
  EvaluationTag, admitValues, attachedItems, boundaryFire, deliveryTriggerChannel, evalContext,
  messageTriggerChannel, ctxPositionLe, disarm, rekindItem, withdrawHeld, withdrawHeldOf, withdrawHost, withdrawInside, withdrawOccurrence, type Catch, type Ctx,
  ClassifiedTag, TimerKind, armAt as armTimer, classify, dynamicCode, nameWithinBound, successor,
} from "../hooks.js";
import {
  armed, conditionOf, evaluateItem, fireAll, predicateHolds, region, resolveContests, withdrawal, withdrawalRemoves,
} from "./subscriptions/conditions.js";
import { payloadBindings, signalDelivered, signalVariables } from "./subscriptions/delivery.js";

export { competes, offerWrites } from "./subscriptions/conditions.js";

/**
 * Where a subscription is armed: what a Timer value given by an expression reads (`values`), what a Message name given
 * by an expression reads (`names`), and whether the subscription may fire again (`repeats`: a non-interrupting boundary
 * or Event Sub-Process start). CIB resolves a Message name when the subscription's scope execution is initialized
 * (`ExecutionEntity.java:409-413`), before the host's input mappings and a root's start variables, and a Timer value
 * after them (`PvmExecutionImpl.java:278-292`, `:1304-1318`).
 */
interface Arming {
  readonly values: EvalContext;
  readonly names: EvalContext;
  readonly repeats: boolean;
}

/**
 * A Message name, an expression's resolved once when the subscription opens (PC-MESSAGE-01). The channel addresses the
 * subscription; the name is kept for an engine-wide publication under `MessageNames.addresses` (CIB-LIM-0022). CIB casts
 * the value to a String (`EventSubscriptionDeclaration.java:172-184`): a failure or another type rolls the arming back,
 * and `null` or `""` opens a subscription no name reaches, which the kernel does not claim.
 */
function resolveName(ctx: Ctx, context: EvalContext, name: ValueSource | null): Result<string | null> {
  if (name === null) return committed(null);
  switch (name.tag) {
    case ValueSourceTag.Literal:
      return committed(name.value);
    case ValueSourceTag.Expression: {
      const evaluation = ctx.evaluate(context, name.body);
      switch (evaluation.tag) {
        case EvaluationTag.Value:
          switch (evaluation.result.tag) {
            case ValueTag.Null:
              // dynamic-only(extension CIB-INT-0024): the resolved name is the run's data.
              return failed(FailureTag.Unsupported, "message-name-empty");
            case ValueTag.String:
              // dynamic-only(extension CIB-INT-0024): the resolved name is the run's data.
              if (evaluation.result.value === "") return failed(FailureTag.Unsupported, "message-name-empty");
              // dynamic-only(capacity CIB-LIM-0142): the resolved name is the run's data.
              if (!nameWithinBound(evaluation.result.value)) return failed(FailureTag.Unsupported, "message-name-bound");
              return committed(evaluation.result.value);
            case ValueTag.Double:
            case ValueTag.Date:
              // dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
              return failed(FailureTag.Unsupported, "value-kind");
            case ValueTag.Bool:
            case ValueTag.Int:
            case ValueTag.Decimal:
            case ValueTag.StringList:
            case ValueTag.List:
            case ValueTag.Map:
              return failed(FailureTag.RolledBack, "message-name-type");
          }
          return assertNever(evaluation.result);
        case EvaluationTag.Failure:
          return failed(FailureTag.RolledBack, evaluation.code);
        case EvaluationTag.Unsupported:
          return failed(FailureTag.Unsupported, evaluation.code);
        case EvaluationTag.Request:
          return requested(evaluation.request);
      }
      return assertNever(evaluation);
    }
  }
  return assertNever(name);
}

/**
 * The address a Signal subscription opens with (PC-SIGNAL-02): its `signalRef` under `SignalNames.Identifier`, else its
 * name (CIB-INT-0028), an expression's resolved once when the subscription opens (CIB-EXT-0041). CIB casts the value to a
 * String as it does a Message name (`EventSubscriptionDeclaration.java:172-184`): a failure or another type rolls the
 * arming back, and `null` or `""` opens a subscription the kernel does not claim.
 */
function signalAddress(ctx: Ctx, context: EvalContext, trigger: SignalTrigger): Result<SignalAddress> {
  switch (ctx.program.options.signalNames) {
    case SignalNames.Identifier:
      // Admission refuses it (`signal.unspecified`).
      return trigger.signalRef === null
        ? failed(FailureTag.Unsupported, "signal-unspecified")
        : committed({ tag: SignalAddressTag.Qualified, ref: trigger.signalRef });
    case SignalNames.Addresses: {
      const name = trigger.name;
      // Admission refuses it (`signal.unnamed`).
      if (name === null) return failed(FailureTag.Unsupported, "signal-unnamed");
      switch (name.tag) {
        case ValueSourceTag.Literal:
          return committed({ tag: SignalAddressTag.Named, name: name.value });
        case ValueSourceTag.Expression: {
          const evaluation = ctx.evaluate(context, name.body);
          switch (evaluation.tag) {
            case EvaluationTag.Value:
              switch (evaluation.result.tag) {
                case ValueTag.Null:
                  // dynamic-only(extension CIB-EXT-0041): the resolved name is the run's data.
                  return failed(FailureTag.Unsupported, "signal-name-empty");
                case ValueTag.String:
                  // dynamic-only(extension CIB-EXT-0041): the resolved name is the run's data.
                  if (evaluation.result.value === "") return failed(FailureTag.Unsupported, "signal-name-empty");
                  // dynamic-only(capacity CIB-LIM-0142): the resolved name is the run's data.
                  if (!nameWithinBound(evaluation.result.value)) return failed(FailureTag.Unsupported, "signal-name-bound");
                  return committed({ tag: SignalAddressTag.Named, name: evaluation.result.value });
                case ValueTag.Double:
                case ValueTag.Date:
                  // dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
                  return failed(FailureTag.Unsupported, "value-kind");
                case ValueTag.Bool:
                case ValueTag.Int:
                case ValueTag.Decimal:
                case ValueTag.StringList:
                case ValueTag.List:
                case ValueTag.Map:
                  return failed(FailureTag.RolledBack, "signal-name-type");
              }
              return assertNever(evaluation.result);
            case EvaluationTag.Failure:
              return failed(FailureTag.RolledBack, evaluation.code);
            case EvaluationTag.Unsupported:
              return failed(FailureTag.Unsupported, evaluation.code);
            case EvaluationTag.Request:
              return requested(evaluation.request);
          }
          return assertNever(evaluation);
        }
      }
      return assertNever(name);
    }
  }
  return assertNever(ctx.program.options.signalNames);
}

/**
 * What the variables visible from `scope`'s parent read, without `scope`'s own: none at a root or a called root, whose
 * start or call variables CIB sets after it subscribes (`PvmExecutionImpl.java:278-286`).
 */
function enclosingContext(program: Program, state: State, scope: ScopeOccurrenceId): EvalContext {
  const parent = calledRoot(state, scope) ? null : scopeOccurrenceParent(scopeOf(state, scope));
  return { variables: parent === null ? [] : visible(state, program, parent), nowMs: state.logicalTimeMs, bounds: program.options.bounds };
}

/**
 * The text a Timer value holds when it is armed: a literal's, or an expression's String value, evaluated once
 * (`TimerDeclarationImpl.java:109-153`, PC-TIMER-03). A failure or a value that is no String is CIB's
 * `ProcessEngineException` at arming, which rolls back the input that reached it; `evaluated` marks an evaluated value.
 */
function timerText(ctx: Ctx, context: EvalContext, value: ValueSource): Result<readonly [string, boolean]> {
  switch (value.tag) {
    case ValueSourceTag.Literal:
      return committed([value.value, false]);
    case ValueSourceTag.Expression: {
      const evaluation = ctx.evaluate(context, value.body);
      switch (evaluation.tag) {
        case EvaluationTag.Value:
          switch (evaluation.result.tag) {
            case ValueTag.String:
              return committed([evaluation.result.value, true]);
            case ValueTag.Double:
            case ValueTag.Date:
              // dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
              return failed(FailureTag.Unsupported, "value-kind");
            case ValueTag.Null:
            case ValueTag.Bool:
            case ValueTag.Int:
            case ValueTag.Decimal:
            case ValueTag.StringList:
            case ValueTag.List:
            case ValueTag.Map:
              return failed(FailureTag.RolledBack, "timer-value-type");
          }
          return assertNever(evaluation.result);
        case EvaluationTag.Failure:
          return failed(FailureTag.RolledBack, evaluation.code);
        case EvaluationTag.Unsupported:
          return failed(FailureTag.Unsupported, evaluation.code);
        case EvaluationTag.Request:
          return requested(evaluation.request);
      }
      return assertNever(evaluation);
    }
  }
  return assertNever(value);
}

/**
 * A Timer armed at `context.nowMs`, classified by the one Timer lexeme rule (`il/timer.ts#classify`), the dialect of a
 * cycle read from its text as CIB reads it (`CycleBusinessCalendar.java:55`). A lexeme outside the subset is
 * `unsupported`, statically refused when it is a literal; a malformed one rolls back an evaluated value always and a
 * literal under `MalformedTimer.RollsBackArming`. A site that fires once keeps only the first occurrence.
 */
function timerDetail(ctx: Ctx, arming: Arming, trigger: TimerTrigger): Result<TimerDetail> {
  const schedule = trigger.schedule;
  const kind = schedule.tag === TimerScheduleTag.Duration ? TimerKind.Duration
    : schedule.tag === TimerScheduleTag.Date ? TimerKind.Date : TimerKind.Cycle;
  const text = timerText(ctx, arming.values, schedule.value);
  if (!text.ok) return failedWith(text.failure);
  const [lexeme, evaluated] = text.value;
  const classified = classify(kind, lexeme);
  switch (classified.tag) {
    case ClassifiedTag.Admitted: {
      const armedTimer = armTimer(arming.values.nowMs, classified.parsed);
      // dynamic-only(capacity CIB-LIM-0003): the deadline depends on the arming instant.
      if (armedTimer === null) return failed(FailureTag.Unsupported, "timer-deadline");
      return committed({
        deadlineMs: armedTimer.deadlineMs, recurrence: arming.repeats ? armedTimer.recurrence : null, retries: null, failures: 0,
        cancellable: false,
      });
    }
    case ClassifiedTag.Outside:
      // dynamic-only(via dynamicCode): an evaluated lexeme's code is the run-time twin of its admission refusal
      return failed(FailureTag.Unsupported, dynamicCode(classified.code));
    case ClassifiedTag.Malformed:
      return evaluated || ctx.program.options.malformedTimer === MalformedTimer.RollsBackArming
        ? failed(FailureTag.RolledBack, dynamicCode(classified.code))
        // dynamic-only(via dynamicCode): an evaluated lexeme's code is the run-time twin of its admission refusal
        : failed(FailureTag.Unsupported, dynamicCode(classified.code));
  }
  return assertNever(classified);
}

/** The item a subscription opens, or `null` for a trigger that propagation delivers. */
function waitKind(ctx: Ctx, arming: Arming, subscription: Subscription): Result<OpenKind | null> {
  const trigger = subscription.trigger;
  switch (trigger.tag) {
    case TriggerTag.Timer: {
      const detail = timerDetail(ctx, arming, trigger.payload);
      return detail.ok ? committed({ tag: OpenKindTag.Timer, detail: detail.value }) : failedWith(detail.failure);
    }
    case TriggerTag.Message: {
      const named = resolveName(ctx, arming.names, trigger.payload.name);
      if (!named.ok) return failedWith(named.failure);
      const channel = messageTriggerChannel(trigger.payload);
      // Admission refuses it (`message.correlation.keys`).
      if (trigger.payload.correlation.length > 1) return failed(FailureTag.Unsupported, "message-correlation-keys");
      const criteria = trigger.payload.correlation.map((criterion) => criterion.key);
      const name = ctx.program.options.messageNames === MessageNames.Addresses ? named.value : null;
      return committed({ tag: OpenKindTag.Message, detail: { channel, payload: subscription.outputs.length > 0, criteria, name } });
    }
    case TriggerTag.Signal: {
      const address = signalAddress(ctx, arming.names, trigger.payload);
      return address.ok ? committed({ tag: OpenKindTag.Signal, detail: { address: address.value, payload: false } }) : failedWith(address.failure);
    }
    case TriggerTag.Condition:
      return committed({
        tag: OpenKindTag.Conditional,
        detail: { variableName: trigger.payload.variableName, variableEvents: trigger.payload.variableEvents, lastValue: null },
      });
    case TriggerTag.Error:
    case TriggerTag.Escalation:
    case TriggerTag.Compensation:
    case TriggerTag.Cancel:
      return committed(null);
    // Admission refuses every unlisted definition (`admission/subscriptions.ts#unlisted`).
    case TriggerTag.Unlisted:
      return semanticFailure(SemanticCause.Invariant, "subscription-unlisted-trigger");
  }
  return assertNever(trigger);
}

/**
 * Open a subscription's item and, when `evaluate`, evaluate it once if Conditional; the item comes back when that
 * evaluation fired it.
 */
function subscribe(
  ctx: Ctx,
  arming: Arming,
  state: State,
  subscription: Subscription,
  element: ElementId,
  scope: ScopeOccurrenceId,
  site: ItemSite,
  evaluate = true,
): Result<readonly [State, OpenItem | null]> {
  const kind = waitKind(ctx, arming, subscription);
  if (!kind.ok) return failedWith(kind.failure);
  if (kind.value === null) return committed([state, null]);
  const [opened, item] = openSubscription(state, kind.value, element, scope, site);
  if (!evaluate) return committed([opened, null]);
  const evaluated = armed(ctx, subscription, item, opened);
  if (!evaluated.ok) return failedWith(evaluated.failure);
  return committed([evaluated.value[0], evaluated.value[1] ? item : null]);
}

/**
 * The scope occurrence the occurrence `host` opened whose Event Sub-Process starts the same begin opens (`armBegun`),
 * transcribed from `Kernel.Feature.Subscriptions.enabledWith`: a Sub-Process's own scope, whose opening evaluates the
 * host's boundaries with those starts as one evaluation. A Call's called root is none: its start Event's begin opens its
 * starts (`step/begin.ts#beginStart`).
 */
function enabledWith(ctx: Ctx, state: State, host: OccurrenceId): ScopeOccurrenceId | null {
  const opened = ownedBy(state, host).find((entry) => {
    const declared = entry.element === null ? null : programElement(ctx.program, entry.element);
    return declared !== null && elementScope(declared) !== null;
  });
  return opened === undefined ? null : opened.id;
}

/**
 * The Conditional boundaries of the occurrence that opened `scope`, evaluated at `scope`'s opening when they are enabled
 * with its Event Sub-Process starts (`enabledWith`); the ones that hold come back in declaration order. The host's items
 * are read off the attachment index (`attachedItems`, DC21) and only they are ordered (`inOpenOrder`), never every open
 * item.
 */
function enabledBoundaries(ctx: Ctx, scope: ScopeOccurrenceId, state: State): Result<readonly [State, readonly OpenItem[]]> {
  const host = scopeOf(state, scope)?.occurrence ?? null;
  if (host === null || enabledWith(ctx, state, host) !== scope) return committed([state, []]);
  let current = state;
  const fired: OpenItem[] = [];
  for (const item of inOpenOrder(ctxPositionLe(ctx, state), attachedItems(state, host)).filter((open) => programBoundary(ctx.program, open.element) !== null)) {
    const condition = conditionOf(ctx, item);
    if (condition === null) continue;
    const next = evaluateItem(ctx, item, condition, current);
    if (!next.ok) return failedWith(next.failure);
    [current] = next.value;
    if (next.value[1]) fired.push(item);
  }
  return committed([current, fired]);
}

/** The start Event of an Event Sub-Process. */
function startEvent(ctx: Ctx, eventSubProcess: ElementId): ElementId | null {
  for (const child of programChildren(ctx.program, eventSubProcess)) {
    const start = elementStart(child);
    if (start !== null) return start[0].id;
  }
  return null;
}

/**
 * Subscribe each of one arming's subscriptions in order, then fire what its contests resolve to (`resolveContests`),
 * `prior` the items the same evaluation already found true; answers the firings.
 */
function subscribeFired<T>(
  ctx: Ctx, state: State, prior: readonly OpenItem[], entries: readonly T[],
  each: (state: State, entry: T) => Result<readonly [State, OpenItem | null]>,
): Result<readonly [State, readonly OpenItem[]]> {
  let current = state;
  const fired: OpenItem[] = [...prior];
  for (const entry of entries) {
    const next = each(current, entry);
    if (!next.ok) return failedWith(next.failure);
    [current] = next.value;
    if (next.value[1] !== null) fired.push(next.value[1]);
  }
  const firings = resolveContests(ctx, current, [], fired);
  return firings.ok ? committed([fireAll(null, firings.value, current), firings.value]) : failedWith(firings.failure);
}

/**
 * Whether firing `item` interrupts the begun occurrence `host`: an interrupting boundary of it, or a withdrawal whose
 * region holds its scope occurrence or the scope occurrence `opened` its entry entered (`PvmExecutionImpl.java:2108`:
 * the behaviour runs only while the execution is still on the same activity instance).
 */
function interrupts(ctx: Ctx, state: State, host: Occurrence, opened: ScopeOccurrenceId | null, item: OpenItem): boolean {
  const withdraw = withdrawal(ctx, item);
  if (withdraw === null) return false;
  const removed = region(state, withdraw);
  return withdrawalRemoves(host.id, withdraw) || removed.includes(host.scope) || (opened !== null && removed.includes(opened));
}

/**
 * The opening of an Event-Based Gateway's arms inside the begin of its occurrence `host`: one subscription per arm, the
 * catch Events the gateway's outgoing flows reach, attached to the occurrence in its scope occurrence; answers the
 * firings. A Receive Task arm would need the work feature's wait and is refused (`gateway.eventBased.receiveArm` at
 * admission).
 */
function gatewayArms(ctx: Ctx, host: Occurrence, payload: GatewayPayload, state: State): Result<readonly [State, readonly OpenItem[]]> {
  return subscribeFired(ctx, state, [], payload.outgoing, (current, flow) => {
    const target = programTarget(ctx.program, flow);
    const element = target === null ? null : programElement(ctx.program, target);
    const event = element === null ? null : elementEvent(element);
    const subscription = event === null ? null : eventPayloadCatch(event[1]);
    if (event === null || subscription === null) return failed(FailureTag.Unsupported, "gateway-event-based-receive-arm");
    const values = evalContext(current, ctx.program, host.scope);
    return subscribe(ctx, { values, names: values, repeats: false }, current, subscription, event[0].id, host.scope,
      { tag: ItemSiteTag.Arm, gateway: host.id });
  });
}

/**
 * The opening, inside its begin when `boundaries` asks, of what a begun occurrence's element attaches to it: an
 * Activity's boundaries, or an Event-Based Gateway's arms (`gatewayArms`, asked for by `flow.ts#arriveGateway`); answers
 * the firings.
 */
function armHost(ctx: Ctx, host: Occurrence, boundaries: boolean, state: State): Result<readonly [State, readonly OpenItem[]]> {
  if (!boundaries) return committed([state, []]);
  const found = programElement(ctx.program, host.element);
  const envelope = found === null ? null : elementEnvelope(found);
  if (envelope === null) {
    const gateway = found === null ? null : elementGateway(found);
    return gateway === null ? semanticFailure(SemanticCause.Invariant, "arm-without-envelope") : gatewayArms(ctx, host, gateway[1], state);
  }
  const evaluate = envelope.multiInstance !== null || enabledWith(ctx, state, host.id) === null;
  return subscribeFired(ctx, state, [], envelope.boundaries, (current, boundary) => {
    const arming = {
      values: evalContext(current, ctx.program, ownScope(current, host.id, host.scope)),
      names: evalContext(current, ctx.program, host.scope), repeats: !boundary.interrupting,
    };
    return subscribe(ctx, arming, current, boundary.subscription, boundary.id, host.scope, { tag: ItemSiteTag.Boundary, host: host.id }, evaluate);
  });
}

/**
 * The item standing open on the start Event `start` in `scope`, evaluated if Conditional; it comes back when that
 * evaluation fires it. An interrupting start that fired while the root's start stood its job withdrew that job
 * (`fireEventStart`), so at the job's run each start still has its one item.
 */
function evaluateStanding(ctx: Ctx, start: ElementId, scope: ScopeOccurrenceId, state: State): Result<readonly [State, OpenItem | null]> {
  const standing = itemsIn(state.elements, state.openItems, itemByElement, start, compareStrings)
    .find((item) => item.scope === scope && openItemPassive(item));
  const condition = standing === undefined ? null : conditionOf(ctx, standing);
  if (standing === undefined || condition === null) return committed([state, null]);
  const evaluated = evaluateItem(ctx, standing, condition, state);
  return evaluated.ok ? committed([evaluated.value[0], evaluated.value[1] ? standing : null]) : evaluated;
}

/**
 * The item an Event Sub-Process's start opens in `scope`, none for a start that opens none, evaluated under `evaluate` if
 * Conditional. A start that opens no item needs no start Event: a Compensation Event Sub-Process's trigger is carried by
 * its `ScopeKind`.
 */
function openStart(
  ctx: Ctx, scope: ScopeOccurrenceId, evaluate: boolean, state: State, start: ElementId | null, subscription: Subscription, interrupting: boolean,
): Result<readonly [State, OpenItem | null]> {
  const arming = { values: evalContext(state, ctx.program, scope), names: enclosingContext(ctx.program, state, scope), repeats: !interrupting };
  const kind = waitKind(ctx, arming, subscription);
  if (!kind.ok) return failedWith(kind.failure);
  if (start !== null) return subscribe(ctx, arming, state, subscription, start, scope, { tag: ItemSiteTag.Start }, evaluate);
  return kind.value === null ? committed([state, null]) : semanticFailure(SemanticCause.Invariant, "event-subprocess-without-start");
}

/**
 * What `armStarts` does with each Event Sub-Process start of a scope occurrence. Only the root of an instance whose start
 * stands its `asyncBefore` (`programStandingStart`) takes the two halves apart: `Opens` at the firing, `Evaluates` in the
 * job's run.
 */
enum StartsStage { Arms = "arms", Opens = "opens", Evaluates = "evaluates" }

/**
 * The opening of the Event Sub-Process starts of the scope occurrence `scope` (`childrenOf`: a called root's are its called
 * process's) as passive items on their start Events, their evaluation, or both (`StartsStage`), with `prior` the items the
 * same evaluation already found true; answers the firings.
 */
function armStarts(
  ctx: Ctx, stage: StartsStage, scope: ScopeOccurrenceId, prior: readonly OpenItem[], state: State,
): Result<readonly [State, readonly OpenItem[]]> {
  return subscribeFired(ctx, state, prior, childrenOf(state, ctx.program, scope), (current, child): Result<readonly [State, OpenItem | null]> => {
    const declared = elementScope(child);
    const started = declared === null ? null : ctx.eventStart(declared[1]);
    if (declared === null || started === null) return committed([current, null]);
    const start = startEvent(ctx, declared[0].id);
    switch (stage) {
      case StartsStage.Arms: return openStart(ctx, scope, true, current, start, started[0], started[1]);
      case StartsStage.Opens: return openStart(ctx, scope, false, current, start, started[0], started[1]);
      case StartsStage.Evaluates: return start === null ? committed([current, null]) : evaluateStanding(ctx, start, scope, current);
    }
    return assertNever(stage);
  });
}

/**
 * The Event Sub-Process starts of the scope occurrence `opened` a begun occurrence's entry entered, after the Conditional
 * boundaries enabled with them (`enabledBoundaries`); answers the firings.
 */
function armOpened(ctx: Ctx, stage: StartsStage, opened: ScopeOccurrenceId | null, state: State): Result<readonly [State, readonly OpenItem[]]> {
  if (opened === null) return committed([state, []]);
  const boundaries = enabledBoundaries(ctx, opened, state);
  return boundaries.ok ? armStarts(ctx, stage, opened, boundaries.value[1], boundaries.value[0]) : failedWith(boundaries.failure);
}

/** `Hooks.openRoot`: open the root's Event Sub-Process starts, evaluating none. */
export function openRoot(ctx: Ctx, state: State): Outcome {
  const opened = armStarts(ctx, StartsStage.Opens, root, [], state);
  return opened.ok ? committed(opened.value[0]) : failedWith(opened.failure);
}

/**
 * What the begin of `host` does with the Event Sub-Process starts of the scope occurrence `opened`: the root's, opened when
 * its start stood as a job (`openRoot`), it only evaluates.
 */
function startsStage(ctx: Ctx, host: Occurrence, opened: ScopeOccurrenceId | null): StartsStage {
  return opened === root && programStandingStart(ctx.program, host.element) !== null ? StartsStage.Evaluates : StartsStage.Arms;
}

/**
 * `Hooks.armBegun`: open, inside the begin of `host` (R-69's stage 2), its boundaries when `boundaries` asks (`armHost`),
 * then the Event Sub-Process starts of the scope occurrence `opened` its entry entered (`armOpened`), each evaluating its
 * Conditionals once (stage 4b) and queueing its firings; the answer is whether one of them interrupts `host`
 * (`interrupts`), whose behaviour then does not run (`PvmAtomicOperationActivityExecute.java:42-61`).
 */
export function armBegun(
  ctx: Ctx, host: Occurrence, boundaries: boolean, opened: ScopeOccurrenceId | null, state: State,
): Result<readonly [State, boolean]> {
  const hosted = armHost(ctx, host, boundaries, state);
  if (!hosted.ok) return failedWith(hosted.failure);
  const scoped = armOpened(ctx, startsStage(ctx, host, opened), opened, hosted.value[0]);
  if (!scoped.ok) return failedWith(scoped.failure);
  const [after, scopeFired] = scoped.value;
  return committed([after, [...hosted.value[1], ...scopeFired].some((item) => interrupts(ctx, after, host, opened, item))]);
}

// Root start triggers

/**
 * The address a root Signal start subscribes to: its Signal's QName under `SignalNames.identifier` (BPMN 2.0.2
 * Table 10.100), its name under `addresses`, which admission holds literal at a root start (`start.signalNameExpression`).
 */
function startAddress(options: ProfileOptions, trigger: SignalTrigger): SignalAddress | null {
  switch (options.signalNames) {
    case SignalNames.Identifier:
      return trigger.signalRef === null ? null : { tag: SignalAddressTag.Qualified, ref: trigger.signalRef };
    case SignalNames.Addresses: {
      const name = trigger.name === null ? null : valueSourceLiteral(trigger.name);
      return name === null ? null : { tag: SignalAddressTag.Named, name };
    }
  }
  return assertNever(options.signalNames);
}

/**
 * Whether a Conditional root start holds for `input`: evaluated over the submitted variables alone, in a fresh
 * instance's root scope, as CIB evaluates it in a temporary execution (`DefaultConditionHandler.java:121-134`); a
 * `variableName` the input does not submit makes it false, and the predicate reads as every Conditional one does.
 */
function conditionHolds(ctx: Ctx, input: StartInput, trigger: ConditionTrigger): Result<boolean> {
  const variableName = trigger.variableName;
  if (variableName !== null && !input.variables.some(([name]) => name === variableName)) return committed(false);
  const submitted: State = { ...initial(input.instanceId, input.variables, input.businessKey), logicalTimeMs: input.atMs ?? 0 };
  return predicateHolds(ctx, submitted, root, trigger.condition);
}

/**
 * Whether `input`'s trigger fires a start with `subscription` (`feature/starts.ts`, through `StartsHooks.fires`).
 * A none trigger names its start by identifier and consumes its trigger itself.
 */
export function fires(ctx: Ctx, input: StartInput, subscription: Subscription | null): Result<boolean> {
  const trigger = input.trigger;
  if (trigger.tag === StartTriggerTag.None) return committed(true);
  if (subscription === null) return committed(false);
  const subscribed = subscription.trigger;
  switch (subscribed.tag) {
    case TriggerTag.Timer:
      return committed(trigger.tag === StartTriggerTag.Timer);
    case TriggerTag.Message:
      return committed(trigger.tag === StartTriggerTag.Message &&
        trigger.channel !== null && messageChannelEquals(messageTriggerChannel(subscribed.payload), trigger.channel));
    case TriggerTag.Signal: {
      const address = startAddress(ctx.program.options, subscribed.payload);
      return committed(trigger.tag === StartTriggerTag.Signal && address !== null && signalAddressMatches(trigger.address, address));
    }
    case TriggerTag.Condition:
      return trigger.tag === StartTriggerTag.Condition ? conditionHolds(ctx, input, subscribed.payload) : committed(false);
    case TriggerTag.Error:
    case TriggerTag.Escalation:
    case TriggerTag.Compensation:
    case TriggerTag.Cancel:
    case TriggerTag.Unlisted:
      return committed(false);
  }
  return assertNever(subscribed);
}

// Firing

/**
 * The Correlation rule a Message firing rechecks, which `registry.ts` fills with `feature/correlation.ts#correlationAccepts`,
 * since features never import each other.
 */
export interface SubscriptionsHooks {
  readonly correlationAccepts: (ctx: Ctx, state: State, scope: ScopeOccurrenceId, trigger: Trigger,
    correlation: readonly CorrelationMatch[]) => Result<boolean>;
}

export const defaultSubscriptionsHooks: SubscriptionsHooks = {
  correlationAccepts: () => semanticFailure(SemanticCause.Invariant, "subscriptions-correlation"), // a registry without the hook
};

/**
 * Check that `fired` may fire `item` and return the state at the firing's logical time with the values the subscription
 * writes. A Message delivery's correlation must be accepted (`SubscriptionsHooks.correlationAccepts`); the target
 * rechecks it rather than trusting the population's selection.
 */
function admitFiring(hooks: SubscriptionsHooks, ctx: Ctx, subscription: Subscription, item: OpenItem, fired: Fired, state: State): Result<readonly [State, readonly Binding[]]> {
  const view = openKindView(item.kind);
  switch (fired.tag) {
    case FiredTag.Timer:
      if (view.deadlineMs === null) return failed(FailureTag.Rejected, "not-a-timer");
      return fired.logicalTimeMs === view.deadlineMs && view.deadlineMs <= state.logicalTimeMs
        ? committed([state, []])
        : failed(FailureTag.Rejected, "timer-not-due");
    case FiredTag.Message: {
      const delivery = fired.delivery;
      const admitted = admitValues(ctx.program.options.bounds, delivery.payload === null ? [] : [delivery.payload]);
      if (!admitted.ok) return failedWith(admitted.failure);
      if (view.channel === null) return failed(FailureTag.Rejected, "not-a-message-subscription");
      if (!optionalChannelEquals(deliveryTriggerChannel(delivery.trigger), view.channel)) {
        return failed(FailureTag.Rejected, "message-channel-mismatch");
      }
      const correlated = hooks.correlationAccepts(ctx, state, item.scope, subscription.trigger, delivery.correlation);
      if (!correlated.ok) return failedWith(correlated.failure);
      if (!correlated.value) return failed(FailureTag.Rejected, "message-correlation-mismatch");
      let mapped: readonly Binding[] = [];
      if (view.payload && delivery.payload !== null) {
        const values = payloadBindings(ctx, state.logicalTimeMs, subscription.outputs, delivery.payload);
        if (!values.ok) return failedWith(values.failure);
        mapped = values.value;
      } else if (view.payload) {
        return failed(FailureTag.Rejected, "message-payload-required");
      } else if (delivery.payload !== null) {
        return failed(FailureTag.Rejected, "message-payload-not-accepted");
      }
      const installed = admitValues(ctx.program.options.bounds, delivery.variables.map(([, value]) => value));
      return installed.ok ? committed([state, [...mapped, ...delivery.variables]]) : failedWith(installed.failure);
    }
    case FiredTag.Signal: {
      const firing = fired.firing;
      const address = signalDelivered(firing.trigger);
      if (view.signal === null || address === null) return failed(FailureTag.Rejected, "not-a-signal-subscription");
      if (!signalAddressMatches(address, view.signal.address)) return failed(FailureTag.Rejected, "unknown-signal-subscription");
      if (firing.payload !== null) return failed(FailureTag.Rejected, "signal-payload-not-accepted");
      const values = signalVariables(ctx, firing.variables);
      return values.ok ? committed([state, values.value]) : failedWith(values.failure);
    }
    // Only `fireAll` (conditions module) fires a Conditional item, once its predicate held and its contest is resolved.
    case FiredTag.Condition:
      return view.conditional === null ? failed(FailureTag.Rejected, "not-a-conditional-subscription") : committed([state, []]);
  }
  return assertNever(fired);
}

/**
 * Lean's `followUp`: a cycle Timer's next occurrence (`il/timer.ts#successor`: one period, or the next Cron match, after
 * the deadline it fired at, never after the firing's own time), `null` once its count is spent or for a Timer that
 * failed before, whose first failure armed it already, as CIB arms the next cycle's job when a cycle's job first fails
 * (`RepeatingFailedJobListener.java:57-70`) and marks the failed one so its later run arms none
 * (`TimerEntity.java:85-86`).
 */
function followUp(timer: TimerDetail): TimerDetail | null {
  const recurrence = timer.recurrence;
  if (timer.retries !== null || recurrence === null) return null;
  const followed = successor(timer.deadlineMs, recurrence);
  return followed === null ? null : {
    deadlineMs: followed[0], recurrence: { ...recurrence, remaining: followed[1].remaining }, retries: null, failures: 0,
    cancellable: false,
  };
}

/**
 * What remains of a fired subscription that does not interrupt: a Message subscription stays open with the same
 * identity, a cycle Timer opens its next occurrence (`followUp`) keeping its attachment, and any other Timer closes. The
 * result is the reservation the firing may begin, `null` when the item stays open, whose identity then remains the
 * subscription's.
 */
function afterFiring(state: State, item: OpenItem): readonly [State, OccurrenceId | null] {
  const timer = openKindView(item.kind).timer;
  if (timer === null) return [state, null];
  const closed = closeItem(state, item.id);
  const next = followUp(timer);
  if (next === null) return [closed, item.id.occurrence];
  const kind: OpenKind = { tag: OpenKindTag.Timer, detail: next };
  return [openSubscription(closed, kind, item.element, item.scope, item.site)[0], item.id.occurrence];
}

/**
 * A boundary fired on its `host` (`ItemSiteTag.Boundary`): an interrupting one cancels its host, a non-interrupting one leaves
 * it running; either way the boundary's occurrence begins and leaves on its flows in the host's scope (BPMN 2.0.2
 * §13.5.3, §10.5.6).
 */
function fireBoundary(
  hooks: SubscriptionsHooks, ctx: Ctx, boundary: Boundary, host: OccurrenceId, item: OpenItem, fired: Fired, state: State,
): Outcome {
  const admitted = admitFiring(hooks, ctx, boundary.subscription, item, fired, state);
  if (!admitted.ok) return failedWith(admitted.failure);
  const [current, values] = admitted.value;
  if (boundary.interrupting) {
    if (occurrenceOf(current, host) === null) return semanticFailure(SemanticCause.Invariant, "boundary-host-gone");
    const withdrawn = withdrawHeldOf(withdrawOccurrence(closeItem(current, item.id), host), host);
    return committed(boundaryFire(boundary, host, item.id.occurrence, item.scope, values, withdrawn));
  }
  const [after, reserved] = afterFiring(current, item);
  return committed(boundaryFire(boundary, null, reserved, item.scope, values, after));
}

/** A catch Event fired; an Event-Based Gateway arm (`ItemSiteTag.Arm`) also completes its `gateway`, which disarms the other arms. */
function fireCatch(
  hooks: SubscriptionsHooks, ctx: Ctx, subscription: Subscription, gateway: OccurrenceId | null, item: OpenItem, fired: Fired,
  state: State,
): Outcome {
  const admitted = admitFiring(hooks, ctx, subscription, item, fired, state);
  if (!admitted.ok) return failedWith(admitted.failure);
  const [current, values] = admitted.value;
  const closed = closeItem(current, item.id);
  const disarmed = gateway === null
    ? closed
    : signal(disarm(closed, gateway), completeSignal(gateway, leaveFlows([]), [], WriteRule.Outward));
  return committed(signal(disarmed, completeSignal(item.id.occurrence, leaveOutgoing, values, WriteRule.Outward)));
}

/**
 * An Event Sub-Process start fired: an interrupting start closes and at once withdraws the boundaries of the
 * Sub-Process it interrupts (`withdrawHost`, CIB-INT-0044) and every item inside its scope occurrence, so a later
 * receiver of the same stimulus finds them gone; a non-interrupting one continues as `afterFiring` says. The scopes
 * feature starts the occurrence, which begins the start Event with the reservation, if any; the values the firing
 * admitted are written outward from the new occurrence once it is entered (`step.ts#writeStart`), never installed as
 * its locals.
 */
function fireEventStart(hooks: SubscriptionsHooks, ctx: Ctx, eventSubProcess: ElementId, item: OpenItem, fired: Fired, state: State): Outcome {
  const element = programElement(ctx.program, eventSubProcess);
  const scope = element === null ? null : elementScope(element);
  const start = scope === null ? null : ctx.eventStart(scope[1]);
  if (start === null) return semanticFailure(SemanticCause.Invariant, "event-start-without-event-subprocess");
  const [subscription, interrupting] = start;
  const admitted = admitFiring(hooks, ctx, subscription, item, fired, state);
  if (!admitted.ok) return failedWith(admitted.failure);
  const [current, values] = admitted.value;
  const [after, inner] = interrupting
    ? [withdrawHeld(withdrawInside(withdrawHost(closeItem(current, item.id), item.scope), item.scope), item.scope), item.id.occurrence] as const
    : afterFiring(current, item);
  return committed(signal(after, {
    tag: SignalTag.Begin,
    request: beginRequest({ element: eventSubProcess, scope: item.scope, writes: values, inner }),
  }));
}

/**
 * Lean's `retriesExhausted`: whether the item is a job, an asynchronous continuation's or a Timer's, without retries left.
 * CIB's job executor acquires no such job (`Job.xml:193,367`), though `executeJob` would run one, so its firing is
 * refused (CIB-LIM-0133); a Timer whose incident is open is one, and stays a known Timer.
 */
function retriesExhausted(view: WaitView): boolean {
  return view.job?.retries === 0 || (view.timer !== null && timerIncidentOpen(view.timer));
}

/**
 * Lean's `fireInstance`: a Multi-Instance instance's job ran (R-01): its item closes and the instance's staged reservation,
 * which the job stands on, begins in the instance's scope occurrence, continuing into its body as the reservation says.
 * The run is its input's first work, so it is the input's only start of the element.
 */
function fireInstance(item: OpenItem, state: State): Outcome {
  const held = occurrenceOf(state, item.id.occurrence);
  if (held === null) return semanticFailure(SemanticCause.Invariant, "job-instance-without-anchor");
  const request = beginRequest({ element: item.element, scope: item.scope, continuation: held.continuation, reserved: held.id });
  return committed(signal(closeItem(state, item.id), { tag: SignalTag.Begin, request }));
}

/**
 * Lean's `fireJob`: an asynchronous continuation's job ran (PLAN:J design D): its item closes and its anchor, a reservation
 * on the element's job counter, completes, whose facts the published journal drops (`publicJournal`). An `After` job's
 * anchor leaves by the flow the job stands for, so the completion's outflow moves a fresh token on it, which passes the
 * `asyncAfter` its anchor's counter stood for (`leaveBy`); a `Before` job's leaves by none, and the element begins afresh
 * where the job stood, arriving by the flow that opened the job, if any. A `Finish` job's anchor leaves by none, which ends the path
 * where its element has no outgoing flow, so the scope's idle check ends the scope or the instance in this run, as CIB's
 * deferred `ACTIVITY_END` does (`PvmAtomicOperationActivityEnd.java:75-106`). A flow the element does not list, one that
 * does not end at it, or a `Finish` job of an element with an outgoing flow is an invariant failure.
 */
function fireJob(ctx: Ctx, item: OpenItem, job: JobDetail, state: State): Outcome {
  const outgoing = programOutgoing(ctx.program, item.element);
  const phase = job.phase;
  switch (phase.tag) {
    case JobPhaseTag.After:
      return outgoing !== null && outgoing.includes(phase.flow)
        ? committed(signal(closeItem(state, item.id), completeSignal(item.id.occurrence, leaveFlows([phase.flow]), [], WriteRule.Outward)))
        : semanticFailure(SemanticCause.Invariant, "job-flow-unlisted");
    case JobPhaseTag.Before:
      return phase.incoming === null || programTarget(ctx.program, phase.incoming) === item.element
        ? committed(signal(signal(closeItem(state, item.id), completeSignal(item.id.occurrence, leaveFlows([]), [], WriteRule.Outward)),
          { tag: SignalTag.Begin, request: beginRequest({ element: item.element, scope: item.scope, incoming: phase.incoming }) }))
        : semanticFailure(SemanticCause.Invariant, "job-arrival-elsewhere");
    case JobPhaseTag.Finish:
      return outgoing !== null && outgoing.length === 0
        ? committed(signal(closeItem(state, item.id), completeSignal(item.id.occurrence, leaveFlows([]), [], WriteRule.Outward)))
        : semanticFailure(SemanticCause.Invariant, "job-finish-with-outflow");
    // An instance's `asyncAfter` job (R-04) completes its anchor by no flow, whose continuation counts the instance.
    case JobPhaseTag.Counted:
      return committed(signal(closeItem(state, item.id), completeSignal(item.id.occurrence, leaveFlows([]), [], WriteRule.Outward)));
    // An instance's job stands at the `Staged` site, which `trigger` hands to `fireInstance`
    // (`Laws.Subscriptions.fireJob_unstaged`).
    case JobPhaseTag.Staged:
      return semanticFailure(SemanticCause.Invariant, "job-instance-at-job-site");
    // A Compensation Event Sub-Process's job (R-07) stands in its handler context, whose key is the handler's child key of
    // the run's (Lean's `JobPhase.Stands`): its anchor completes by no flow and the handler begins afresh there, continuing
    // into that run. A key of another shape is unreachable (`Laws.Subscriptions.fireJob_handler`).
    case JobPhaseTag.Handler: {
      const head = scopeHead(item.scope);
      if (head === null) return semanticFailure(SemanticCause.Invariant, "job-handler-without-run");
      if (head[0].element !== item.element) return semanticFailure(SemanticCause.Invariant, "job-handler-elsewhere");
      const completed = signal(closeItem(state, item.id), completeSignal(item.id.occurrence, leaveFlows([]), [], WriteRule.Outward));
      return committed(signal(completed, {
        tag: SignalTag.Begin,
        request: beginRequest({ element: item.element, scope: item.scope, continuation: { tag: ContinuationTag.Compensation, run: head[1] } }),
      }));
    }
  }
  return assertNever(phase);
}

/**
 * Lean's `setJobRetries` (`Hooks.setJobRetries`): the job or Timer item keeps waiting with `retries` left, CIB's
 * `JobEntity#setRetries` (`JobEntity.java:312-330`), due at `dueMs` when a retry cycle moved it (`failedRun`; a Timer's
 * deadline is its job's due date): a fall to none opens its incident, as its next generation
 * (`failures`), whose cancellation the profile fixes now, as an effect incident's (`effectResult` in `feature/work.ts`);
 * a rise above none resolves it, and nothing holds a job's open (`incidentHeld`). A cycle Timer's first failure also
 * arms its next occurrence (`followUp`), on the subscription the Timer's element is, a boundary or a start Event.
 */
export function setJobRetries(ctx: Ctx, item: OpenItem, retries: number, dueMs: number | null, state: State): Outcome {
  const view = openKindView(item.kind);
  const job = view.job;
  if (job !== null) {
    const opens = retries === 0 && job.retries !== 0;
    return committed(rekindItem(state, item.id, {
      tag: OpenKindTag.Job,
      detail: {
        ...job,
        retries,
        dueMs: dueMs ?? job.dueMs,
        incidentHeld: false,
        failures: opens ? job.failures + 1 : job.failures,
        cancellable: opens ? ctx.program.options.incidentProcessCancellation : job.cancellable,
      },
    }));
  }
  const timer = view.timer;
  if (timer === null) return semanticFailure(SemanticCause.Invariant, "job-retries-without-job");
  const opens = retries === 0 && timer.retries !== 0;
  const failed: OpenKind = {
    tag: OpenKindTag.Timer,
    detail: {
      ...timer,
      deadlineMs: dueMs ?? timer.deadlineMs,
      retries,
      failures: opens ? timer.failures + 1 : timer.failures,
      cancellable: opens ? ctx.program.options.incidentProcessCancellation : timer.cancellable,
    },
  };
  const next = followUp(timer);
  if (next === null) return committed(rekindItem(state, item.id, failed));
  const element = programElement(ctx.program, item.element);
  if (programBoundary(ctx.program, item.element) === null && (element === null || elementStart(element) === null)) {
    return semanticFailure(SemanticCause.Invariant, "timer-follow-up-without-subscription");
  }
  const armed = openSubscription(state, { tag: OpenKindTag.Timer, detail: next }, item.element, item.scope, item.site)[0];
  return committed(rekindItem(armed, item.id, failed));
}

/**
 * Lean's `jobDue`: whether `fired` fires a job due at `dueMs`: at that time, which the clock has reached, as a Timer's
 * firing must name its deadline (`admitFiring`); CIB's job executor acquires a job only once it is due, and the CIB
 * runner executes one only at its due date (`CibSevenCommandExecutor.java:326`). A host that wakes later states the later
 * time as the input's own.
 */
function jobDue(fired: Fired, dueMs: number, state: State): boolean {
  switch (fired.tag) {
    case FiredTag.Timer:
      return fired.logicalTimeMs === dueMs && dueMs <= state.logicalTimeMs;
    case FiredTag.Message:
    case FiredTag.Signal:
    case FiredTag.Condition:
      return false;
  }
  return assertNever(fired);
}

/**
 * `Hooks.trigger`: the item's element is a boundary, a catch Event or an Event Sub-Process start Event, or the item is an
 * asynchronous continuation's job (`fireJob`) or a Multi-Instance instance's (`fireInstance`), which fires only when due
 * (`jobDue`).
 */
export function trigger(hooks: SubscriptionsHooks, ctx: Ctx, item: OpenItem, fired: Fired, state: State): Outcome {
  const view = openKindView(item.kind);
  if (retriesExhausted(view)) return failed(FailureTag.Rejected, "job-retries-exhausted");
  const element = programElement(ctx.program, item.element);
  const event = element === null ? null : elementEvent(element);
  const catchEvent = event === null ? null : eventPayloadCatch(event[1]);
  const site = item.site;
  switch (site.tag) {
    case ItemSiteTag.Job: {
      const job = view.job;
      if (job === null) return semanticFailure(SemanticCause.Invariant, "trigger-without-subscription");
      return jobDue(fired, job.dueMs, state) ? fireJob(ctx, item, job, state) : failed(FailureTag.Rejected, "job-not-due");
    }
    case ItemSiteTag.Staged: {
      const job = view.job;
      if (job === null) return semanticFailure(SemanticCause.Invariant, "trigger-without-subscription");
      return jobDue(fired, job.dueMs, state) ? fireInstance(item, state) : failed(FailureTag.Rejected, "job-not-due");
    }
    case ItemSiteTag.Boundary: {
      const boundary = programBoundary(ctx.program, item.element);
      if (boundary === null) return semanticFailure(SemanticCause.Invariant, "trigger-without-subscription");
      return fireBoundary(hooks, ctx, boundary[1], site.host, item, fired, state);
    }
    case ItemSiteTag.Arm:
      if (catchEvent === null) return semanticFailure(SemanticCause.Invariant, "trigger-without-subscription");
      return fireCatch(hooks, ctx, catchEvent, site.gateway, item, fired, state);
    case ItemSiteTag.Wait:
      if (catchEvent === null) return semanticFailure(SemanticCause.Invariant, "trigger-without-subscription");
      return fireCatch(hooks, ctx, catchEvent, null, item, fired, state);
    case ItemSiteTag.Start: {
      const start = element === null ? null : elementStart(element);
      const eventSubProcess = start === null ? null : start[0].parent;
      if (eventSubProcess === null) return semanticFailure(SemanticCause.Invariant, "trigger-without-subscription");
      return fireEventStart(hooks, ctx, eventSubProcess, item, fired, state);
    }
  }
  return assertNever(site);
}

/** `Hooks.arriveCatch`: the catch Event's occurrence waits on its subscription. */
export function arriveCatch(ctx: Ctx, _header: Header, _payload: EventPayload, subscription: Subscription, occurrence: Occurrence, state: State): Outcome {
  const values = evalContext(state, ctx.program, occurrence.scope);
  const kind = waitKind(ctx, { values, names: values, repeats: false }, subscription);
  if (!kind.ok) return failedWith(kind.failure);
  // Admission refuses every trigger reaching `null` here (`event.catch.error`, `.escalation`, `.compensation`, `.cancel`);
  // the code names the first.
  if (kind.value === null) return failed(FailureTag.Unsupported, "event-catch-error");
  const [opened, key] = openItemKey(state, kind.value, occurrence);
  const item = itemAt(opened.openItems, key);
  if (item === undefined) return committed(opened);
  const evaluated = armed(ctx, subscription, item, opened);
  if (!evaluated.ok) return failedWith(evaluated.failure);
  const [armedState, fires] = evaluated.value;
  return committed(fires ? fireAll(null, [item], armedState) : armedState);
}

/** `Hooks.leave`: a completing occurrence's attached items go. */
export function leave(_ctx: Ctx, occurrence: Occurrence, state: State): Outcome {
  return committed(disarm(state, occurrence.id));
}

// Catching raised events

function errorFacts(raised: Raised): readonly [string, string | null] | null {
  switch (raised.tag) {
    case RaisedTag.Error:
      return [raised.code, raised.message];
    case RaisedTag.Escalation:
    case RaisedTag.Cancel:
      return null;
  }
  return assertNever(raised);
}

function escalationCode(raised: Raised): string | null {
  switch (raised.tag) {
    case RaisedTag.Escalation:
      return raised.code;
    case RaisedTag.Error:
    case RaisedTag.Cancel:
      return null;
  }
  return assertNever(raised);
}

/**
 * An exact code catches at precedence 0, a catch-all (no code) at 1: at one catching level an exact code precedes a
 * catch-all (CIB `ErrorEventDefinition#getPrecedence`, CIB-INT-0010; Table 10.88 lets both catch).
 */
function codePrecedence(catcher: string | null, code: string): number | null {
  if (catcher === null) return 1;
  return catcher === code ? 0 : null;
}

/** A catch variable's write, when the catcher names one. */
function caughtVariable(name: string | null, value: Value): readonly Binding[] {
  return name === null ? [] : [[name, value]];
}

/**
 * `Ctx.catches`: how `trigger` catches `raised`, lower rank first, and what the catch writes (`camunda:errorCodeVariable`
 * and its siblings).
 */
export function catches(raised: Raised, trigger: Trigger): Catch | null {
  switch (trigger.tag) {
    case TriggerTag.Error: {
      const facts = errorFacts(raised);
      const rank = facts === null ? null : codePrecedence(trigger.payload.code, facts[0]);
      if (facts === null || rank === null) return null;
      const message: Value = facts[1] === null ? untypedNull : { tag: ValueTag.String, value: facts[1] };
      return {
        rank,
        writes: [
          ...caughtVariable(trigger.payload.codeVariable, { tag: ValueTag.String, value: facts[0] }),
          ...caughtVariable(trigger.payload.messageVariable, message),
        ],
      };
    }
    case TriggerTag.Escalation: {
      const code = escalationCode(raised);
      const rank = code === null ? null : codePrecedence(trigger.payload.code, code);
      if (code === null || rank === null) return null;
      return { rank, writes: caughtVariable(trigger.payload.codeVariable, { tag: ValueTag.String, value: code }) };
    }
    case TriggerTag.Cancel:
      return raisedIsCancel(raised) ? { rank: 0, writes: [] } : null;
    case TriggerTag.Signal:
    case TriggerTag.Compensation:
    case TriggerTag.Timer:
    case TriggerTag.Message:
    case TriggerTag.Condition:
    case TriggerTag.Unlisted:
      return null;
  }
  return assertNever(trigger);
}

/** Whether a trigger's start Event takes `isInterrupting`: BPMN 2.0.2 Table 10.87 does not apply it to a Compensation one. */
const takesInterrupting: Record<TriggerTag, boolean> = {
  [TriggerTag.Timer]: true, [TriggerTag.Message]: true, [TriggerTag.Signal]: true, [TriggerTag.Condition]: true,
  [TriggerTag.Error]: true, [TriggerTag.Escalation]: true, [TriggerTag.Compensation]: false, [TriggerTag.Cancel]: true,
  [TriggerTag.Unlisted]: true,
};

/**
 * Whether an Event Sub-Process whose start is `start` and declares `isInterrupting` as `declared` interrupts its parent: as
 * declared, except a Compensation start, whose handler interrupts nothing whatever the IL carries. `Ctx.eventStart`
 * reads every interruption through it; admission through `admission/subscriptions.ts#startInterrupts`.
 */
export const startInterrupts = (start: Subscription, declared: boolean): boolean => declared && takesInterrupting[start.trigger.tag];
