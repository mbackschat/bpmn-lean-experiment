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
import { programJobPrioritySource, programStandingEventStart,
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
  programRootStart,
  programTarget,
  valueSourceLiteral,
  type Boundary,
  type ElementId,
  type FlowId,
  type GatewayPayload,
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
  type FailedRun,
  type JobDetail,
  leaveOutgoing,
  localScope,
  messageChannelEquals,
  occurrenceOf,
  openItem,
  openKindView,
  timerFollowUp,
  timerIncidentOpen,
  type WaitView,
  openSubscription,
  ownScope,
  ownVariables,
  optionalChannelEquals,
  publishedIn,
  raisedIsCancel,
  root,
  openItemAttachedTo,
  compareOccurrenceId, compareScopeOccurrenceId, itemList, DeliveryTriggerTag, SignalReach, type SignalWaitDetail,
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
  type WriteEvent,
  calledRoot,
  childrenOf,
  visible,
  SemanticCause,
  semanticFailure,
  inOpenOrder, type OccurrenceId,
  scopeHead,
  scopeOf,
  recordDropped,
  requested,
  type ItemSite, ItemSiteTag, itemByElement, itemsIn, openItemPassive,
  outputValues, scopeSource, stands,
} from "../state.js";
import { jobPriority,
  EvaluationTag, admitValues, attachedItems, boundaryFire, deliveryTriggerChannel, evalContext,
  messageTriggerChannel, ctxPositionLe, disarm, ownItems, rekindItem, withdrawHeld, withdrawHeldOf, withdrawHost, withdrawInside, withdrawOccurrence, type Catch, type Ctx,
  ClassifiedTag, TimerKind, armAt as armTimer, classify, dynamicCode, nameWithinBound,
} from "../hooks.js";
import {
  conditionOf, evaluateItem, evaluateItems, fireAll, offerBeside, predicateHolds, region, resolveContests, withdrawal, withdrawalRemoves,
} from "./subscriptions/conditions.js";
import { hostLocalFree, payloadBindings, signalDelivered, signalVariables } from "./subscriptions/delivery.js";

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
  /** The priority source of the job a Timer subscription creates, evaluated from `values` as the Timer opens. */
  readonly jobPriority: ValueSource | null;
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
      const priority = jobPriority(ctx, arming.values, arming.jobPriority);
      if (!priority.ok) return failedWith(priority.failure);
      return committed({
        deadlineMs: armedTimer.deadlineMs, recurrence: arming.repeats ? armedTimer.recurrence : null, retries: null, failures: 0,
        ...(priority.value === null ? {} : { priority: priority.value }), cancellable: false,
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

/**
 * Lean's `timeoutDetail`: the Timer of a User Task's timeout listener, which may repeat (`TimerDeclarationImpl.java`, R-N4),
 * its job's priority the task's, the inner activity's of a looping one.
 */
export function timeoutDetail(ctx: Ctx, context: EvalContext, task: ElementId, trigger: TimerTrigger): Result<TimerDetail> {
  return timerDetail(ctx, { values: context, names: context, repeats: true, jobPriority: programJobPrioritySource(ctx.program, task, true) }, trigger);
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

/** Open the item a subscription opens, unevaluated, or nothing for a trigger that propagation delivers. */
function subscribe(
  ctx: Ctx, arming: Arming, state: State, subscription: Subscription, element: ElementId, scope: ScopeOccurrenceId, site: ItemSite,
): Outcome {
  const kind = waitKind(ctx, arming, subscription);
  if (!kind.ok) return failedWith(kind.failure);
  return committed(kind.value === null ? state : openSubscription(state, kind.value, element, scope, site)[0]);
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

/** Run `each` over `entries` in order, each on the state the one before left. */
function inTurn<T>(state: State, entries: readonly T[], each: (state: State, entry: T) => Outcome): Outcome {
  let current = state;
  for (const entry of entries) {
    const next = each(current, entry);
    if (!next.ok) return next;
    current = next.value;
  }
  return committed(current);
}

/**
 * Open an Event-Based Gateway's arms inside the begin of its occurrence `host`: one subscription per arm, the catch Events
 * the gateway's outgoing flows reach, attached to the occurrence in its scope occurrence. A Receive Task arm would need
 * the work feature's wait and is refused (`gateway.eventBased.receiveArm` at admission).
 */
function gatewayArms(ctx: Ctx, host: Occurrence, payload: GatewayPayload, state: State): Outcome {
  return inTurn(state, payload.outgoing, (current, flow) => {
    const target = programTarget(ctx.program, flow);
    const element = target === null ? null : programElement(ctx.program, target);
    const event = element === null ? null : elementEvent(element);
    const subscription = event === null ? null : eventPayloadCatch(event[1]);
    if (event === null || subscription === null) return failed(FailureTag.Unsupported, "gateway-event-based-receive-arm");
    const values = evalContext(current, ctx.program, host.scope);
    const arming = { values, names: values, repeats: false, jobPriority: programJobPrioritySource(ctx.program, event[0].id, false) };
    return subscribe(ctx, arming, current, subscription, event[0].id, host.scope,
      { tag: ItemSiteTag.Arm, gateway: host.id });
  });
}

/**
 * Open, when `boundaries` asks, what a begun occurrence's element attaches to it: an Activity's boundaries, or an
 * Event-Based Gateway's arms (`gatewayArms`).
 */
function openHost(ctx: Ctx, host: Occurrence, boundaries: boolean, state: State): Outcome {
  if (!boundaries) return committed(state);
  const found = programElement(ctx.program, host.element);
  const envelope = found === null ? null : elementEnvelope(found);
  if (envelope === null) {
    const gateway = found === null ? null : elementGateway(found);
    return gateway === null ? semanticFailure(SemanticCause.Invariant, "arm-without-envelope") : gatewayArms(ctx, host, gateway[1], state);
  }
  return inTurn(state, envelope.boundaries, (current, boundary) => {
    const arming = {
      values: evalContext(current, ctx.program, ownScope(current, host.id, host.scope)),
      names: evalContext(current, ctx.program, host.scope), repeats: !boundary.interrupting,
      jobPriority: programJobPrioritySource(ctx.program, boundary.id, false),
    };
    return subscribe(ctx, arming, current, boundary.subscription, boundary.id, host.scope, { tag: ItemSiteTag.Boundary, host: host.id });
  });
}

/**
 * Open the item of an Event Sub-Process's start in `scope`, none for a start that opens none. Such a start needs no start
 * Event: a Compensation Event Sub-Process's trigger is carried by its `ScopeKind`.
 */
function openStart(
  ctx: Ctx, scope: ScopeOccurrenceId, state: State, start: ElementId | null, subscription: Subscription, interrupting: boolean,
): Outcome {
  const arming = {
    values: evalContext(state, ctx.program, scope), names: enclosingContext(ctx.program, state, scope), repeats: !interrupting,
    jobPriority: start === null ? null : programJobPrioritySource(ctx.program, start, false),
  };
  const kind = waitKind(ctx, arming, subscription);
  if (!kind.ok) return failedWith(kind.failure);
  if (start !== null) return subscribe(ctx, arming, state, subscription, start, scope, { tag: ItemSiteTag.Start });
  return kind.value === null ? committed(state) : semanticFailure(SemanticCause.Invariant, "event-subprocess-without-start");
}

/**
 * Open the Event Sub-Process starts of the scope occurrence `scope` (`childrenOf`: a called root's are its called
 * process's) as passive items on their start Events.
 */
function openStarts(ctx: Ctx, scope: ScopeOccurrenceId, state: State): Outcome {
  return inTurn(state, childrenOf(state, ctx.program, scope), (current, child) => {
    const declared = elementScope(child);
    const started = declared === null ? null : ctx.eventStart(declared[1]);
    if (declared === null || started === null) return committed(current);
    return openStart(ctx, scope, current, startEvent(ctx, declared[0].id), started[0], started[1]);
  });
}

/** `Hooks.openRoot`: open the root's Event Sub-Process starts. */
export function openRoot(ctx: Ctx, state: State): Outcome {
  return openStarts(ctx, root, state);
}

/**
 * `Hooks.openBegun`: open, inside the begin of `host`, what its element attaches to it when `boundaries` asks (`openHost`),
 * then the Event Sub-Process starts of the scope occurrence `opened` its entry entered (`openStarts`). The root's starts
 * stand already when a root start begins, begun or stood as a job (`openRoot`, `step.ts#openRootStart`).
 */
export function openBegun(ctx: Ctx, host: Occurrence, boundaries: boolean, opened: ScopeOccurrenceId | null, state: State): Outcome {
  const hosted = openHost(ctx, host, boundaries, state);
  if (!hosted.ok || opened === null) return hosted;
  return opened === root && programRootStart(ctx.program, host.element) !== null ? hosted : openStarts(ctx, opened, hosted.value);
}

/**
 * The items standing on the Event Sub-Process starts of the scope occurrence `scope`, in the starts' order. An interrupting
 * start that fired while the root's start stood as a job withdrew that job (`fireEventStart`), so at the job's run each
 * start still has its one item.
 */
function standingStarts(ctx: Ctx, state: State, scope: ScopeOccurrenceId): readonly OpenItem[] {
  return childrenOf(state, ctx.program, scope).flatMap((child) => {
    const declared = elementScope(child);
    if (declared === null || ctx.eventStart(declared[1]) === null) return [];
    const start = startEvent(ctx, declared[0].id);
    const standing = start === null ? undefined : itemsIn(state.elements, state.openItems, itemByElement, start, compareStrings)
      .find((item) => item.scope === scope && openItemPassive(item));
    return standing === undefined ? [] : [standing];
  });
}

/** Whether `item` is one the begin of `host` opens: hung on it, its own, or a start in the scope occurrence it entered. */
export function opensItem(host: Occurrence, opened: ScopeOccurrenceId | null, item: OpenItem): boolean {
  return item.id.occurrence === host.id || openItemAttachedTo(item) === host.id || (opened !== null && item.scope === opened);
}

/**
 * `Hooks.evaluateBegun`: the first evaluation (R-69's stage 4b) of the Conditionals the begin of `host` opened, its
 * boundaries or arms when `boundaries` asks and the Event Sub-Process starts of the scope occurrence `opened`; the answer
 * is whether a firing interrupts `host` (`interrupts`). The host's items and those starts are enabled together (BPMN 2.0.2
 * §13.5.3, §13.5.4), so it is one evaluation, whose contests join (SUBSCRIPTIONS-SPEC "Conditions", CIB-LIM-0053). A
 * Call's called root opens nothing here: its starts belong to its start Event's begin, inside the Call's behaviour, as CIB
 * starts the called instance from `CallActivityBehavior.execute`; nor does a Multi-Instance body, whose instances' scopes
 * open as they begin. The items are read off the state (`attachedItems`, DC21) and ordered as they were opened. The start
 * listeners' `writes` are offered first to every open item but these (`offerBeside`, `opensItem`), which their evaluation
 * reads instead, so no item is evaluated twice for one write; a firing of that offer interrupts `host` too. A completion's
 * end listeners' writes come here with nothing to open or evaluate (`step/begin.ts#listenEnd`), so they reach every open
 * item.
 */
export function evaluateBegun(
  ctx: Ctx, host: Occurrence, boundaries: boolean, opened: ScopeOccurrenceId | null, writes: readonly WriteEvent[],
  entered: State,
): Result<readonly [State, boolean]> {
  const beside = offerBeside((item) => opensItem(host, opened, item), ctx, writes, entered);
  if (!beside.ok) return failedWith(beside.failure);
  const [state, wrote] = beside.value;
  const attached = boundaries ? inOpenOrder(ctxPositionLe(ctx, state), attachedItems(state, host.id)) : [];
  const evaluated = evaluateItems(ctx, [...attached, ...(opened === null ? [] : standingStarts(ctx, state, opened))], state);
  if (!evaluated.ok) return failedWith(evaluated.failure);
  const [current, fired] = evaluated.value;
  const resolved = resolveContests(ctx, current, [], fired);
  if (!resolved.ok) return failedWith(resolved.failure);
  const [firings, dropped] = resolved.value;
  const after = fireAll(null, firings, recordDropped(current, dropped));
  return committed([after, [...wrote, ...firings].some((item) => interrupts(ctx, after, host, opened, item))]);
}

/** Whether firing `item` withdraws a region that holds the scope occurrence `scope` (Lean's `withdrawal … region`). */
function withdrawsAround(ctx: Ctx, state: State, scope: ScopeOccurrenceId, item: OpenItem): boolean {
  const withdraw = withdrawal(ctx, item);
  return withdraw !== null && region(state, withdraw).includes(scope);
}

/** Lean's `evaluateRoot`: `evaluateBegun` for the root's Event Sub-Process starts, before the root's start Event begins. */
export function evaluateRoot(ctx: Ctx, writes: readonly WriteEvent[], state: State): Result<readonly [State, boolean]> {
  const beside = offerBeside((item) => item.scope === root, ctx, writes, state);
  if (!beside.ok) return failedWith(beside.failure);
  const [offered, wrote] = beside.value;
  const evaluated = evaluateItems(ctx, standingStarts(ctx, offered, root), offered);
  if (!evaluated.ok) return failedWith(evaluated.failure);
  const [current, fired] = evaluated.value;
  const resolved = resolveContests(ctx, current, [], fired);
  if (!resolved.ok) return failedWith(resolved.failure);
  const [firings, dropped] = resolved.value;
  const after = fireAll(null, firings, recordDropped(current, dropped));
  return committed([after, [...wrote, ...firings].some((item) => withdrawsAround(ctx, after, root, item))]);
}

/**
 * Lean's `evaluateTaken`: `Hooks.evaluateTaken`, a take's listener writes offered to every open item, the answer whether
 * a firing removes the scope occurrence `scope` the flow lies in, whose target then does not begin.
 */
export function evaluateTaken(
  ctx: Ctx, scope: ScopeOccurrenceId, writes: readonly WriteEvent[], state: State,
): Result<readonly [State, boolean]> {
  const beside = offerBeside(() => false, ctx, writes, state);
  if (!beside.ok) return failedWith(beside.failure);
  const [after, wrote] = beside.value;
  return committed([after, wrote.some((item) => withdrawsAround(ctx, after, scope, item))]);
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
  readonly standBefore: (ctx: Ctx, element: ElementId, incoming: FlowId | null, scope: ScopeOccurrenceId, state: State) => Outcome;
}

export const defaultSubscriptionsHooks: SubscriptionsHooks = {
  correlationAccepts: () => semanticFailure(SemanticCause.Invariant, "subscriptions-correlation"), // a registry without the hook
  standBefore: () => semanticFailure(SemanticCause.Invariant, "subscriptions-standBefore"), // a registry without the hook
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
 * What remains of a fired subscription that does not interrupt: a Message subscription stays open with the same
 * identity, a cycle Timer opens its next occurrence (`timerFollowUp`) keeping its attachment, and any other Timer closes. The
 * result is the reservation the firing may begin, `null` when the item stays open, whose identity then remains the
 * subscription's.
 */
function afterFiring(state: State, item: OpenItem): readonly [State, OccurrenceId | null] {
  const timer = openKindView(item.kind).timer;
  if (timer === null) return [state, null];
  const closed = closeItem(state, item.id);
  const next = timerFollowUp(timer);
  if (next === null) return [closed, item.id.occurrence];
  const kind: OpenKind = { tag: OpenKindTag.Timer, detail: next };
  return [openSubscription(closed, kind, item.element, item.scope, item.site)[0], item.id.occurrence];
}

/**
 * A boundary fired on its `host` (`ItemSiteTag.Boundary`): an interrupting one cancels its host, a non-interrupting one leaves
 * it running; either way the boundary's occurrence begins and leaves on its flows in the host's scope (BPMN 2.0.2
 * §13.5.3, §10.5.6).
 */
/**
 * Lean's `standBoundary`: a boundary marked `asyncBefore` fired (R-37). CIB writes the trigger's payload and cancels an
 * interrupting boundary's host at the firing, then makes the boundary's start a job (`EventHandlerImpl.java:55-74`,
 * `PvmExecutionImpl.java:632-648`). The host's withdrawal drops the fired item with its reservation; a Message item that
 * does not interrupt stays open with its own; the values are written outward from the item's scope occurrence, where the
 * job stands on the boundary's job counter, whose run begins the boundary afresh (`fireJob`).
 */
function standBoundary(
  hooks: SubscriptionsHooks, ctx: Ctx, boundary: Boundary, host: OccurrenceId, item: OpenItem, values: readonly Binding[],
  state: State,
): Outcome {
  const stood = (fired: State): Outcome => {
    const written = signal(fired, {
      tag: SignalTag.Write, scope: item.scope, writes: values, writer: { rule: WriteRule.Outward, source: scopeSource(fired, item.scope) },
    });
    return stands(written, item.scope) ? hooks.standBefore(ctx, boundary.id, null, item.scope, written)
      : semanticFailure(SemanticCause.Invariant, "boundary-scope-gone");
  };
  if (boundary.interrupting) {
    if (occurrenceOf(state, host) === null) return semanticFailure(SemanticCause.Invariant, "boundary-host-gone");
    return stood(signal(withdrawHeldOf(withdrawOccurrence(state, host), host), { tag: SignalTag.Cancel, occurrence: host }));
  }
  const [after, reserved] = afterFiring(state, item);
  // dynamic-only(mechanism CIB-LIM-0139): admission refuses every boundary's `asyncBefore` (`job.asynchronous.boundary`);
  // dropping the closed Timer's reservation is a removal of a record no frame record carries.
  return reserved === null ? stood(after) : failed(FailureTag.Unsupported, "job.asynchronous.repeatingTimerBoundary");
}

function fireBoundary(
  hooks: SubscriptionsHooks, ctx: Ctx, boundary: Boundary, host: OccurrenceId, item: OpenItem, fired: Fired, state: State,
): Outcome {
  const admitted = hostLocalFree(host, admitFiring(hooks, ctx, boundary.subscription, item, fired, state));
  if (!admitted.ok) return failedWith(admitted.failure);
  const [current, values] = admitted.value;
  if (boundary.envelope.asyncBefore) return standBoundary(hooks, ctx, boundary, host, item, values, current);
  if (boundary.interrupting) {
    if (occurrenceOf(current, host) === null) return semanticFailure(SemanticCause.Invariant, "boundary-host-gone");
    const withdrawn = withdrawHeldOf(withdrawOccurrence(closeItem(current, item.id), host), host);
    return committed(boundaryFire(boundary, host, item.id.occurrence, item.scope, values, withdrawn));
  }
  const [after, reserved] = afterFiring(current, item);
  return committed(boundaryFire(boundary, null, reserved, item.scope, values, after));
}

/**
 * A catch Event fired; an Event-Based Gateway arm (`ItemSiteTag.Arm`) also completes its `gateway`, which disarms the other
 * arms. CIB sets the values on the catch's own execution (`EventHandlerImpl.java:56-58`), so one of a name the catch's frame
 * holds (R-16) is that local and ends with the catch; the others are written outward.
 */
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
    : signal(disarm(closed, gateway), completeSignal(gateway, leaveFlows([]), outputValues([]), WriteRule.Outward));
  const frame = localScope(state, item.id.occurrence);
  const held = frame === null ? [] : ownVariables(state, frame).map(([name]) => name);
  const outward = values.filter(([name]) => !held.includes(name));
  return committed(signal(disarmed, completeSignal(item.id.occurrence, leaveOutgoing, outputValues(outward), WriteRule.Outward)));
}

/**
 * An Event Sub-Process start fired: an interrupting start closes and at once withdraws the boundaries of the
 * Sub-Process it interrupts (`withdrawHost`, CIB-INT-0044) and every item inside its scope occurrence, so a later
 * receiver of the same stimulus finds them gone; a non-interrupting one continues as `afterFiring` says. The scopes
 * feature starts the occurrence, which begins the start Event with the reservation, if any; the values the firing
 * admitted are written outward from the new occurrence once it is entered (`step.ts#writeStart`), never installed as
 * its locals. A start that stands its `asyncBefore` as a job (`programStandingEventStart`, R-37) hands the Event
 * Sub-Process no reservation: an interrupting one's goes with the scope occurrence it clears; a closed Timer's is refused.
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
  const standing = programStandingEventStart(ctx.program, eventSubProcess) === item.element;
  if (interrupting) {
    const cleared = withdrawHeld(withdrawInside(withdrawHost(closeItem(current, item.id), item.scope), item.scope), item.scope);
    return committed(signal(cleared, {
      tag: SignalTag.Begin,
      request: beginRequest({ element: eventSubProcess, scope: item.scope, writes: values, inner: standing ? null : item.id.occurrence }),
    }));
  }
  const [after, inner] = afterFiring(current, item);
  // dynamic-only(mechanism CIB-LIM-0139): admission refuses every start's mark (`job.asynchronous.start`); dropping the
  // closed Timer's reservation (R-37) is a removal of a record no frame record carries.
  if (standing && inner !== null) return failed(FailureTag.Unsupported, "job.asynchronous.repeatingTimerStart");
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
        ? committed(signal(closeItem(state, item.id), completeSignal(item.id.occurrence, leaveFlows([phase.flow]), outputValues([]), WriteRule.Outward)))
        : semanticFailure(SemanticCause.Invariant, "job-flow-unlisted");
    case JobPhaseTag.Before: {
      if (phase.incoming !== null && programTarget(ctx.program, phase.incoming) !== item.element) {
        return semanticFailure(SemanticCause.Invariant, "job-arrival-elsewhere");
      }
      const completed = signal(closeItem(state, item.id), completeSignal(item.id.occurrence, leaveFlows([]), outputValues([]), WriteRule.Outward));
      // A boundary's job (R-37, `standBoundary`) runs the boundary afresh in its host's scope occurrence, leaving by its flows.
      const boundary = programBoundary(ctx.program, item.element);
      return committed(signal(completed, boundary !== null
        ? { tag: SignalTag.Occur, element: item.element, scope: item.scope, leave: leaveFlows(boundary[1].outgoing), writes: [], rule: WriteRule.Outward }
        : { tag: SignalTag.Begin, request: beginRequest({ element: item.element, scope: item.scope, incoming: phase.incoming }) }));
    }
    case JobPhaseTag.Finish:
      return outgoing !== null && outgoing.length === 0
        ? committed(signal(closeItem(state, item.id), completeSignal(item.id.occurrence, leaveFlows([]), outputValues([]), WriteRule.Outward)))
        : semanticFailure(SemanticCause.Invariant, "job-finish-with-outflow");
    // An instance's `asyncAfter` job (R-04) completes its anchor by no flow, whose continuation counts the instance.
    case JobPhaseTag.Counted:
      return committed(signal(closeItem(state, item.id), completeSignal(item.id.occurrence, leaveFlows([]), outputValues([]), WriteRule.Outward)));
    // An instance's job stands at the `Staged` site, which `trigger` hands to `fireInstance`
    // (`Laws.Subscriptions.fireJob_unstaged`).
    case JobPhaseTag.Staged:
      return semanticFailure(SemanticCause.Invariant, "job-instance-at-job-site");
    // A Signal delivery job stands at the `Delivery` site, which `trigger` hands to `fireDelivery`
    // (`Laws.Subscriptions.fireJob_undelivered`).
    case JobPhaseTag.Delivery:
      return semanticFailure(SemanticCause.Invariant, "job-delivery-at-job-site");
    // A Compensation Event Sub-Process's job (R-07) stands in its handler context, whose key is the handler's child key of
    // the run's (Lean's `JobPhase.Stands`): its anchor completes by no flow and the handler begins afresh there, continuing
    // into that run. A key of another shape is unreachable (`Laws.Subscriptions.fireJob_handler`).
    case JobPhaseTag.Handler: {
      const head = scopeHead(item.scope);
      if (head === null) return semanticFailure(SemanticCause.Invariant, "job-handler-without-run");
      if (head[0].element !== item.element) return semanticFailure(SemanticCause.Invariant, "job-handler-elsewhere");
      const completed = signal(closeItem(state, item.id), completeSignal(item.id.occurrence, leaveFlows([]), outputValues([]), WriteRule.Outward));
      return committed(signal(completed, {
        tag: SignalTag.Begin,
        request: beginRequest({ element: item.element, scope: item.scope, continuation: { tag: ContinuationTag.Compensation, home: publishedIn(state, ctx.program, head[1]) } }),
      }));
    }
  }
  return assertNever(phase);
}

/**
 * Lean's `setJobRetries` (`Hooks.setJobRetries`): the job or Timer item keeps waiting with `retries` left, CIB's
 * `JobEntity#setRetries` (`JobEntity.java:312-330`); a run that failed (`failed`) leaves its failure on it, and is due again
 * where a retry cycle moved it (`failedRun`; a Timer's deadline is its job's due date): a fall to none opens its incident, as its next generation
 * (`failures`), whose cancellation the profile fixes now, as an effect incident's (`effectResult` in `feature/work.ts`);
 * a rise above none resolves it, and nothing holds a job's open (`incidentHeld`). A cycle Timer's first failure also
 * arms its next occurrence (`timerFollowUp`), at the Timer's own site.
 */
export function setJobRetries(ctx: Ctx, item: OpenItem, retries: number, failed: FailedRun | null, state: State): Outcome {
  const dueMs = failed?.dueMs ?? null;
  const left = failed === null ? {} : { lastFailure: failed.failure };
  const view = openKindView(item.kind);
  const job = view.job;
  if (job !== null) {
    const opens = retries === 0 && job.retries !== 0;
    return committed(rekindItem(state, item.id, {
      tag: OpenKindTag.Job,
      detail: {
        ...job,
        ...left,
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
  const waiting: OpenKind = {
    tag: OpenKindTag.Timer,
    detail: {
      ...timer,
      ...left,
      deadlineMs: dueMs ?? timer.deadlineMs,
      retries,
      failures: opens ? timer.failures + 1 : timer.failures,
      cancellable: opens ? ctx.program.options.incidentProcessCancellation : timer.cancellable,
    },
  };
  const next = timerFollowUp(timer);
  if (next === null) return committed(rekindItem(state, item.id, waiting));
  const armed = openSubscription(state, { tag: OpenKindTag.Timer, detail: next }, item.element, item.scope, item.site)[0];
  return committed(rekindItem(armed, item.id, waiting));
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
      return scheduledSignal(fired) ? scheduleDelivery(item, site.gateway, state)
        : fireCatch(hooks, ctx, catchEvent, site.gateway, item, fired, state);
    case ItemSiteTag.Wait:
      if (catchEvent === null) return semanticFailure(SemanticCause.Invariant, "trigger-without-subscription");
      return scheduledSignal(fired) ? scheduleDelivery(item, item.id.occurrence, state)
        : fireCatch(hooks, ctx, catchEvent, null, item, fired, state);
    case ItemSiteTag.Start: {
      const start = element === null ? null : elementStart(element);
      const eventSubProcess = start === null ? null : start[0].parent;
      if (eventSubProcess === null) return semanticFailure(SemanticCause.Invariant, "trigger-without-subscription");
      return fireEventStart(hooks, ctx, eventSubProcess, item, fired, state);
    }
    // A timeout's Timer stands at its User Task, whose firings `fireItem` hands to `triggerActivity`.
    case ItemSiteTag.Timeout:
      return semanticFailure(SemanticCause.Invariant, "trigger-without-subscription");
    case ItemSiteTag.Delivery: {
      const job = view.job;
      if (job === null) return semanticFailure(SemanticCause.Invariant, "trigger-without-subscription");
      return jobDue(fired, job.dueMs, state) ? fireDelivery(item, site.host, state) : failed(FailureTag.Rejected, "job-not-due");
    }
  }
  return assertNever(site);
}

/** Lean's `scheduledSignal`: whether `fired` is a Signal thrown with `camunda:async` (`SignalReach.Scheduled`). */
function scheduledSignal(fired: Fired): boolean {
  switch (fired.tag) {
    case FiredTag.Signal: {
      const trigger = fired.firing.trigger;
      switch (trigger.tag) {
        case DeliveryTriggerTag.Signal:
          switch (trigger.reach) {
            case SignalReach.Scheduled: return true;
            case SignalReach.Targeted: case SignalReach.Broadcast: return false;
          }
          return assertNever(trigger.reach);
        case DeliveryTriggerTag.Message: return false;
      }
      return assertNever(trigger);
    }
    case FiredTag.Timer: case FiredTag.Message: case FiredTag.Condition: return false;
  }
  return assertNever(fired);
}

/**
 * Lean's `scheduleDelivery`: a Signal thrown with `camunda:async` at a catch Event or an Event-Based Gateway arm (R-35):
 * a delivery job on the catch's job counter, due now, hanging on `host`, the catch's occurrence or the gateway's, so it
 * goes with it. CIB creates one per subscription that declares a job, the intermediate catch's
 * (`BpmnParse.java:3506-3527`), and drops the payload, which its run does not carry (CIB-EXT-0073). Where CIB keeps the
 * job once its subscription is gone and its execution survives, running it as a no-op
 * (`ProcessEventJobHandler.java:42-45`), the kernel withdraws it with its host (CIB-LIM-0181). The host is begun in the
 * item's scope occurrence, so the check is unreachable from a well-formed state
 * (`Laws.Subscriptions.scheduleDelivery_hosted`).
 */
function scheduleDelivery(item: OpenItem, host: OccurrenceId, state: State): Outcome {
  const held = occurrenceOf(state, host);
  if (held === null || !held.begun || compareScopeOccurrenceId(held.scope, item.scope) !== 0) {
    return semanticFailure(SemanticCause.Invariant, "delivery-host-unbegun");
  }
  const job: JobDetail = {
    phase: { tag: JobPhaseTag.Delivery }, dueMs: state.logicalTimeMs, retries: null, failures: 0, cancellable: false, incidentHeld: false,
  };
  return committed(openSubscription(state, { tag: OpenKindTag.Job, detail: job }, item.element, item.scope,
    { tag: ItemSiteTag.Delivery, host: held.id })[0]);
}

/** Lean's `deliveryTarget`: the Signal item a delivery job at `element` on `host` delivers to, a catch's wait or an arm. */
function deliveryTarget(state: State, element: string, host: OccurrenceId): readonly [OpenItem, SignalWaitDetail] | null {
  for (const item of itemList(state.openItems)) {
    const attached = openItemAttachedTo(item);
    if (item.element !== element) continue;
    if (compareOccurrenceId(item.id.occurrence, host) !== 0 && (attached === null || compareOccurrenceId(attached, host) !== 0)) continue;
    const detail = openKindView(item.kind).signal;
    if (detail !== null) return [item, detail];
  }
  return null;
}

/**
 * Lean's `fireDelivery`: a Signal delivery job's run (R-35): its anchor completes by no flow and the Signal item it
 * delivers to fires with no variables, as `eventReceived(null, false)` delivers none (`ProcessEventJobHandler.java:42-45`,
 * `SignalEventHandler.java:61-73`). With that item gone the run fires nothing, as CIB's job runs as a no-op once its
 * subscription is gone (`:42-45`).
 */
function fireDelivery(item: OpenItem, host: OccurrenceId, state: State): Outcome {
  const completed = signal(closeItem(state, item.id), completeSignal(item.id.occurrence, leaveFlows([]), outputValues([]), WriteRule.Outward));
  const target = deliveryTarget(state, item.element, host);
  if (target === null) return committed(completed);
  const trigger = { tag: DeliveryTriggerTag.Signal, address: target[1].address, reach: SignalReach.Broadcast } as const;
  return committed(signal(completed, { tag: SignalTag.Fire, item: target[0].id, fired: { tag: FiredTag.Signal, firing: { trigger, payload: null, variables: [] } } }));
}

/**
 * `Hooks.openCatch`: the catch Event's occurrence waits on its subscription, its item opened and not yet evaluated. What the
 * subscription needs reads the catch's frame where the begin entered it first, which it does for a Timer alone (`eventEntry`
 * in `step/begin.ts`).
 */
export function openCatch(ctx: Ctx, subscription: Subscription, occurrence: Occurrence, state: State): Outcome {
  const values = evalContext(state, ctx.program, ownScope(state, occurrence.id, occurrence.scope));
  const arming = { values, names: values, repeats: false, jobPriority: programJobPrioritySource(ctx.program, occurrence.element, false) };
  const kind = waitKind(ctx, arming, subscription);
  if (!kind.ok) return failedWith(kind.failure);
  // Admission refuses every trigger reaching `null` here (`event.catch.error`, `.escalation`, `.compensation`, `.cancel`);
  // the code names the first.
  return kind.value === null ? failed(FailureTag.Unsupported, "event-catch-error") : committed(openItem(state, kind.value, occurrence));
}

/** `Hooks.behaveCatch`: the catch Event's own item, evaluated once where it is Conditional and fired when it holds. */
export function behaveCatch(ctx: Ctx, occurrence: Occurrence, state: State): Outcome {
  const evaluated = evaluateItems(ctx, ownItems(state, occurrence.id), state);
  return evaluated.ok ? committed(fireAll(null, evaluated.value[1], evaluated.value[0])) : failedWith(evaluated.failure);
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
