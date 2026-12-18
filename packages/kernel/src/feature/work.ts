/**
 * Work: what an Activity does, transcribed from `Kernel/Feature/Work.lean`.
 *
 * Owns matching on `Work`. An Activity's input mappings are evaluated once, when its occurrence begins, against the
 * variables visible from its scope occurrence; they become the Activity's local values (a User Task's published inputs,
 * an effect's arguments). A task without work completes at once; a User Task, a Service or Script Task's effect and a
 * Receive Task's Message open one item each, and the input that closes the item completes the Activity through the
 * pipeline.
 * The boundaries of a Multi-Instance Activity belong to its body, so an instance arms none.
 *
 * A BPMN error an effect reports leaves the Activity `raised`, then raises from it, so the catcher, which may be a
 * boundary of this Activity, finds nothing of the Activity left to interrupt. A technical failure turns the effect's
 * item into an incident with the same identity and attachments, which a retry turns back.
 */
import {
  ImplementationFamily, programTaskPrioritySource,
  ErrorPathOutputs,
  MappingDialect,
  MessageCorrelation,
  MultiInstanceCounters,
  LocalValues,
  OutputContext,
  SubmissionRule,
  TaskDescription,
  TechnicalFailure,
  ValueSourceTag,
  ValueTag,
  WorkTag,
  assertNever,
  candidateSplit,
  isAscii,
  parseJavaInt,
  taskPriority,
  utcInstant,
  withinJavaInt,
  elementActivity,
  elementEnvelope,
  multiInstanceCounterNames,
  programElement,
  type ActivityPayload,
  type Envelope,
  type EventPayload,
  type Header,
  type Mapping,
  type MultiInstance,
  type Program,
  type RuleWork,
  workUser,
  type TimerTrigger,
  type UserWork,
  type Value,
  type ValueSource,
  type ElementId,
  ElementTag,
  programFramesElement,
  workCall,
  workScopeInLoop,
  workResults,
  valueSourceLiteral,
  TaskOperations,
  programCallerDeployment,
} from "../il/types.js";
import { workService, type ExternalErrorDefinition } from "../il/types/work.js";
import {
  EffectOutcomeTag,
  FailureCauseTag,
  FailureTag,
  FiredTag,
  InstanceStatus,
  ItemSiteTag,
  OpenKindTag,
  RaisedTag,
  SignalTag,
  WriteRule,
  WriteSourceTag,
  occurrenceSource,
  type WriteSource,
  type Writer,
  committed,
  completeSignal,
  bindLocals,
  closeItem,
  enterScope,
  bindingFacts, recordOwned, recordWrites,
  failed,
  failedWith,
  IncidentSubjectTag,
  leaveFlows,
  leaveOutgoing,
  leaveRaised,
  localScope,
  occurrenceOf,
  openItem,
  openKindView,
  openSubscription,
  optionalChannelEquals,
  ownScope,
  signal,
  visible,
  type Binding,
  type IncidentDetail,
  type CorrelationMatch,
  type EffectOutcome,
  type EvalContext,
  type Fired,
  type Occurrence,
  type OpenItem,
  type OpenKind,
  type Origin,
  type Outcome,
  type Signal,
  type Result,
  type ScopeOccurrence,
  type ScopeOccurrenceId,
  type State,
  type TimerDetail,
  timerFollowUp,
  timerIncidentOpen,
  type UserTaskDetail,
  SemanticCause,
  semanticFailure,
  type OccurrenceId, ownVariables, insertVariableIfNew, type Variables, variableList, keyOf,
  requested,
  recordDecision, type DecisionEvaluation,
  activityOutputs, outputValues,
  Delegation, instanceSuspended, type UserTaskUpdate, UserTaskUpdateTag,
} from "../state.js";
import {
  jobPriority,
  EvaluationTag, ScopeRole, admitValues, ctxEvaluateMappings, ctxLastPath, ctxOutputReads, ctxRecordedIssuer, ctxRequireMappings, deliveryTriggerChannel, evalContext, hold,
  behind, cutCause, failedRun, inValueDomain, messageTriggerChannel, retryCycleOf, stateCrossJob, type Ctx,
  ctxActivityScope, ctxCompletionOutputs,
} from "../hooks.js";
import { rekindItem } from "../state/summarized.js";
import * as Call from "./work/call.js";
import * as Submission from "./work/submission.js";

/**
 * The neutral descriptor of a Script Task's effect
 * ([script semantics](../../../../docs/kernel/semantics/SCRIPT-SEMANTICS-SPEC.md), item 3).
 */
export const scriptProtocol = "urn:bpmn-lean:effect-protocol:script-v1";

/**
 * A Script Task's arguments: every variable visible from `scope`, one entry per name, its nearest owner's, in name
 * order ([script semantics](../../../../docs/kernel/semantics/SCRIPT-SEMANTICS-SPEC.md), item 3). The kernel
 * cannot know which names a script reads, so it commits them all when the effect opens.
 */
export function scriptSnapshot(program: Program, state: State, scope: ScopeOccurrenceId): readonly Binding[] {
  return variableList(visible(state, program, scope).reduce<Variables>((kept, [name, value]) => insertVariableIfNew(kept, name, value), null));
}

/** Open the item an Activity of a waiting kind waits on (Lean's `Laws.Work.Waits`). */
function openWork(kind: OpenKind, occurrence: Occurrence, state: State): State {
  return openItem(state, kind, occurrence);
}

/**
 * `Hooks.openTimers`: the Timers of a User Task's timeout listeners (R-N4), each on the task's job counter and hanging on
 * the task, opened by its begin after its boundaries, in declaration order (`ExecutionEntity.java:417-425`).
 */
export function openTimers(hooks: WorkHooks, ctx: Ctx, payload: ActivityPayload, occurrence: Occurrence, state: State): Outcome {
  let opened = state;
  for (const timeout of workUser(payload.work)?.timeouts ?? []) {
    const context = evalContext(opened, ctx.program, ownScope(opened, occurrence.id, occurrence.scope));
    const detail = hooks.timeoutDetail(ctx, context, occurrence.element, timeout.trigger);
    if (!detail.ok) return failedWith(detail.failure);
    const site = { tag: ItemSiteTag.Timeout, task: occurrence.id, listener: timeout.id } as const;
    opened = openSubscription(opened, { tag: OpenKindTag.Timer, detail: detail.value }, occurrence.element, occurrence.scope, site)[0];
  }
  return committed(opened);
}

/**
 * Lean's `fireTimeout`: a timeout listener's Timer ran (R-N4): its item closes and its anchor completes by no flow, a
 * repeating one opening its next occurrence first; the task keeps waiting (`TimerTaskListenerJobHandler.java:38-54`). One
 * without retries left is refused first, as `retriesExhausted` in `feature/subscriptions.ts` refuses any other Timer. The
 * listener's body is R-18's.
 */
function fireTimeout(item: OpenItem, timer: TimerDetail, logicalTimeMs: number, state: State): Outcome {
  if (timerIncidentOpen(timer)) return failed(FailureTag.Rejected, "job-retries-exhausted");
  if (logicalTimeMs !== timer.deadlineMs || timer.deadlineMs > state.logicalTimeMs) return failed(FailureTag.Rejected, "timer-not-due");
  const closed = closeItem(state, item.id);
  const next = timerFollowUp(timer);
  const armed = next === null ? closed
    : openSubscription(closed, { tag: OpenKindTag.Timer, detail: next }, item.element, item.scope, item.site)[0];
  return committed(signal(armed, completeSignal(item.id.occurrence, leaveFlows([]), outputValues([]), WriteRule.Outward)));
}

/**
 * A User Task field's value when the task opens: a literal's text, or an expression's value read from the task's own
 * scope after its input mappings (`UserTaskActivityBehavior.java:54-63`, `TaskDecorator#decorate`). A failing evaluation
 * throws in CIB, which rolls back the input that opened the task.
 */
function fieldValue(ctx: Ctx, context: EvalContext, source: ValueSource): Result<Value> {
  switch (source.tag) {
    case ValueSourceTag.Literal:
      return committed({ tag: ValueTag.String, value: source.value });
    case ValueSourceTag.Expression: {
      const evaluation = ctx.evaluate(context, source.body);
      switch (evaluation.tag) {
        case EvaluationTag.Value:
          return committed(evaluation.result);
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
  return assertNever(source);
}

/** An optional field read by `field`; an absent one is unset. */
function declaredField<T>(ctx: Ctx, context: EvalContext, field: (value: Value) => Result<T | null>,
  source: ValueSource | null): Result<T | null> {
  if (source === null) return committed(null);
  const value = fieldValue(ctx, context, source);
  return value.ok ? field(value.value) : value;
}

/**
 * The name or the assignee, which CIB casts to a String (`TaskDecorator.java:66-72`, `:154-158`): `null` leaves it
 * unset, and another type throws a `ClassCastException`, which rolls back the input that opened the task.
 */
function textField(code: string): (value: Value) => Result<string | null> {
  return (value) => {
    switch (value.tag) {
      case ValueTag.String:
        return committed(value.value);
      case ValueTag.Null:
        return committed(null);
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
        return failed(FailureTag.RolledBack, code);
    }
    return assertNever(value);
  };
}

/**
 * A due or follow-up date (`TaskDecorator.java:82-119`): CIB resolves a String through `DueDateBusinessCalendar`, of
 * which the kernel publishes only the `utcInstant` form, which CIB reads as that same instant; `null` leaves the date
 * unset, and a value neither a String nor a `Date` throws, which rolls back the input that opened the task.
 */
function dateField(code: string): (value: Value) => Result<string | null> {
  return (value) => {
    switch (value.tag) {
      case ValueTag.String:
        // dynamic-only(extension CIB-LIM-0092): a duration from now or a zoned form, resolved against CIB's clock and zone, which a literal date
        // states statically (`work.user.dueDate`, `work.user.followUpDate`)
        return utcInstant(value.value) ? committed(value.value) : failed(FailureTag.Unsupported, "task-date-text");
      case ValueTag.Null:
        return committed(null);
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
        return failed(FailureTag.RolledBack, code);
    }
    return assertNever(value);
  };
}

/** A Number's priority, which CIB reads through `intValue`. */
function withinPriority(n: bigint): Result<number | null> {
  // dynamic-only(extension CIB-LIM-0093): CIB's `intValue` keeps the low 32 bits, a wrapped priority the kernel does not publish
  return withinJavaInt(n) ? committed(Number(n)) : failed(FailureTag.Unsupported, "task-priority-range");
}

/**
 * The priority (`TaskDecorator.java:121-143`): CIB reads a String through `Integer.parseInt` (`taskPriority`) and a
 * Number through `intValue`, which truncates and wraps outside `int`; a failing parse and a value neither a String nor
 * a Number throw, which rolls back the input that opened the task.
 */
function priorityField(value: Value): Result<number | null> {
  switch (value.tag) {
    case ValueTag.String: {
      // dynamic-only(extension CIB-LIM-0093): `Integer.parseInt` reads Unicode digits the kernel does not decide
      if (!isAscii(value.value)) return failed(FailureTag.Unsupported, "task-priority-text");
      const parsed = taskPriority(value.value);
      if (parsed !== null) return committed(Number(parsed));
      // dynamic-only(extension CIB-LIM-0093): a `+` sign Java reads and the kernel refuses, as for a literal (`work.user.priority`)
      if (parseJavaInt(value.value) !== null) return failed(FailureTag.Unsupported, "task-priority-sign");
      return failed(FailureTag.RolledBack, "task-priority-text");
    }
    case ValueTag.Int:
      return withinPriority(BigInt(value.value));
    case ValueTag.Decimal: {
      const unit = 10n ** BigInt(value.scale);
      // dynamic-only(extension CIB-LIM-0093): CIB's `BigDecimal.intValue` truncates a fraction
      if (value.coefficient % unit !== 0n) return failed(FailureTag.Unsupported, "task-priority-fraction");
      return withinPriority(value.coefficient / unit);
    }
    case ValueTag.Null:
      // dynamic-only(extension CIB-LIM-0093): CIB keeps its own default priority, which the kernel does not publish
      return failed(FailureTag.Unsupported, "task-priority-default");
    case ValueTag.Double:
    case ValueTag.Date:
      // dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
      return failed(FailureTag.Unsupported, "value-kind");
    case ValueTag.Bool:
    case ValueTag.StringList:
    case ValueTag.List:
    case ValueTag.Map:
      return failed(FailureTag.RolledBack, "task-priority-type");
  }
  return assertNever(value);
}

/** One member of a candidate Collection, which CIB casts to a String as it adds it (`TaskEntity.java:797-813`). */
function candidateMember(value: Value): Result<string> {
  switch (value.tag) {
    case ValueTag.String:
      return committed(value.value);
    case ValueTag.Null:
      // dynamic-only(interpretation CIB-LIM-0094): the cast passes `null`, which CIB adds as an identity link naming neither a user nor a group
      return failed(FailureTag.Unsupported, "task-candidate-null");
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
      return failed(FailureTag.RolledBack, "task-candidate-type");
  }
  return assertNever(value);
}

/**
 * One candidate entry's identifiers (`TaskDecorator.java:162-200`): a String split by `candidateSplit`, a Collection
 * taken member by member; `null` and any other value throw, which rolls back the input that opened the task.
 */
function candidateField(value: Value): Result<readonly string[]> {
  switch (value.tag) {
    case ValueTag.String:
      return committed(candidateSplit(value.value));
    case ValueTag.StringList:
      return committed(value.items);
    case ValueTag.List: {
      const names: string[] = [];
      for (const item of value.items) {
        const member = candidateMember(item);
        if (!member.ok) return member;
        names.push(member.value);
      }
      return committed(names);
    }
    case ValueTag.Double:
    case ValueTag.Date:
      // dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
      return failed(FailureTag.Unsupported, "value-kind");
    case ValueTag.Null:
    case ValueTag.Bool:
    case ValueTag.Int:
    case ValueTag.Decimal:
    case ValueTag.Map:
      return failed(FailureTag.RolledBack, "task-candidate-type");
  }
  return assertNever(value);
}

/** Every candidate entry's identifiers, in entry order. */
function candidates(ctx: Ctx, context: EvalContext, entries: readonly ValueSource[]): Result<readonly string[]> {
  const found: string[] = [];
  for (const entry of entries) {
    const value = fieldValue(ctx, context, entry);
    if (!value.ok) return value;
    const names = candidateField(value.value);
    if (!names.ok) return names;
    found.push(...names.value);
  }
  // dynamic-only(interpretation CIB-LIM-0094): CIB publishes an empty entry as a candidate with the empty ID, which the canonical result cannot
  // hold, as for a literal (`work.user.emptyCandidate`, CIB-EXT-0011)
  return found.some((name) => name.length === 0) ? failed(FailureTag.Unsupported, "task-candidate-empty") : committed(found);
}

/**
 * What an open User Task publishes, with the inputs it was given: each field read in CIB's order
 * (`TaskDecorator.java:48-64`, `:145-152`), from `context`, the task's own scope. The description is read only where the
 * profile publishes it (`TaskDescription.Published`, CIB-EXT-0050); an informational one is never evaluated.
 */
function userTaskDetail(ctx: Ctx, context: EvalContext, task: UserWork, inputs: readonly Binding[]): Result<UserTaskDetail> {
  const name = declaredField(ctx, context, textField("task-name-type"), task.name);
  if (!name.ok) return name;
  const description = ctx.program.options.taskDescription === TaskDescription.Published
    ? declaredField(ctx, context, textField("task-description-type"), task.description)
    : committed(null);
  if (!description.ok) return description;
  const dueDate = declaredField(ctx, context, dateField("task-date-type"), task.dueDate);
  if (!dueDate.ok) return dueDate;
  const followUpDate = declaredField(ctx, context, dateField("task-date-type"), task.followUpDate);
  if (!followUpDate.ok) return followUpDate;
  const priority = declaredField(ctx, context, priorityField, task.priority);
  if (!priority.ok) return priority;
  const assignee = declaredField(ctx, context, textField("task-assignee-type"), task.assignee);
  if (!assignee.ok) return assignee;
  const candidateUsers = candidates(ctx, context, task.candidateUsers);
  if (!candidateUsers.ok) return candidateUsers;
  const candidateGroups = candidates(ctx, context, task.candidateGroups);
  if (!candidateGroups.ok) return candidateGroups;
  return committed({
    name: name.value,
    assignee: assignee.value,
    candidateUsers: candidateUsers.value,
    candidateGroups: candidateGroups.value,
    formKey: task.form.key === null ? null : valueSourceLiteral(task.form.key),
    formFields: task.form.fields,
    dueDate: dueDate.value,
    followUpDate: followUpDate.value,
    priority: priority.value,
    inputs,
    description: description.value,
    owner: null,
    delegation: null,
    locals: [],
  });
}

/**
 * Whether an instance of a looping Activity is its own frame (R-49, clause 3): its scope occurrence holds its locals beside
 * its item, so the completion condition reads them (CIB-EXT-0018) and a submission naming one stays with the instance. CIB
 * makes the inner Activity no scope for its mappings, since the loop body isolates its instances already
 * (`BpmnParse.java:4801-4815`), but one whose work is a scope (`workScopeInLoop`) has its own below. A looping Call is left
 * out only so that every Call enters its frame in one way (Lean's `Laws.Work.enterLocal_call`): it has no inputs of its own
 * (`activity.inputMappings`).
 */
function instanceFrames(payload: ActivityPayload): boolean {
  return payload.envelope.multiInstance !== null && !workScopeInLoop(payload.work) && workCall(payload.work) === null;
}

/**
 * Enter an Activity's or Event's frame, a scope occurrence of its own holding its inputs (CIB-EXT-0015): where it has
 * inputs, and where `framed` says it has one without any (`programFramesElement`). The completion pipeline disposes of it
 * with the occurrence.
 */
function enterInputs(framed: boolean, header: Header, inputs: readonly Binding[], occurrence: Occurrence, state: State): State {
  return inputs.length === 0 && !framed ? state
    : enterScope(recordOwned(state, occurrence, inputs), header.id, occurrence.scope, inputs, occurrence.id, true)[0];
}

/**
 * Enter the Activity's frame with its inputs: an instance's own scope occurrence, entered before it (`instanceFrames`),
 * else the Activity's (`enterInputs`).
 */
function enterLocal(program: Program, header: Header, payload: ActivityPayload, inputs: readonly Binding[], occurrence: Occurrence,
  state: State): State {
  return instanceFrames(payload)
    ? bindLocals(recordWrites(state, bindingFacts(state, occurrence.scope, inputs, occurrenceSource(state, occurrence.id))),
      occurrence.scope, inputs)
    : enterInputs(programFramesElement(program, { tag: ElementTag.Activity, header, payload }), header, inputs, occurrence, state);
}

/**
 * The sub-features Work joins through its own hooks record, since features never import each other (ARCHITECTURE-SPEC
 * "Modules and build shape"); `registry.ts` fills it. `runDecision` is `feature/decision.ts` `runDecision`: the writes a decision
 * task makes against the variables visible from its scope occurrence, and its evaluation.
 */
export interface WorkHooks {
  readonly runDecision: (program: Program, callerDeployment: number | null, work: RuleWork, variables: readonly Binding[]) =>
    Result<readonly [readonly Binding[], DecisionEvaluation]>;
  readonly criteriaHold: (state: State, scope: ScopeOccurrenceId, criteria: readonly CorrelationMatch[]) => Result<boolean>;
  /** `feature/subscriptions/delivery.ts#payloadBindings`: what a Message payload writes through the outputs that read it. */
  readonly payloadBindings: (ctx: Ctx, nowMs: number, outputs: readonly Mapping[], payload: Value) => Result<readonly Binding[]>;
  /**
   * `feature/subscriptions.ts#timeoutDetail`: the Timer a timeout listener arms, its value read in the context given, its
   * job's priority the task's.
   */
  readonly timeoutDetail: (ctx: Ctx, context: EvalContext, task: ElementId, trigger: TimerTrigger) => Result<TimerDetail>;
}

export const defaultWorkHooks: WorkHooks = {
  runDecision: () => semanticFailure(SemanticCause.Invariant, "work-rule"), // a registry without the hook
  criteriaHold: () => semanticFailure(SemanticCause.Invariant, "work-criteria"), // a registry without the hook
  payloadBindings: () => semanticFailure(SemanticCause.Invariant, "work-payload"), // a registry without the hook
  timeoutDetail: () => semanticFailure(SemanticCause.Invariant, "work-timeout"), // a registry without the hook
};

/**
 * Lean's `asyncBefore`: whether the Activity occurrence `occurrence` begins past an `asyncBefore` boundary of its own,
 * its loop's for an instance (`behind`), where CIB runs its delegate in a job, so its effect records no issuer
 * (`ctxRecordedIssuer`).
 */
function asyncBefore(ctx: Ctx, state: State, occurrence: Occurrence): boolean {
  return behind(ctx.program, keyOf(state, occurrence));
}

/**
 * An Activity's occurrence began. An input mapping whose source is unavailable, its own or a Call's copied one
 * (`Call.inputsUnavailable`), makes the InputSet unavailable, and the occurrence waits for it (BPMN 2.0.2 §10.4.2), held in `FeatureSlots.held` until its scope occurrence is cleared,
 * whether a token, a Scope's implicit start or a compensation run began it (#104). A handler and a
 * Multi-Instance instance count as begun by a token, so they may receive a Message or call a process; another
 * occurrence no token began may do a task without work, a User Task or a Service Task (`scope.implicitStart` at
 * admission). A `camunda:inputParameter`, whose unresolved expression is no unavailable Data Input, rolls the command
 * back instead of holding (`ctxEvaluateMappings`).
 */
export function enterActivity(
  ctx: Ctx, header: Header, payload: ActivityPayload, occurrence: Occurrence, state: State,
): Result<readonly [State, readonly Binding[] | null]> {
  const evaluated = ctxEvaluateMappings(ctx, evalContext(state, ctx.program, occurrence.scope), payload.envelope.inputs);
  if (!evaluated.ok) return failedWith(evaluated.failure);
  if (evaluated.value === null) return committed([hold(state, occurrence), null]);
  const call = workCall(payload.work);
  if (call !== null && Call.inputsUnavailable(ctx, call, occurrence, state)) return committed([hold(state, occurrence), null]);
  return committed([enterLocal(ctx.program, header, payload, evaluated.value, occurrence, state), evaluated.value]);
}

/**
 * `Hooks.enterEvent`: an Event's frame with its inputs (R-16), which read the enclosing scope occurrence as an Activity's
 * do. An Event has no InputSet to wait for, so a source without a value fails the command (`ctxRequireMappings`).
 */
export function enterEvent(ctx: Ctx, header: Header, payload: EventPayload, occurrence: Occurrence, state: State): Outcome {
  const inputs = ctxRequireMappings(ctx, evalContext(state, ctx.program, occurrence.scope), payload.envelope.inputs);
  if (!inputs.ok) return failedWith(inputs.failure);
  const framed = programFramesElement(ctx.program, { tag: ElementTag.Event, header, payload });
  return committed(enterInputs(framed, header, inputs.value, occurrence, state));
}

/**
 * `Hooks.behaveActivity`: what an Activity whose entry `enterActivity` made does, run on the state `entered` its begin's
 * earlier stages left, from the state `arrived` its begin started from, with the inputs `inputs`; its begin opened its
 * boundaries.
 */
export function behaveActivity(hooks: WorkHooks, ctx: Ctx, header: Header, payload: ActivityPayload, occurrence: Occurrence,
  inputs: readonly Binding[], arrived: State, entered: State): Outcome {
  const handler = ctx.scopeRole(arrived, occurrence.scope) === ScopeRole.CompensationHandler;
  // An instance of a Multi-Instance body, the only occurrence of a looping Activity this hook sees, follows the token
  // its body began on; admission refuses a looping compensation handler (`compensation.handlerMultiInstance`).
  const begunByToken = occurrence.incoming !== null || payload.envelope.multiInstance !== null || handler;
  const complete = (current: State): State => signal(current, completeSignal(occurrence.id, leaveOutgoing, outputValues([]), WriteRule.Outward));
  const work = payload.work;
  switch (work.tag) {
    case WorkTag.None: {
      // A plain Task completes with the empty submission; its output parameters, which admission admits only where
      // they read the Task's own scope (`activity.outputMappings`), are written as it leaves (CIB-EXT-0031).
      return committed(signal(entered, completeSignal(occurrence.id, leaveOutgoing, activityOutputs(LocalValues.OutputSet, [], []),
        WriteRule.Outward)));
    }
    case WorkTag.Manual:
      return committed(complete(entered));
    case WorkTag.User: {
      const detail = userTaskDetail(ctx, evalContext(entered, ctx.program, ownScope(entered, occurrence.id, occurrence.scope)), work.payload, inputs);
      if (!detail.ok) return failedWith(detail.failure);
      return committed(openWork({ tag: OpenKindTag.UserTask, detail: detail.value }, occurrence, entered));
    }
    case WorkTag.Receive: {
      if (!begunByToken) return failed(FailureTag.Unsupported, "scope-implicit-start");
      const channel = messageTriggerChannel(work.payload.message);
      const detail = { channel, payload: work.payload.dataOutputs.length > 0, criteria: [], name: null };
      return committed(openWork({ tag: OpenKindTag.Message, detail }, occurrence, entered));
    }
    // An effect host crosses its `asyncBefore` here (CIB-EXT-0001): CIB stands that mark as an `async-before` job, run as
    // the effect, so the crossing numbers that job on the element's job counter before the effect opens
    // (`stateCrossJob`, CIB-OP-0008). An external task's priority is evaluated as CIB creates it, from the task's own frame
    // (`jobPriority`, `programTaskPrioritySource`); any other effect is no job or external task of CIB's.
    case WorkTag.Service: {
      const issuer = ctxRecordedIssuer(ctx, entered, asyncBefore(ctx, entered, occurrence));
      if (!issuer.ok) return issuer;
      const external = work.payload.declared?.family === ImplementationFamily.ExternalTask;
      const priority = external
        ? jobPriority(ctx, evalContext(entered, ctx.program, ownScope(entered, occurrence.id, occurrence.scope)),
          programTaskPrioritySource(ctx.program, occurrence.element))
        : committed(null);
      if (!priority.ok) return failedWith(priority.failure);
      return committed(openWork({
        tag: OpenKindTag.Effect,
        detail: {
          protocol: work.payload.protocol, operation: work.payload.operation, arguments: inputs, failures: 0, send: null, issuer: issuer.value, retries: null, dueMs: null,
          ...(priority.value === null ? {} : { priority: priority.value }),
        },
      }, occurrence, stateCrossJob(ctx.program, entered, occurrence)));
    }
    // Admission refuses it (`work.send`).
    case WorkTag.Send:
      return failed(FailureTag.Unsupported, "work-send");
    case WorkTag.Script: {
      const issuer = ctxRecordedIssuer(ctx, entered, asyncBefore(ctx, entered, occurrence));
      if (!issuer.ok) return issuer;
      return committed(openWork({
        tag: OpenKindTag.Effect,
        detail: {
          protocol: scriptProtocol, operation: "javascript", arguments: scriptSnapshot(ctx.program, entered, occurrence.scope), failures: 0,
          send: null, issuer: issuer.value, retries: null, dueMs: null,
        },
      }, occurrence, stateCrossJob(ctx.program, entered, occurrence)));
    }
    case WorkTag.Rule:
      return evaluateDecision(hooks, ctx, header, work.payload, occurrence, entered);
    case WorkTag.Call:
      if (!begunByToken) return failed(FailureTag.Unsupported, "scope-implicit-start");
      return Call.invoke(ctx, header, work.payload, occurrence, entered);
  }
  return assertNever(work);
}

/**
 * A decision task (PC-AUTO-07, PC-AUTO-08) reads its inputs, which CIB holds as locals of the task's scope
 * (`BpmnParse.java:2357-2360`), and writes the mapped result outward from that scope, as `setVariable` on the task's
 * execution does (`DecisionEvaluationUtil.java:86`), so a task-local of the result's name holds it. The write is its
 * own signal ahead of the completion, so the outgoing conditions read it whatever the condition order; the outputs read
 * the result where that write left it, behind an earlier output's write of its name unless a task-local holds it
 * (`ctxOutputReads`), and a result no output reads is no error.
 */
function evaluateDecision(hooks: WorkHooks, ctx: Ctx, header: Header, work: RuleWork, occurrence: Occurrence,
  begun: State): Outcome {
  const scope = ownScope(begun, occurrence.id, occurrence.scope);
  const decided = hooks.runDecision(ctx.program, programCallerDeployment(ctx.program, header), work, evalContext(begun, ctx.program, scope).variables);
  if (!decided.ok) return decided;
  const [writes, evaluation] = decided.value;
  const state = recordDecision(begun, { occurrence: keyOf(begun, occurrence), evaluation });
  const source: WriteSource = { tag: WriteSourceTag.Occurrence, key: keyOf(state, occurrence) };
  const result = writes.length === 0 ? state
    : signal(state, { tag: SignalTag.Write, scope, writes, writer: { rule: WriteRule.Outward, source } });
  return committed(signal(result, completeSignal(occurrence.id, leaveOutgoing, activityOutputs(LocalValues.ActivityLocals, writes, []),
    WriteRule.Outward)));
}

/** One Multi-Instance instance submits exactly its output data item, written locally to the instance. */
function instanceOutput(loop: MultiInstance, values: readonly Binding[]): Result<null> {
  const [only] = values;
  if (loop.outputDataItem !== null && values.length === 1 && only !== undefined) {
    return only[0] !== loop.outputDataItem ? failed(FailureTag.Rejected, "undeclared-output") : committed(null);
  }
  if (loop.outputDataItem !== null && values.length === 0) return failed(FailureTag.Rejected, "output-unavailable");
  return failed(FailureTag.Rejected, "undeclared-output");
}

/**
 * The loop whose instance submits exactly its output data item: a Multi-Instance Activity's, unless the loop declares
 * none and the submission installs variables (CIB-EXT-0005), where CIB's `TaskService.complete` sets the instance's
 * submission through its task execution as for any task.
 */
function submittedItem(submission: SubmissionRule, envelope: Envelope): MultiInstance | null {
  const loop = envelope.multiInstance;
  return loop !== null && (loop.outputDataItem !== null || submission === SubmissionRule.OutputSet) ? loop : null;
}

/**
 * Under CIB's counters (`MultiInstanceCounters.cibLocals`, CIB-INT-0018) an instance's installed submission naming a
 * counter would rewrite CIB's loop state, which the kernel computes rather than holds: the body execution's `loopCounter`
 * and `nrOfInstances` that the next sequential instance reads (`SequentialMultiInstanceActivityBehavior.java:48-59`), or
 * the parallel body's `nrOfActiveInstances` and `nrOfCompletedInstances` that end it
 * (`ParallelMultiInstanceActivityBehavior.java:84-87,123`). The input data item is the instance's own local, which no
 * later step reads, so it is no such name. `feature/multi-instance.ts` refuses a result so named with the same code.
 */
function shadowsCounter(ctx: Ctx, envelope: Envelope, values: readonly Binding[]): boolean {
  return envelope.multiInstance !== null && ctx.program.options.multiInstanceCounters === MultiInstanceCounters.CibLocals &&
    values.some(([name]) => multiInstanceCounterNames.includes(name));
}


/**
 * Under a profile whose submission installs variables (CIB-EXT-0005) the completion first writes every submitted value
 * from the task's own local scope occurrence, as `TaskService.complete` sets it through the task's execution
 * (`AbstractVariableScope#setVariable`): a name the task holds as a local stays there and ends with the task, any other
 * reaches its nearest owner or the root. The write is its own signal ahead of the completion, so the outgoing conditions
 * read it even when they precede the outputs (CIB-INT-0011). The outputs then read the submitted values where that
 * write left them (`ctxOutputReads`), a value no mapping reads being no error. Otherwise the submission is the task's OutputSet (`completionOutputs`), which for a task without
 * outputs admits only the empty submission. A Multi-Instance instance submits its output data item instead
 * (`submittedItem`); a name its loop's counters own is `unsupported` (`shadowsCounter`). The scope-chain rule, when the profile selects it, applies first, from the task's own frame, so the
 * task's own locals are names it may submit (UTL-TASK-01; `submission.ts`).
 */
/**
 * Lean's `updatedTask`: what an update makes of a task's detail, as CIB's `TaskService` call of its name changes the
 * task. Refused under a profile without `TaskOperations.TaskService` (`task-operations`). A task of a suspended instance
 * rejects every update that sets its assignee or owner (`ensureTaskActive`, `TaskEntity.java:898-947`); a claim by the
 * user who holds the task sets nothing and passes (`ClaimTaskCmd.java:55-61`). A claim of a task another user holds is
 * rejected (`task-claimed`), and so is an owner of `null` (`task-owner-null`, `AbstractAddIdentityLinkCmd.java:74-82`). A
 * delegation makes the assignee the owner when there is none and assigns the delegate; a resolution assigns the owner
 * back (`TaskEntity.java:393-404`). A resolution's variables are refused (`task-resolve-variables`). The task's own
 * variables fire no Conditional Event (`TaskEntity.java:565-569`).
 */
function updatedTask(ctx: Ctx, task: UserTaskDetail, update: UserTaskUpdate, suspended: boolean): Result<UserTaskDetail> {
  const active = (next: UserTaskDetail): Result<UserTaskDetail> =>
    suspended ? failed(FailureTag.Rejected, "task-suspended") : committed(next);
  switch (ctx.program.options.taskOperations) {
    case TaskOperations.Refused:
      // dynamic-only(extension CIB-EXT-0065): an input, which no admission sees; the standards profile has no task operation
      return failed(FailureTag.Unsupported, "task-operations");
    case TaskOperations.TaskService:
      switch (update.tag) {
        case UserTaskUpdateTag.Assign: return active({ ...task, assignee: update.user });
        case UserTaskUpdateTag.Claim:
          if (update.user === null) return active({ ...task, assignee: null });
          if (task.assignee === update.user) return committed(task);
          if (task.assignee !== null) return failed(FailureTag.Rejected, "task-claimed");
          return active({ ...task, assignee: update.user });
        case UserTaskUpdateTag.SetOwner:
          if (update.user === null) return failed(FailureTag.Rejected, "task-owner-null");
          return active({ ...task, owner: update.user });
        case UserTaskUpdateTag.Delegate:
          return active({ ...task, delegation: Delegation.Pending, owner: task.owner ?? task.assignee, assignee: update.user });
        case UserTaskUpdateTag.Resolve:
          // dynamic-only(extension CIB-EXT-0065): an input, which no admission sees; a resolution writes no variable yet
          if (update.variables.length > 0) return failed(FailureTag.Unsupported, "task-resolve-variables");
          return active({ ...task, delegation: Delegation.Resolved, assignee: task.owner });
        case UserTaskUpdateTag.SetLocals: {
          const admitted = admitValues(ctx.program.options.bounds, update.values.map(([, value]) => value));
          if (!admitted.ok) return failedWith(admitted.failure);
          const kept = task.locals.filter(([name]) => !update.values.some(([written]) => written === name));
          return committed({ ...task, locals: [...kept, ...update.values] });
        }
        case UserTaskUpdateTag.RemoveLocals:
          return committed({ ...task, locals: task.locals.filter(([name]) => !update.names.includes(name)) });
      }
      return assertNever(update);
  }
  return assertNever(ctx.program.options.taskOperations);
}

/** Lean's `updateUserTask`: the task's item takes the detail `updatedTask` makes (`rekindItem`). */
export function updateUserTask(ctx: Ctx, item: OpenItem, task: UserTaskDetail, update: UserTaskUpdate, state: State): Outcome {
  const next = updatedTask(ctx, task, update, instanceSuspended(state, item.scope));
  if (!next.ok) return next;
  return committed(rekindItem(state, item.id, { tag: OpenKindTag.UserTask, detail: next.value }));
}

export function completeUserTask(
  ctx: Ctx,
  _header: Header,
  payload: ActivityPayload,
  item: OpenItem,
  values: readonly Binding[],
  state: State,
): Outcome {
  const admitted = admitValues(ctx.program.options.bounds, values.map(([, value]) => value));
  if (!admitted.ok) return failedWith(admitted.failure);
  const limit = ctx.program.options.scopeChainSubmissionBytes;
  if (limit !== null) {
    const checked = Submission.check(ctx, state, ownScope(state, item.id.occurrence, item.scope), limit, values);
    if (!checked.ok) return failedWith(checked.failure);
  }
  const loop = submittedItem(ctx.program.options.submission, payload.envelope);
  if (loop !== null) {
    const submitted = instanceOutput(loop, values);
    if (!submitted.ok) return failedWith(submitted.failure);
    // CIB reads no `outputDataItem` (CIB-LIM-0001) and sets the submission through the instance's task execution
    // (CIB-EXT-0005), so it also reaches its nearest owner or the root; the slot keeps BPMN 2.0.2 §13.3.7.
    const installed = ctx.program.options.submission === SubmissionRule.InstallsVariables
      ? signal(state, {
        tag: SignalTag.Write, scope: item.scope, writes: values,
        writer: { rule: WriteRule.Outward, source: occurrenceSource(state, item.id.occurrence) },
      })
      : state;
    return committed(signal(installed, completeSignal(item.id.occurrence, leaveOutgoing, outputValues(values), WriteRule.Own)));
  }
  const submission = ctx.program.options.submission;
  switch (submission) {
    case SubmissionRule.InstallsVariables: {
      // dynamic-only(extension CIB-LIM-0020): a submission's names are the run's data.
      if (shadowsCounter(ctx, payload.envelope, values)) return failed(FailureTag.Unsupported, "multiInstance.resultShadowsInstance");
      const installed = signal(state, {
        tag: SignalTag.Write, scope: ownScope(state, item.id.occurrence, item.scope), writes: values,
        writer: { rule: WriteRule.Outward, source: occurrenceSource(state, item.id.occurrence) },
      });
      return committed(signal(installed, completeSignal(item.id.occurrence, leaveOutgoing, activityOutputs(LocalValues.ActivityLocals, values, []),
        WriteRule.Outward)));
    }
    case SubmissionRule.OutputSet: {
      return committed(signal(state, completeSignal(item.id.occurrence, leaveOutgoing, activityOutputs(LocalValues.OutputSet, [], values),
        WriteRule.Outward)));
    }
  }
  return assertNever(submission);
}

/**
 * The frame an open item's outputs read (`activityScope`): CIB evaluates an output parameter in the Activity's
 * execution (`OutputParameter.java:47`).
 */
function outputScope(ctx: Ctx, state: State, item: OpenItem): readonly [readonly Binding[], readonly Binding[]] {
  return ctxActivityScope(ctx, state, item.id.occurrence, item.scope);
}


/** Where the local values of an Activity's or throw Event's occurrence live (`localPlace`). */
enum LocalPlaceTag {
  /** The scope occurrence of the loop instance itself (`instanceFrames`). */
  Instance = "instance",
  /** A frame of the occurrence's own, `null` once it no longer stands, whose locals went with it (R-18). */
  Frame = "frame",
  /** The enclosing scope occurrence, in which no other path is live. */
  Enclosing = "enclosing",
  /** The concurrent execution CIB runs the path on, which the kernel has no occurrence for (CIB-LIM-0099). */
  BesidePath = "besidePath",
}

type LocalPlace =
  | { readonly tag: LocalPlaceTag.Instance }
  | { readonly tag: LocalPlaceTag.Frame; readonly scope: ScopeOccurrenceId | null }
  | { readonly tag: LocalPlaceTag.Enclosing }
  | { readonly tag: LocalPlaceTag.BesidePath };

/**
 * The one owner of which of R-49's clauses holds an occurrence's local values: the program says whether the element has a
 * frame (clauses 3 to 5), never the state, so a frame that does not stand loses a local and cannot misplace one. An element
 * without a frame takes clause 6: its enclosing scope occurrence `scope` while its path is the last there (`ctxLastPath`),
 * where CIB runs the path on the scope's own execution.
 */
function localPlace(ctx: Ctx, element: ElementId, occurrence: OccurrenceId, scope: ScopeOccurrenceId, state: State): LocalPlace {
  const entry = programElement(ctx.program, element);
  if (entry !== null && programFramesElement(ctx.program, entry)) {
    return { tag: LocalPlaceTag.Frame, scope: localScope(state, occurrence) };
  }
  const activity = entry === null ? null : elementActivity(entry);
  if (activity !== null && instanceFrames(activity[1])) return { tag: LocalPlaceTag.Instance };
  return { tag: ctxLastPath(ctx, state, scope, occurrence) ? LocalPlaceTag.Enclosing : LocalPlaceTag.BesidePath };
}

/**
 * The local writes an occurrence in `scope` makes as it completes, an instance's being its completion's own
 * (`effectCompletion`). A join drops a concurrent execution's locals and the last path left merges them
 * (`PvmExecutionImpl.java:1042-1051`, `:577-609`), so beside another path the value would be lost or misplaced, and the
 * command is refused.
 */
function localWrites(
  place: LocalPlace, source: WriteSource, scope: ScopeOccurrenceId, locals: readonly Binding[], state: State, offered = true,
): Outcome {
  if (locals.length === 0) return committed(state);
  const writer = offered ? { rule: WriteRule.Own, source } : { rule: WriteRule.Own, source, offered };
  switch (place.tag) {
    case LocalPlaceTag.Instance:
      return committed(state);
    case LocalPlaceTag.Frame:
      return committed(place.scope === null ? state : signal(state, { tag: SignalTag.Write, scope: place.scope, writes: locals, writer }));
    case LocalPlaceTag.Enclosing:
      return committed(signal(state, { tag: SignalTag.Write, scope, writes: locals, writer }));
    case LocalPlaceTag.BesidePath:
      // dynamic-only(extension CIB-LIM-0099): whether another path is live is the run's
      return failed(FailureTag.Unsupported, "local-variable-beside-path");
  }
  return assertNever(place);
}

/**
 * The local writes an Activity in `scope` makes before it raises a business Error, as CIB's delegate sets them on the
 * execution it throws on: without a frame, into the enclosing scope occurrence, where an Event Sub-Process that catches the
 * Error, the outputs of the Sub-Process it leaves and the path's unhandled end read them. Beside another path they go with
 * that path's concurrent execution, which an interruption deletes and `end(true)` removes, merging nothing
 * (`BpmnExceptionHandler.java:129-154`). A frame's or an instance's leave with it (`mappedErrorOutputs` reads
 * `Origin.patch`).
 */
function raisedLocals(place: LocalPlace, source: WriteSource, scope: ScopeOccurrenceId, locals: readonly Binding[], state: State): State {
  switch (place.tag) {
    case LocalPlaceTag.Instance: case LocalPlaceTag.Frame: case LocalPlaceTag.BesidePath:
      return state;
    case LocalPlaceTag.Enclosing:
      return locals.length === 0 ? state : signal(state, { tag: SignalTag.Write, scope, writes: locals, writer: { rule: WriteRule.Own, source } });
  }
  return assertNever(place);
}

/**
 * An effect's successful completion. Under `LocalValues.ActivityLocals` an instance that is its own frame
 * (`LocalPlaceTag.Instance`) writes its result values as locals of its scope occurrence, which stays until its completion
 * condition has run, so the condition reads them (CIB-EXT-0015; EXPRESSION-SEMANTICS-SPEC "Multi-Instance level", result
 * locals); every other completion writes its outputs outward.
 */
function effectCompletion(place: LocalPlace, rule: LocalValues, occurrence: OccurrenceId, own: readonly Binding[],
  patch: readonly Binding[]): Signal {
  return place.tag === LocalPlaceTag.Instance && rule === LocalValues.ActivityLocals
    ? completeSignal(occurrence, leaveOutgoing, outputValues(patch), WriteRule.Own)
    : completeSignal(occurrence, leaveOutgoing, activityOutputs(rule, own, patch), WriteRule.Outward);
}

/**
 * An effect's result patch is the work's own result, the names `workResults` gives (a Script Task's result variable),
 * which is written to the nearest scope holding each name before the Activity leaves, as `execution.setVariable` does
 * (`ScriptTaskActivityBehavior.java:56-59`), and its OutputSet, the rest. A BPMN error raises from the Activity with
 * the occurrence as host, which leaves only once its catcher is known (`mappedErrorOutputs`): it writes no outputs
 * (BPMN 2.0.2 §13.3.2) unless the profile maps them on the error path (CIB-EXT-0004, -0009, -0016). A technical
 * failure has no BPMN meaning (§13.3.3 defines only a fault) and refuses unless the profile opens an incident
 * (CIB-EXT-0013, CIB-CFG-0008). An unsupported result ends the input as `unsupported` with the host's code.
 */
export function effectResult(ctx: Ctx, item: OpenItem, outcome: EffectOutcome, state: State): Outcome {
  // A throw Event's effect has no envelope and so no output mappings (PC-MESSAGE-09): every result value it returns is a
  // local of the throw, or the OutputSet's and so refused, as the profile says for an Activity's (CIB-EXT-0015, R-16).
  const element = programElement(ctx.program, item.element);
  const envelope = element === null ? null : elementEnvelope(element);
  const mappings = envelope?.outputs ?? [];
  const rule = ctx.program.options.localValues;
  const place = localPlace(ctx, item.element, item.id.occurrence, item.scope, state);
  const locals = (values: readonly Binding[]): readonly Binding[] => rule === LocalValues.OutputSet ? [] : values;
  const activity = element === null ? null : elementActivity(element);
  const definitions = (activity === null ? null : workService(activity[1].work))?.declared?.errorDefinitions ?? [];
  switch (outcome.tag) {
    case EffectOutcomeTag.Success: {
      const admitted = admitValues(ctx.program.options.bounds, [...outcome.outputs, ...outcome.locals].map(([, value]) => value));
      if (!admitted.ok) return failedWith(admitted.failure);
      const defined = definedError(ctx, workerReads(ctx, state, item, outcome.outputs, outcome.locals), false, definitions);
      if (!defined.ok) return defined;
      const stored = openKindView(item.kind).effect?.errorMessage ?? null;
      if (defined.value !== null) return raiseFrom(ctx, item, place, defined.value, stored, outcome.outputs, outcome.locals, state);
      const results = activity === null ? [] : workResults(activity[1].work);
      const own = outcome.outputs.filter(([name]) => results.includes(name));
      // A worker's locals follow the result's other values, which take the same place (`localPlace`), so a local
      // replaces the value of its name, as CIB writes its `localVariables` after its `variables`
      // (`ExternalTaskEntity.java:509-517`, R-N3 E1).
      const rest = [...outcome.outputs.filter(([name]) => !results.includes(name) && !outcome.locals.some(([local]) => local === name)),
        ...outcome.locals];
      // An instance that is its own frame writes no outputs under `ActivityLocals` (`effectCompletion`), but a failure
      // of theirs still fails the result, so they are evaluated here for it.
      if (place.tag === LocalPlaceTag.Instance && rule === LocalValues.ActivityLocals) {
        const written = ctxCompletionOutputs(ctx, state.logicalTimeMs, rule, mappings, outputScope(ctx, state, item), own, rest);
        if (!written.ok) return failedWith(written.failure);
      }
      const installed = own.length === 0 ? state
        : signal(state, {
          tag: SignalTag.Write, scope: ownScope(state, item.id.occurrence, item.scope), writes: own,
          writer: { rule: WriteRule.Outward, source: occurrenceSource(state, item.id.occurrence) },
        });
      const kept = localWrites(place, occurrenceSource(state, item.id.occurrence), item.scope, locals(rest), installed);
      if (!kept.ok) return kept;
      return committed(signal(kept.value, effectCompletion(place, rule, item.id.occurrence, own, rest)));
    }
    case EffectOutcomeTag.BusinessFailure: {
      const admitted = admitValues(ctx.program.options.bounds, outcome.outputs.map(([, value]) => value));
      if (!admitted.ok) return failedWith(admitted.failure);
      return raiseFrom(ctx, item, place, outcome.code, outcome.message, [], outcome.outputs, state);
    }
    case EffectOutcomeTag.TechnicalFailure:
      if (outcome.worker !== null) {
        // A worker's failure report writes its variables, then its locals, where a success would, but its task stays and
        // no Conditional item is offered the writes (`Writer.offered`); it stores its message and sets the task's retries to
        // its absolute count, opening the incident at 0 (`ExternalTaskEntity.java:402-422`, `:443-453`; R-N3 E3, E4, E7).
        const worker = outcome.worker;
        switch (ctx.program.options.technicalFailure) {
          case TechnicalFailure.HostFailure:
            // dynamic-only(mechanism PLAN:P2): a host failure is an input; no admission can tell whether it will arrive.
            return failed(FailureTag.Unsupported, "effect-technical-failure");
          case TechnicalFailure.Incident: {
            const admitted = admitValues(ctx.program.options.bounds, [...worker.variables, ...worker.locals].map(([, value]) => value));
            if (!admitted.ok) return failedWith(admitted.failure);
            const detail = openKindView(item.kind).effect;
            if (detail === null) return semanticFailure(SemanticCause.Invariant, "effect-result-without-effect");
            const defined = definedError(ctx, workerReads(ctx, state, item, worker.variables, worker.locals), true, definitions);
            if (!defined.ok) return defined;
            const message = outcome.message === null ? null : cutCause(outcome.message);
            if (defined.value !== null) return raiseFrom(ctx, item, place, defined.value, message, worker.variables, worker.locals, state);
            const source = occurrenceSource(state, item.id.occurrence);
            const variables = worker.variables.length === 0 ? state : signal(state, { tag: SignalTag.Write,
              scope: ownScope(state, item.id.occurrence, item.scope), writes: worker.variables, writer: { rule: WriteRule.Outward, source, offered: false } });
            // A loop instance that is its own frame takes the locals the completion would carry (`effectCompletion`).
            const target: LocalPlace = place.tag === LocalPlaceTag.Instance ? { tag: LocalPlaceTag.Frame, scope: item.scope } : place;
            const written = localWrites(target, source, item.scope, worker.locals, variables, false);
            if (!written.ok) return written;
            const { errorMessage, ...rest } = detail;
            const next = message === null ? rest : { ...rest, errorMessage: message };
            if (worker.retries !== 0) return committed(rekindItem(written.value, item.id, { tag: OpenKindTag.Effect, detail: { ...next, retries: worker.retries } }));
            const effect = { ...next, failures: detail.failures + 1 };
            return committed(rekindItem(written.value, item.id, { tag: OpenKindTag.Incident, detail: {
              subject: { tag: IncidentSubjectTag.Effect, detail: effect }, generation: effect.failures,
              cancellable: ctx.program.options.incidentProcessCancellation, cause: message,
            } }));
          }
        }
        return assertNever(ctx.program.options.technicalFailure);
      }
      switch (outcome.cause.tag) {
        // An external task's result is its worker's client command, not a job's run: CIB rolls the command back on a
        // failed continuation, the task stays locked and no retry is spent (`HandleExternalTaskCmd.java:21-23`, CIB-DEV-0018).
        case FailureCauseTag.Continuation: {
          const service = activity === null ? null : workService(activity[1].work);
          if (service?.declared?.family === ImplementationFamily.ExternalTask) return failed(FailureTag.RolledBack, outcome.cause.code);
          return technicalFailure(ctx, item, null, state);
        }
        case FailureCauseTag.Reported:
          return technicalFailure(ctx, item, outcome.message, state);
      }
      return assertNever(outcome.cause);
    case EffectOutcomeTag.Unsupported:
      // what a host could not represent is known only once the effect ran
      return failed(FailureTag.Unsupported, outcome.code);
  }
  return assertNever(outcome);
}

/** A business Error's result patch must be empty unless the profile maps outputs on the error path. */
function errorPatchAccepted(ctx: Ctx, patch: readonly Binding[]): Result<null> {
  switch (ctx.program.options.errorPathOutputs) {
    case ErrorPathOutputs.Mapped:
      return committed(null);
    case ErrorPathOutputs.None:
      return patch.length === 0 ? committed(null) : failed(FailureTag.Rejected, "error-path-outputs-not-accepted");
  }
  return assertNever(ctx.program.options.errorPathOutputs);
}

/** The outputs the raising Activity `host` writes as it leaves (`mappedErrorOutputs`). */
function errorExitOutputs(ctx: Ctx, state: State, host: OccurrenceId, origin: Origin, envelope: Envelope | null,
  installed: readonly Binding[]): Result<readonly Binding[]> {
  switch (ctx.program.options.errorPathOutputs) {
    case ErrorPathOutputs.Mapped:
      return ctxCompletionOutputs(ctx, state.logicalTimeMs, ctx.program.options.localValues, envelope?.outputs ?? [],
        ctxActivityScope(ctx, state, host, origin.scope), installed, origin.patch);
    case ErrorPathOutputs.None:
      return committed([]);
  }
  return assertNever(ctx.program.options.errorPathOutputs);
}

/** Apply writes at once, as `Data.writeOutputs` does, which `registry.ts` passes in. */
export type WriteOutputs = (ctx: Ctx, scope: ScopeOccurrenceId, writes: readonly Binding[], writer: Writer, state: State) => Outcome;

/**
 * What an Activity that raised a business Error writes as it leaves, once the search for its catcher has decided:
 * `feature/propagation.ts` calls it through `PropagationHooks` with the values `installed` through the Activity's frame,
 * its own boundary's catch variables, or none when the search went on outward and any catch variables are already
 * written. Under `ErrorPathOutputs.mapped` CIB sets those on the task's execution before `deleteCascade` destroys it and
 * runs its output parameters (`BpmnExceptionHandler.java:146-154`, `PvmAtomicOperationCancelActivity.java:60`,
 * `PvmExecutionImpl.java:613-626`, `ExecutionEntity.java:521-525`). An installed value of a name the frame holds, an
 * input local or a result value the delegate set with `setVariableLocal`, is that local and ends with the Activity; any
 * other is written outward from the frame first, so an output of its name is written after it. The outputs read the
 * result `origin.patch` as a completion's do (`completionOutputs`). Both writes apply at once through `write`
 * (`Data.writeOutputs`), so that the interrupted host's outputs the search evaluates next read them; the Activity's
 * removal is Propagation's to queue (`hostLeaves`).
 */
export function mappedErrorOutputs(write: WriteOutputs, ctx: Ctx, origin: Origin, installed: readonly Binding[], state: State): Outcome {
  const host = origin.host;
  if (host === null) return semanticFailure(SemanticCause.Invariant, "error-exit-without-host");
  const element = programElement(ctx.program, origin.element);
  const envelope = element === null ? null : elementEnvelope(element);
  const frame = localScope(state, host);
  const held = [...origin.patch, ...(frame === null ? [] : ownVariables(state, frame))].map(([name]) => name);
  const outward = installed.filter(([name]) => !held.includes(name));
  const written = errorExitOutputs(ctx, state, host, origin, envelope, installed);
  if (!written.ok) return failedWith(written.failure);
  const writer: Writer = { rule: WriteRule.Outward, source: occurrenceSource(state, host) };
  const installedState = outward.length === 0 ? committed(state) : write(ctx, frame ?? origin.scope, outward, writer, state);
  if (!installedState.ok) return installedState;
  return write(ctx, origin.scope, written.value, writer, installedState.value);
}

/** Lean's `raiseFrom`: the business Error `code` from the effect `item`, `variables` written outward first (R-N3 E2). */
function raiseFrom(ctx: Ctx, item: OpenItem, place: LocalPlace, code: string, message: string | null,
  variables: readonly Binding[], patch: readonly Binding[], state: State): Outcome {
  const accepted = errorPatchAccepted(ctx, patch);
  if (!accepted.ok) return failedWith(accepted.failure);
  const owner = occurrenceOf(state, item.id.occurrence);
  if (owner === null) return semanticFailure(SemanticCause.Invariant, "effect-result-without-occurrence");
  const source = occurrenceSource(state, item.id.occurrence);
  const written = variables.length === 0 ? state : signal(state,
    { tag: SignalTag.Write, scope: ownScope(state, item.id.occurrence, item.scope), writes: variables, writer: { rule: WriteRule.Outward, source } });
  return committed(signal(raisedLocals(place, source, item.scope, ctx.program.options.localValues === LocalValues.OutputSet ? [] : patch, written), {
    tag: SignalTag.Raise, event: { tag: RaisedTag.Error, code, message },
    origin: { element: item.element, scope: item.scope, activation: owner.activation, thrower: item.id.occurrence, host: item.id.occurrence, patch, decided: null },
  }));
}

/** Lean's `definedError`: the code of the first error definition that holds, a failure no match when `lenient` (R-N3 E5). */
function definedError(ctx: Ctx, context: EvalContext, lenient: boolean, definitions: readonly ExternalErrorDefinition[]): Result<string | null> {
  for (const { errorRef, code, expression } of definitions) {
    if (errorRef === null || expression === null) continue;
    const evaluation = ctx.evaluate(context, expression);
    switch (evaluation.tag) {
      case EvaluationTag.Value:
        switch (evaluation.result.tag) {
          case ValueTag.Bool:
            if (!evaluation.result.value) continue;
            return code === null ? failed(FailureTag.RolledBack, "error-definition-without-code") : committed(code);
          case ValueTag.Double: case ValueTag.Date:
            // dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
            return failed(FailureTag.Unsupported, "value-kind");
          case ValueTag.Null: case ValueTag.Int: case ValueTag.Decimal: case ValueTag.String: case ValueTag.StringList: case ValueTag.List: case ValueTag.Map:
            continue;
        }
        return assertNever(evaluation.result);
      case EvaluationTag.Failure:
        if (lenient) continue;
        return failed(FailureTag.RolledBack, evaluation.code);
      case EvaluationTag.Unsupported:
        return failed(FailureTag.Unsupported, evaluation.code);
      case EvaluationTag.Request:
        return requested(evaluation.request);
    }
    return assertNever(evaluation);
  }
  return committed(null);
}

/** Lean's `workerReads`: a report's locals over its variables over the task's frame or scope chain (R-N3 E6). */
function workerReads(ctx: Ctx, state: State, item: OpenItem, variables: readonly Binding[], locals: readonly Binding[]): EvalContext {
  const frame = localScope(state, item.id.occurrence) ?? item.scope;
  return { variables: [...locals, ...variables, ...visible(state, ctx.program, frame)], nowMs: state.logicalTimeMs, bounds: ctx.program.options.bounds };
}

function technicalFailure(ctx: Ctx, item: OpenItem, message: string | null, state: State): Outcome {
  const detail = openKindView(item.kind).effect;
  switch (ctx.program.options.technicalFailure) {
    case TechnicalFailure.HostFailure:
      // dynamic-only(mechanism PLAN:P2): a host failure is an input; no admission can tell whether it will arrive.
      return failed(FailureTag.Unsupported, "effect-technical-failure");
    case TechnicalFailure.Incident: {
      if (detail === null) return semanticFailure(SemanticCause.Invariant, "effect-result-without-effect");
      // One failed run of the effect's job lowers its retries and may move its next run (`failedRun`); the effect waits
      // for that run until none is left, when its incident opens as the next incident generation of the occurrence, so
      // a command its issuer took from an earlier incident is stale (CIB-EXT-0013; `fulfilment-repeated-incident`
      // publishes generation 2).
      const cycle = retryCycleOf(ctx, state, item);
      if (!cycle.ok) return cycle;
      const run = failedRun(ctx.program.options.defaultJobRetries, cycle.value, detail.retries, state.logicalTimeMs);
      // dynamic-only(capacity): the next run's due time passes `Timer.maxDeadlineMs`, counted from the input's logical time
      if (run === null) return failed(FailureTag.Unsupported, "job-retry-due");
      const [retries, dueMs] = run;
      const next = { ...detail, retries, dueMs: dueMs ?? detail.dueMs };
      if (retries !== 0) return committed(rekindItem(state, item.id, { tag: OpenKindTag.Effect, detail: next }));
      const effect = { ...next, failures: detail.failures + 1 };
      const cancellable = ctx.program.options.incidentProcessCancellation;
      const cause = message === null ? null : cutCause(message);
      return committed(rekindItem(state, item.id, {
        tag: OpenKindTag.Incident,
        detail: { subject: { tag: IncidentSubjectTag.Effect, detail: effect }, generation: effect.failures, cancellable, cause },
      }));
    }
  }
  return assertNever(ctx.program.options.technicalFailure);
}

/**
 * A retry reopens the failed effect with the same occurrence and one run left (CIB-EXT-0013); cancelling the incident's
 * process ends the whole instance as cancelled, keeping its root's Process variables, under a profile that selects it
 * (CIB-EXT-0014, CIB-OP-0009). An incident inside a called instance cancels the root too: the operator deletes the root Process
 * instance, which deletes its called instances with it (`CibSevenCommandExecutor`, `deleteProcessInstance(root)`).
 * `command` in `step/inputs.ts` has refused a stale generation and an uncancellable incident first, for an incident item
 * and a failed job or Timer alike.
 */
export function retryIncident(_ctx: Ctx, item: OpenItem, incident: IncidentDetail, state: State): Outcome {
  const subject = incident.subject;
  switch (subject.tag) {
    case IncidentSubjectTag.Effect:
      // `command` admits a retry of one run only (`incident-retry-count`), CIB's `setJobRetries(1)`.
      return committed(rekindItem(state, item.id, { tag: OpenKindTag.Effect, detail: { ...subject.detail, retries: 1 } }));
  }
  return assertNever(subject.tag);
}

/** See `retryIncident`. */
export function cancelIncidentProcess(_ctx: Ctx, state: State): Outcome {
  return committed(signal(state, { tag: SignalTag.EndInstance, status: InstanceStatus.Cancelled, failure: null }));
}

/**
 * A delivery completes a Receive Task in the order a Message catch checks one (`feature/subscriptions.ts#admitFiring`):
 * its payload's domain, its channel, its correlation, then its payload against the task's one Data Output (BPMN 2.0.2
 * §13.3.3; §10.4.1 "Receive Task Mapping"). A task with a Data Output requires a payload (`message-payload-required`) and
 * writes it through its outputs (`WorkHooks.payloadBindings`); a task without one rejects a payload
 * (`message-payload-not-accepted`), where BPMN lets it "not flow" (§10.4.1), account P1's restriction. The wait models no
 * key, since admission refuses a Receive Task correlation (`work.receive.correlation`), so a criterion is an API
 * criterion: `unsupported` under `ModeledKey`, which does not select one, and checked in the task's own scope under
 * `ApiCriteria` (`WorkHooks.criteriaHold`), as a Message subscription checks it. The delivery's own variables follow the
 * mapped outputs among the completion's writes, as on a catch (CIB-EXT-0025); `Hooks.delivered` admits them only under
 * `DeliveryVariables.Installs`. A Timer's fire is a timeout listener's (`fireTimeout`): its site stands at an Activity
 * and holds a Timer, so neither `activity-timer-without-timer` nor `feature/subscriptions.ts#trigger`'s arm at that site
 * is reachable on either path a fire takes (`Proofs.Step.timerFire_activity`, `Proofs.Step.dispatchFire_activity`).
 */
export function triggerActivity(
  hooks: WorkHooks,
  ctx: Ctx,
  _header: Header,
  payload: ActivityPayload,
  item: OpenItem,
  fired: Fired,
  state: State,
): Outcome {
  switch (fired.tag) {
    case FiredTag.Timer: {
      const timer = openKindView(item.kind).timer;
      return timer === null ? semanticFailure(SemanticCause.Invariant, "activity-timer-without-timer")
        : fireTimeout(item, timer, fired.logicalTimeMs, state);
    }
    case FiredTag.Signal:
      return semanticFailure(SemanticCause.Invariant, "activity-signal-without-signal");
    case FiredTag.Condition:
      return semanticFailure(SemanticCause.Invariant, "activity-condition-without-condition");
    case FiredTag.Message: {
      const channel = openKindView(item.kind).channel;
      if (channel === null) return semanticFailure(SemanticCause.Invariant, "activity-message-without-message");
      if (fired.delivery.payload !== null && !inValueDomain(ctx.program.options.bounds, fired.delivery.payload)) return failed(FailureTag.Rejected, "value-outside-domain");
      if (!optionalChannelEquals(deliveryTriggerChannel(fired.delivery.trigger), channel)) {
        return failed(FailureTag.Rejected, "message-channel-mismatch");
      }
      const delivery = fired.delivery;
      const accepted = ctx.program.options.messageCorrelation === MessageCorrelation.ModeledKey
        ? (delivery.correlation.length === 0
          ? committed(true)
          : failed<boolean>(FailureTag.Unsupported, "profile-message-correlation-api-criteria")) // dynamic-only(capacity): a delivery's criteria are its caller's
        : hooks.criteriaHold(state, ownScope(state, item.id.occurrence, item.scope), delivery.correlation);
      if (!accepted.ok) return failedWith(accepted.failure);
      if (!accepted.value) return failed(FailureTag.Rejected, "message-correlation-mismatch");
      let mapped: readonly Binding[] = [];
      if (openKindView(item.kind).payload && delivery.payload !== null) {
        const values = hooks.payloadBindings(ctx, state.logicalTimeMs, payload.envelope.outputs, delivery.payload);
        if (!values.ok) return failedWith(values.failure);
        mapped = values.value;
      } else if (openKindView(item.kind).payload) {
        return failed(FailureTag.Rejected, "message-payload-required");
      } else if (delivery.payload !== null) {
        return failed(FailureTag.Rejected, "message-payload-not-accepted");
      }
      const installed = admitValues(ctx.program.options.bounds, delivery.variables.map(([, value]) => value));
      if (!installed.ok) return failedWith(installed.failure);
      return committed(signal(state, completeSignal(item.id.occurrence, leaveOutgoing, outputValues([...mapped, ...delivery.variables]), WriteRule.Outward)));
    }
  }
  return assertNever(fired);
}

/** `Hooks.completeCall`: only a Call Activity starts a called instance. */
export function completeCall(
  ctx: Ctx,
  header: Header,
  payload: ActivityPayload,
  calledRoot: ScopeOccurrence,
  owner: Occurrence,
  state: State,
): Outcome {
  const work = payload.work;
  switch (work.tag) {
    case WorkTag.Call:
      return Call.returnFromCall(ctx, header, payload, work.payload, calledRoot, owner, state);
    case WorkTag.None:
    case WorkTag.Manual:
    case WorkTag.User:
    case WorkTag.Receive:
    case WorkTag.Service:
    case WorkTag.Send:
    case WorkTag.Script:
    case WorkTag.Rule:
      return semanticFailure(SemanticCause.Invariant, "called-instance-without-call");
  }
  return assertNever(work);
}
