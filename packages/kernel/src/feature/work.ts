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
  type CalledProcess,
  ImplementationFamily, programTaskPrioritySource,
  ErrorPathOutputs,
  MessageCorrelation,
  MessageNames,
  MultiInstanceCounters,
  MultiInstanceOutputs,
  LocalValues,
  SubmissionRule,
  TechnicalFailure,
  WorkTag,
  assertNever,
  elementActivity,
  elementEnvelope,
  multiInstanceCounterNames,
  programElement,
  type ActivityPayload,
  type Envelope,
  type EventPayload,
  type Header,
  type Mapping,
  MappingDialect,
  type MultiInstance,
  type ProfileOptions,
  type Program,
  type RuleWork,
  type CallerRef,
  workUser,
  type TimerTrigger,
  type Value,
  type ElementId,
  ElementTag,
  programFramesElement,
  workCall,
  workScopeInLoop,
  workResults,
  programCaller,
  scriptProtocol,
  valueSourceLiteral,
} from "../il/types.js";
import {
  userPropertyWrites, userTimeouts, workReader, workService, type ExternalErrorDefinition, type ReceiveWork,
} from "../il/types/work.js";
import {
  EffectOutcomeTag,
  type ListenerEvent,
  FailureCauseTag,
  FailureTag,
  FiredTag,
  InstanceStatus,
  ItemSiteTag,
  type MessageWaitDetail,
  OpenKindTag,
  RaisedTag,
  SignalTag,
  WriteRule,
  WriteSourceTag,
  occurrenceSource,
  type WriteSource,
  type VariableOp,
  VariableOpTag,
  idle,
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
  localScope,
  continuationBody,
  occurrenceOf,
  scopeOccurrenceParent,
  scopeOf,
  openItem,
  openKindView,
  openSubscription,
  optionalChannelEquals,
  ownScope,
  raiseCarrying,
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
  stands,
  type OccurrenceId, ownVariables, insertVariableIfNew, type Variables, variableList, keyOf,
  requested,
  recordDecision, type DecisionEvaluation,
  activityOutputs, outputValues,
  instanceSuspended, type UserTaskUpdate,
} from "../state.js";
import {
  jobPriority,
  EvaluationTag, scopeRole, ScopeRole, admitValues, ctxDeliveryFrame, ctxEvaluateMappings, ctxFrameWrite, ctxLastPath, ctxRecordedIssuer, ctxRequireFrame, ctxRequireMappings, deliveryTriggerChannel, evalContext, hold,
  behind, cutCause, failedRun, inValueDomain, messageTriggerChannel, retryCycleOf, stateCrossJob, type Ctx,
  ctxActivityScope, ctxCompletionOutputs,
  asBool,
} from "../hooks.js";
import { rekindItem } from "../state/summarized.js";
import * as Call from "./work/call.js";
import * as Submission from "./work/user-task.js";
import { updatedTask, userTaskDetail } from "./work/user-task.js";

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
  const task = workUser(payload.work);
  for (const timeout of task === null ? [] : userTimeouts(task)) {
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
  readonly runDecision: (program: Program, caller: CallerRef, work: RuleWork, variables: readonly Binding[]) =>
    Result<readonly [readonly Binding[], DecisionEvaluation]>;
  readonly criteriaHold: (state: State, scope: ScopeOccurrenceId, criteria: readonly CorrelationMatch[]) => Result<boolean>;
  /** `feature/subscriptions/delivery.ts#payloadBindings`: what a Message payload writes through the outputs that read it. */
  readonly payloadBindings: (ctx: Ctx, nowMs: number, outputs: readonly Mapping[], payload: Value) => Result<readonly Binding[]>;
  /**
   * `feature/subscriptions.ts#timeoutDetail`: the Timer a timeout listener arms, its value read in the context given, its
   * job's priority the task's.
   */
  readonly timeoutDetail: (ctx: Ctx, context: EvalContext, task: ElementId, trigger: TimerTrigger) => Result<TimerDetail>;
  /**
   * `feature/listeners.ts#calledListen`: the listeners for an event of the process a Call called, at the called root; a
   * notification, so a registry without it runs none.
   */
  readonly calledListen: (ctx: Ctx, process: CalledProcess, event: ListenerEvent, at: ScopeOccurrenceId, state: State) => Outcome;
  /** `feature/subscriptions.ts#openStarts`: open the Event Sub-Process starts of a Call's called root. */
  readonly openCalled: (ctx: Ctx, root: ScopeOccurrenceId, state: State) => Outcome;
  /**
   * What a Call stands in its called root for the called process's start marked `asyncBefore` (R-37): the start's job
   * (`feature/flow.ts#standBefore`).
   */
  readonly standCalled: (ctx: Ctx, start: ElementId, root: ScopeOccurrenceId, state: State) => Outcome;
}

export const defaultWorkHooks: WorkHooks = {
  runDecision: () => semanticFailure(SemanticCause.Invariant, "work-rule"), // a registry without the hook
  criteriaHold: () => semanticFailure(SemanticCause.Invariant, "work-criteria"), // a registry without the hook
  payloadBindings: () => semanticFailure(SemanticCause.Invariant, "work-payload"), // a registry without the hook
  timeoutDetail: () => semanticFailure(SemanticCause.Invariant, "work-timeout"), // a registry without the hook
  calledListen: (_ctx, _process, _event, _at, state) => committed(state),
  openCalled: () => semanticFailure(SemanticCause.Invariant, "work-open-called"), // a registry without the hook
  standCalled: () => semanticFailure(SemanticCause.Invariant, "work-stand-called"), // a registry without the hook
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
 * (`Call.inputsUnavailable`, read in the frame the Call's invocation copies from, its inputs entered), makes the InputSet unavailable, and the occurrence waits for it (BPMN 2.0.2 §10.4.2), held in `FeatureSlots.held` until its scope occurrence is cleared,
 * whether a token, a Scope's implicit start or a compensation run began it (#104). A handler and a
 * Multi-Instance instance count as begun by a token, so they may receive a Message or call a process; another
 * occurrence no token began may do a task without work, a User Task or a Service Task (`scope.implicitStart` at
 * admission). A `camunda:inputParameter`, whose unresolved expression is no unavailable Data Input, rolls the command
 * back instead of holding (`ctxEvaluateMappings`). A User Task with properties that write decides its hold on its Data Input
 * Associations alone, the only mappings that hold, on the state the entry found; one that proceeds writes the properties
 * through `write` (`enterProperties`) and only then evaluates its inputs, which may read them, so a held occurrence has
 * written nothing and its release writes once (R-51). A property admission lets pass never feeds a Data Input
 * Association, so the inputs find every source the hold found.
 */
export function enterActivity(
  write: WriteOutputs, ctx: Ctx, header: Header, payload: ActivityPayload, occurrence: Occurrence, state: State,
): Result<readonly [State, readonly Binding[] | null]> {
  const found = evalContext(state, ctx.program, occurrence.scope);
  const user = workUser(payload.work);
  const properties = user === null ? [] : userPropertyWrites(user);
  if (properties.length === 0) {
    const evaluated = ctxEvaluateMappings(ctx, found, payload.envelope.inputs);
    if (!evaluated.ok) return failedWith(evaluated.failure);
    if (evaluated.value === null) return committed([hold(state, occurrence), null]);
    const entered = enterLocal(ctx.program, header, payload, evaluated.value, occurrence, state);
    const call = workCall(payload.work);
    if (call !== null && Call.inputsUnavailable(ctx, call, occurrence, entered)) return committed([hold(state, occurrence), null]);
    return committed([entered, evaluated.value]);
  }
  const associations = payload.envelope.inputs.filter((mapping) => mapping.dialect === MappingDialect.DataAssociation);
  const available = ctxEvaluateMappings(ctx, found, associations);
  if (!available.ok) return failedWith(available.failure);
  if (available.value === null) return committed([hold(state, occurrence), null]);
  const written = enterProperties(write, ctx, occurrence, properties, state);
  if (!written.ok) return written;
  const inputs = ctxEvaluateMappings(ctx, evalContext(written.value, ctx.program, occurrence.scope), payload.envelope.inputs);
  if (!inputs.ok) return failedWith(inputs.failure);
  if (inputs.value === null) return semanticFailure(SemanticCause.Invariant, "property-made-inputs-unavailable");
  return committed([enterLocal(ctx.program, header, payload, inputs.value, occurrence, written.value), inputs.value]);
}

/**
 * A User Task's properties as its entry writes them (R-51): each in document order, its source read where the task
 * stands and its value set outward from there with the task as writer, as CIB's `VariableDeclaration.initialize` runs
 * each one's non-local `setVariable` as the task's scope is created, before its input mappings
 * (`VariableDeclaration.java:44-75`, `ExecutionEntity.java:394-398`), so a later property reads an earlier one's write.
 * An absent source rolls the command back (`:49-52`), as an `ioParameter` mapping's does. Each write applies at once
 * through `write`, since the inputs evaluated next may read it.
 */
function enterProperties(write: WriteOutputs, ctx: Ctx, occurrence: Occurrence, properties: readonly Mapping[], state: State): Outcome {
  let current = state;
  for (const property of properties) {
    const values = ctxRequireMappings(ctx, evalContext(current, ctx.program, occurrence.scope), [property]);
    if (!values.ok) return failedWith(values.failure);
    const source: WriteSource = { tag: WriteSourceTag.Occurrence, key: keyOf(current, occurrence) };
    const next = write(ctx, occurrence.scope, values.value, { rule: WriteRule.Outward, source }, current);
    if (!next.ok) return next;
    current = next.value;
  }
  return committed(current);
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
 * What a Receive Task waits with. Its Message's name is a literal (`work.receive.messageExpression`), kept as a
 * subscription's is for an engine-wide publication under `MessageNames.Addresses` (CIB-LIM-0022): CIB declares a Receive
 * Task's Message like any other subscription's (`BpmnParse.java:2745-2760`).
 */
function receiveDetail(ctx: Ctx, { message, dataOutputs }: ReceiveWork): MessageWaitDetail {
  const addressed = ctx.program.options.messageNames === MessageNames.Addresses && message.name !== null;
  return {
    channel: messageTriggerChannel(message), payload: dataOutputs.length > 0, criteria: [],
    name: addressed ? valueSourceLiteral(message.name) : null,
  };
}

/**
 * `Hooks.behaveActivity`: what an Activity whose entry `enterActivity` made does, run on the state `entered` its begin's
 * earlier stages left, from the state `arrived` its begin started from, with the inputs `inputs`; its begin opened its
 * boundaries.
 */
export function behaveActivity(hooks: WorkHooks, write: WriteOutputs, ctx: Ctx, header: Header, payload: ActivityPayload, occurrence: Occurrence,
  inputs: readonly Binding[], arrived: State, entered: State): Outcome {
  const handler = scopeRole(arrived, occurrence.scope) === ScopeRole.CompensationHandler;
  // An instance of a Multi-Instance body, the only occurrence of a looping Activity this hook sees, follows the token
  // its body began on; admission refuses a looping compensation handler (`compensation.handlerMultiInstance`).
  const begunByToken = occurrence.incoming !== null || payload.envelope.multiInstance !== null || handler;
  const work = payload.work;
  switch (work.tag) {
    case WorkTag.None:
    case WorkTag.Manual: {
      // A plain or Manual Task completes with the empty submission; its output parameters, which admission admits only
      // where they read the Task's own scope (`activity.outputMappings`), are written as it leaves (CIB-EXT-0031), as
      // CIB runs any activity's (`BpmnParse.java:4828-4831`).
      return committed(signal(entered, completeSignal(occurrence.id, leaveOutgoing, activityOutputs(LocalValues.OutputSet, [], []),
        WriteRule.Outward)));
    }
    case WorkTag.User: {
      const detail = userTaskDetail(ctx, evalContext(entered, ctx.program, ownScope(entered, occurrence.id, occurrence.scope)), work.payload, inputs);
      if (!detail.ok) return failedWith(detail.failure);
      return committed(openWork({ tag: OpenKindTag.UserTask, detail: detail.value }, occurrence, entered));
    }
    case WorkTag.Receive: {
      if (!begunByToken) return failed(FailureTag.Unsupported, "scope-implicit-start");
      return committed(openWork({ tag: OpenKindTag.Message, detail: receiveDetail(ctx, work.payload) }, occurrence, entered));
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
          protocol: scriptProtocol, operation: "javascript", arguments: scriptSnapshot(ctx.program, entered, ownScope(entered, occurrence.id, occurrence.scope)), failures: 0,
          send: null, issuer: issuer.value, retries: null, dueMs: null,
        },
      }, occurrence, stateCrossJob(ctx.program, entered, occurrence)));
    }
    case WorkTag.Rule:
      return evaluateDecision(hooks, write, ctx, header, work.payload, occurrence, entered);
    case WorkTag.Call:
      if (!begunByToken) return failed(FailureTag.Unsupported, "scope-implicit-start");
      return Call.invoke(ctx, header, work.payload, occurrence, (root, current) => hooks.openCalled(ctx, root, current),
        (start, root, current) => hooks.standCalled(ctx, start, root, current), entered);
  }
  return assertNever(work);
}

/**
 * A decision task (PC-AUTO-07, PC-AUTO-08) reads its inputs, which CIB holds as locals of the task's scope
 * (`BpmnParse.java:2357-2360`), and writes the mapped result outward from that scope, as `setVariable` on the task's
 * execution does (`DecisionEvaluationUtil.java:86`), so a task-local of the result's name holds it. The write is its
 * own signal ahead of the completion, so the outgoing conditions read it whatever the condition order; the outputs read
 * the result where that write left it, behind an earlier output's write of its name unless a task-local holds it
 * (`ctxOutputReads`), and a result no output reads is no error. A loop instance's write applies at once through `write`
 * (`Data.writeOutputs`), so its completion offers it before the loop goes on (`continueAfter` in `step.ts`).
 */
function evaluateDecision(hooks: WorkHooks, write: WriteOutputs, ctx: Ctx, header: Header, work: RuleWork, occurrence: Occurrence,
  begun: State): Outcome {
  const framed = ctxRequireFrame(ctx, begun, occurrence.element, occurrence.id);
  if (!framed.ok) return failedWith(framed.failure);
  const scope = ownScope(begun, occurrence.id, occurrence.scope);
  const decided = hooks.runDecision(ctx.program, programCaller(ctx.program, header), work, evalContext(begun, ctx.program, scope).variables);
  if (!decided.ok) return decided;
  const [writes, evaluation] = decided.value;
  const state = recordDecision(begun, { occurrence: keyOf(begun, occurrence), evaluation });
  const source: WriteSource = { tag: WriteSourceTag.Occurrence, key: keyOf(state, occurrence) };
  const writer = { rule: WriteRule.Outward, source };
  const result = writes.length === 0 ? committed(state) : continuationBody(occurrence.continuation) !== null ? write(ctx, scope, writes, writer, state)
    : committed(signal(state, { tag: SignalTag.Write, scope, writes, writer }));
  if (!result.ok) return result;
  return committed(signal(result.value, completeSignal(occurrence.id, leaveOutgoing, activityOutputs(LocalValues.ActivityLocals, writes, []),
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
 * The loop whose instance submits exactly its output data item: a Multi-Instance Activity's, unless the submission
 * installs variables (CIB-EXT-0005) and the loop declares none or `MultiInstanceOutputs.None` reads none (CIB-LIM-0001).
 * There CIB's `TaskService.complete` sets the instance's submission through its task execution as for any task.
 */
function submittedItem(options: ProfileOptions, envelope: Envelope): MultiInstance | null {
  const loop = envelope.multiInstance;
  return loop !== null && (options.submission === SubmissionRule.OutputSet ||
    (options.multiInstanceOutputs === MultiInstanceOutputs.Aggregates && loop.outputDataItem !== null)) ? loop : null;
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
 * outputs admits only the empty submission. A Multi-Instance instance submits its output data item instead where the
 * profile reads one (`submittedItem`); a name its loop's counters own is `unsupported` (`shadowsCounter`). A loop instance's write applies
 * at once through `write` (`Data.writeOutputs`), so the instance's completion offers it before the loop goes on
 * (`continueAfter` in `step.ts`). The scope-chain rule, when the profile selects it, applies first, from the task's own frame, so the
 * task's own locals are names it may submit (UTL-TASK-01; `user-task.ts`).
 */
/** Lean's `updateUserTask`: the task's item takes the detail `updatedTask` makes (`rekindItem`). */
export function updateUserTask(ctx: Ctx, item: OpenItem, task: UserTaskDetail, update: UserTaskUpdate, state: State): Outcome {
  const next = updatedTask(ctx, task, update, instanceSuspended(state, item.scope));
  if (!next.ok) return next;
  return committed(rekindItem(state, item.id, { tag: OpenKindTag.UserTask, detail: next.value }));
}

export function completeUserTask(
  write: WriteOutputs,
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
  const loop = submittedItem(ctx.program.options, payload.envelope);
  if (loop !== null) {
    const submitted = instanceOutput(loop, values);
    if (!submitted.ok) return failedWith(submitted.failure);
    // A submission that installs variables also reaches the name's nearest owner or the root (CIB-EXT-0005); the slot
    // keeps BPMN 2.0.2 §13.3.7.
    const installed = ctx.program.options.submission === SubmissionRule.InstallsVariables
      ? write(ctx, item.scope, values, { rule: WriteRule.Outward, source: occurrenceSource(state, item.id.occurrence) }, state)
      : committed(state);
    if (!installed.ok) return installed;
    return committed(signal(installed.value, completeSignal(item.id.occurrence, leaveOutgoing, outputValues(values), WriteRule.Own)));
  }
  const submission = ctx.program.options.submission;
  switch (submission) {
    case SubmissionRule.InstallsVariables: {
      // dynamic-only(extension CIB-LIM-0020): a submission's names are the run's data.
      if (shadowsCounter(ctx, payload.envelope, values)) return failed(FailureTag.Unsupported, "multiInstance.resultShadowsInstance");
      const framed = ctxRequireFrame(ctx, state, item.element, item.id.occurrence);
      if (!framed.ok) return failedWith(framed.failure);
      const scope = ownScope(state, item.id.occurrence, item.scope);
      const writer = { rule: WriteRule.Outward, source: occurrenceSource(state, item.id.occurrence) };
      const owner = occurrenceOf(state, item.id.occurrence);
      const installed = owner !== null && continuationBody(owner.continuation) !== null ? write(ctx, scope, values, writer, state)
        : committed(signal(state, { tag: SignalTag.Write, scope, writes: values, writer }));
      if (!installed.ok) return installed;
      return committed(signal(installed.value, completeSignal(item.id.occurrence, leaveOutgoing, activityOutputs(LocalValues.ActivityLocals, values, []),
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
 * frame (clauses 3 to 5), never the state. A frame that does not stand is `scope: null`, which `localTarget` answers by its
 * use. An element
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
 * Lean's `LocalUse`: who asks `localTarget` where local values land, a completion for its locals or a host-run script or
 * listener for its own operations (`VariableOpTag.SetLocal`, `VariableOpTag.RemoveLocal`).
 */
export enum LocalUse { Completion = "completion", Operation = "operation" }

/**
 * The scope occurrence the local values of an occurrence in `scope` at `place` land in, the one owner of that choice for
 * a completion's locals (`localWrites`), a raised Call's (`raisedLocalTarget`) and a script's or listener's own
 * operations (`ownTarget`): its frame, or the enclosing `scope`; none for an instance's completion, whose locals are its
 * completion's own (`effectCompletion`). A frame that no longer stands drops an operation's local, R-18's meaning for a
 * cancelled occurrence's end listener, whose frame went with the removal; for a completion it is an invariant failure, a
 * begun occurrence of a framed element keeping its frame until its removal (R-49). An instance's own operation is refused: CIB runs a sequential
 * instance on the body's execution and a parallel one on a concurrent execution of its own
 * (`SequentialMultiInstanceActivityBehavior.java:38-60`, `ParallelMultiInstanceActivityBehavior.java:73-79`). A join drops
 * a concurrent execution's locals and the last path left merges them (`PvmExecutionImpl.java:1042-1051`, `:577-609`), so
 * beside another path the value would be lost or misplaced, and the command is refused.
 */
function localTarget(place: LocalPlace, scope: ScopeOccurrenceId, use: LocalUse = LocalUse.Completion): Result<ScopeOccurrenceId | null> {
  switch (place.tag) {
    case LocalPlaceTag.Instance:
      // dynamic-only(mechanism PLAN:G): which instance runs is the run's; the body's or the instance's scope occurrence holds it
      return use === LocalUse.Completion ? committed(null) : failed(FailureTag.Unsupported, "local-operation-multi-instance");
    case LocalPlaceTag.Frame:
      if (place.scope === null && use === LocalUse.Completion) return semanticFailure(SemanticCause.Invariant, "completion-frame-gone");
      return committed(place.scope);
    case LocalPlaceTag.Enclosing:
      return committed(scope);
    case LocalPlaceTag.BesidePath:
      // dynamic-only(extension CIB-LIM-0099): whether another path is live is the run's
      return failed(FailureTag.Unsupported, "local-variable-beside-path");
  }
  return assertNever(place);
}

/**
 * Lean's `ownTarget`: where the own operations of a listener at the element occurrence `at` standing in `scope` act
 * (`localPlace`, `localTarget`); with none, a flow's take in `scope`, whose path is CIB's scope execution while nothing
 * else stands there and a concurrent execution otherwise.
 */
export function ownTarget(
  ctx: Ctx, at: readonly [ElementId, OccurrenceId] | null, scope: ScopeOccurrenceId, state: State,
): Result<ScopeOccurrenceId | null> {
  if (at === null) {
    return localTarget({ tag: idle(state, scope) ? LocalPlaceTag.Enclosing : LocalPlaceTag.BesidePath }, scope, LocalUse.Operation);
  }
  return localTarget(localPlace(ctx, at[0], at[1], scope, state), scope, LocalUse.Operation);
}

/** The local writes an occurrence in `scope` makes as it completes, queued where `localTarget` places them. */
function localWrites(
  place: LocalPlace, source: WriteSource, scope: ScopeOccurrenceId, locals: readonly Binding[], state: State, offered = true,
): Outcome {
  if (locals.length === 0) return committed(state);
  const target = localTarget(place, scope);
  if (!target.ok) return target;
  if (target.value === null) return committed(state);
  const writer = offered ? { rule: WriteRule.Own, source } : { rule: WriteRule.Own, source, offered };
  return committed(signal(state, { tag: SignalTag.Write, scope: target.value, writes: locals, writer }));
}

/**
 * `localWrites`, but a loop instance's (`inLoop`) apply at once through `write` (`Data.writeOutputs`), so its completion
 * offers them before the loop goes on (`continueAfter` in `step.ts`, CIB-INT-0042). Their target stands as `localTarget`'s
 * does for a completion (`completion-frame-gone`).
 */
function completionLocals(
  write: WriteOutputs, ctx: Ctx, inLoop: boolean, place: LocalPlace, source: WriteSource, scope: ScopeOccurrenceId, locals: readonly Binding[],
  state: State,
): Outcome {
  if (!inLoop || locals.length === 0) return localWrites(place, source, scope, locals, state);
  const target = localTarget(place, scope);
  if (!target.ok) return target;
  if (target.value === null) return committed(state);
  if (!stands(state, target.value)) return semanticFailure(SemanticCause.Invariant, "completion-frame-gone");
  return write(ctx, target.value, locals, { rule: WriteRule.Own, source }, state);
}

/**
 * Lean's `deliveryLocals`: a delivery's local values queued into its receiver's frame (`ctxFrameWrite`), but a loop
 * instance's applied there at once through `write` (`Data.writeOutputs`), as its completion locals are
 * (`completionLocals`), so its completion is its only signal and offers them before the loop goes on (`continueAfter` in
 * `step.ts`, CIB-INT-0042).
 */
function deliveryLocals(write: WriteOutputs, ctx: Ctx, owner: OccurrenceId, values: readonly Binding[], state: State): Outcome {
  const found = occurrenceOf(state, owner);
  if (found === null || continuationBody(found.continuation) === null || values.length === 0) return ctxFrameWrite(ctx, owner, values, state);
  const frame = ctxDeliveryFrame(ctx, owner, state);
  if (!frame.ok) return frame;
  return write(ctx, frame.value, values, { rule: WriteRule.Own, source: occurrenceSource(state, owner) }, state);
}

/**
 * The local writes an Activity in `scope` makes before it raises a business Error, as CIB's delegate sets them on the
 * execution it throws on: without a frame, into the enclosing scope occurrence, where an Event Sub-Process that catches the
 * Error, the outputs of the Sub-Process it leaves and the path's unhandled end read them. Beside another path they go with
 * that path's concurrent execution, which an interruption deletes and `end(true)` removes, merging nothing
 * (`BpmnExceptionHandler.java:129-154`). A frame's or an instance's leave with it (`mappedErrorOutputs` reads
 * `Origin.patch`).
 */
function raisedLocals(
  write: WriteOutputs, ctx: Ctx, place: LocalPlace, source: WriteSource, scope: ScopeOccurrenceId, locals: readonly Binding[], state: State,
): Outcome {
  switch (place.tag) {
    case LocalPlaceTag.Instance: case LocalPlaceTag.Frame: case LocalPlaceTag.BesidePath:
      return committed(state);
    case LocalPlaceTag.Enclosing:
      return locals.length === 0 ? committed(state) : write(ctx, scope, locals, { rule: WriteRule.Own, source }, state);
  }
  return assertNever(place);
}

/**
 * Where a raised Call's pass writes the local map `own` that reached the called root `root`: where the Call's return
 * writes it (`localPlace`, `localTarget`, R-50), a frame's staying with the Call, which a non-interrupting catch keeps;
 * `null` for nothing to write.
 */
function raisedLocalTarget(ctx: Ctx, root: ScopeOccurrence, own: readonly Binding[], state: State): Result<ScopeOccurrenceId | null> {
  const caller = scopeOccurrenceParent(root);
  if (root.element === null || root.occurrence === null || caller === null || own.length === 0) return committed(null);
  return localTarget(localPlace(ctx, root.element, root.occurrence, caller, state), caller);
}

/**
 * What `PropagationHooks.callOutputs` writes when a raised Error or Escalation reaches the called root `root`
 * (`Call.raisedOutputs`): the outward map from the Call's own frame, then the local map at `raisedLocalTarget`, as CIB's
 * pass sets the two on the Call's execution in that order (`OutputVariablesPropagator.java:36-42`,
 * `CallableElementActivityBehavior.java:138-139`). Both apply at once through `write`, instead of a queued write signal,
 * since an outer Call's outputs read what an inner pass wrote; the local map's scope occurrence is looked up, as a queued
 * write's `requires` would check it stands, which the pass at a standing called root ensures
 * (`Proofs.Step.raisedCallLocals_stand`).
 */
export function raisedCallOutputs(write: WriteOutputs, ctx: Ctx, root: ScopeOccurrence, state: State): Outcome {
  const passed = Call.raisedOutputs(ctx, root, state);
  if (!passed.ok) return passed;
  const [[scope, outward, source], own] = passed.value;
  const written = write(ctx, scope, outward, { rule: WriteRule.Outward, source }, state);
  if (!written.ok) return written;
  const target = raisedLocalTarget(ctx, root, own, state);
  if (!target.ok) return target;
  if (target.value === null) return written;
  const entry = scopeOf(state, target.value);
  if (entry === null) return semanticFailure(SemanticCause.Invariant, "raised-call-locals-without-scope");
  return write(ctx, entry.id, own, { rule: WriteRule.Own, source }, written.value);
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
 * Lean's `installResult`: what a successful result writes before its locals, from the scope occurrence `start`: a Script
 * Task's operations and then its result `values`, applied in place through `apply` (R-48), else the result as one outward
 * write, applied in place through `write` for a loop instance (`inLoop`), whose completion offers it before the loop goes
 * on (`continueAfter` in `step.ts`), and queued otherwise.
 */
function installResult(
  apply: (
    ctx: Ctx, start: ScopeOccurrenceId, own: () => Result<ScopeOccurrenceId | null>, source: WriteSource,
    operations: readonly VariableOp[], state: State,
  ) => Outcome,
  write: WriteOutputs, ctx: Ctx, script: boolean, inLoop: boolean, start: ScopeOccurrenceId, own: () => Result<ScopeOccurrenceId | null>,
  source: WriteSource, operations: readonly VariableOp[], values: readonly Binding[], state: State,
): Outcome {
  if (script) {
    return apply(ctx, start, own, source, [
      ...operations, ...values.map(([name, value]): VariableOp => ({ tag: VariableOpTag.Set, name, value })),
    ], state);
  }
  if (values.length === 0) return committed(state);
  const writer = { rule: WriteRule.Outward, source };
  return inLoop ? write(ctx, start, values, writer, state) : committed(signal(state, { tag: SignalTag.Write, scope: start, writes: values, writer }));
}

/**
 * An effect's result patch is the work's own result, the names `workResults` gives (a Script Task's result variable),
 * which is written to the nearest scope holding each name before the Activity leaves, as `execution.setVariable` does
 * (`ScriptTaskActivityBehavior.java:56-59`), and its OutputSet, the rest. A BPMN error raises from the Activity with
 * the occurrence as host, which leaves only once its catcher is known (`mappedErrorOutputs`): it writes no outputs
 * (BPMN 2.0.2 §13.3.2) unless the profile maps them on the error path (CIB-EXT-0004, -0009, -0016). A technical
 * failure has no BPMN meaning (§13.3.3 defines only a fault) and refuses unless the profile opens an incident
 * (CIB-EXT-0013, CIB-CFG-0008). An unsupported result ends the input as `unsupported` with the host's code. A Script
 * Task's script ran through CIB's `execution` (R-48): its operations apply at once, in order, through `apply` (Data's
 * `applyOpsAt`), then its result as `setVariable`, as CIB's behaviour runs the script, sets the result variable and
 * leaves (`ScriptTaskActivityBehavior.java:54-60`); `step.ts` then offers all of them together, before the leave. A
 * result with operations off a Script Task is rejected.
 */
export function effectResult(
  apply: (
    ctx: Ctx, start: ScopeOccurrenceId, own: () => Result<ScopeOccurrenceId | null>, source: WriteSource,
    operations: readonly VariableOp[], state: State,
  ) => Outcome,
  write: WriteOutputs, ctx: Ctx, item: OpenItem, outcome: EffectOutcome, state: State,
): Outcome {
  // A throw Event's effect has no envelope and so no output mappings (PC-MESSAGE-09): every result value it returns is a
  // local of the throw, or the OutputSet's and so refused, as the profile says for an Activity's (CIB-EXT-0015, R-16).
  const element = programElement(ctx.program, item.element);
  const envelope = element === null ? null : elementEnvelope(element);
  const mappings = envelope?.outputs ?? [];
  const rule = ctx.program.options.localValues;
  const place = localPlace(ctx, item.element, item.id.occurrence, item.scope, state);
  const locals = (values: readonly Binding[]): readonly Binding[] => rule === LocalValues.OutputSet ? [] : values;
  const activity = element === null ? null : elementActivity(element);
  const declared = (activity === null ? null : workService(activity[1].work))?.declared ?? null;
  const definitions = declared?.errorDefinitions ?? [];
  // Only an external task's worker reports beyond the result (CIB-EXT-0066): a report on another effect would give it a
  // meaning CIB has none for, so the input is rejected.
  const external = declared?.family === ImplementationFamily.ExternalTask;
  const script = (activity === null ? null : workReader(activity[1].work))?.script != null;
  switch (outcome.tag) {
    case EffectOutcomeTag.Success: {
      if (outcome.locals.length > 0 && !external) return failed(FailureTag.Rejected, "effect-worker-report-not-external");
      if (outcome.operations.length > 0 && !script) return failed(FailureTag.Rejected, "effect-operations-not-script");
      const admitted = admitValues(ctx.program.options.bounds, [...outcome.outputs, ...outcome.locals].map(([, value]) => value));
      if (!admitted.ok) return failedWith(admitted.failure);
      const defined = definedError(ctx, workerReads(ctx, state, item, outcome.outputs, outcome.locals), false, definitions);
      if (!defined.ok) return defined;
      const stored = openKindView(item.kind).effect?.errorMessage ?? null;
      if (defined.value !== null) return raiseFrom(write, ctx, item, place, defined.value, stored, outcome.outputs, outcome.locals, state);
      const results = activity === null ? [] : workResults(activity[1].work);
      const unshadowed = ([name]: readonly [string, unknown]): boolean => !outcome.locals.some(([local]) => local === name);
      // An external task's worker reports variables, which CIB writes outward from the task's execution before the report's
      // locals (`setVariables`, `setVariablesLocal`; `ExternalTaskEntity.java:509-517`, R-N3 E1): they are all the work's own
      // result, and only the locals take the locals' place (`localPlace`). The OutputSet reading keeps every value the
      // outputs' to consume. Any other effect's report has no locals.
      const reported = external && rule === LocalValues.ActivityLocals;
      const own = reported ? outcome.outputs : outcome.outputs.filter(([name]) => results.includes(name));
      const rest = reported ? outcome.locals
        : [...outcome.outputs.filter((entry) => !results.includes(entry[0]) && unshadowed(entry)), ...outcome.locals];
      // The outputs read a local before the variable of its name, whichever scope occurrence the variable was written to.
      const shown = own.filter(unshadowed);
      // An instance that is its own frame writes no outputs under `ActivityLocals` (`effectCompletion`), but a failure
      // of theirs still fails the result, so they are evaluated here for it.
      if (place.tag === LocalPlaceTag.Instance && rule === LocalValues.ActivityLocals) {
        const written = ctxCompletionOutputs(ctx, state.logicalTimeMs, rule, mappings, outputScope(ctx, state, item), shown, rest);
        if (!written.ok) return failedWith(written.failure);
      }
      const source = occurrenceSource(state, item.id.occurrence);
      const framed = ctxRequireFrame(ctx, state, item.element, item.id.occurrence);
      if (!framed.ok) return failedWith(framed.failure);
      const owner = occurrenceOf(state, item.id.occurrence);
      const installed = installResult(
        apply, write, ctx, script, owner !== null && continuationBody(owner.continuation) !== null, ownScope(state, item.id.occurrence, item.scope),
        () => localTarget(place, item.scope, LocalUse.Operation), source, outcome.operations, own, state,
      );
      if (!installed.ok) return installed;
      const kept = completionLocals(write, ctx, owner !== null && continuationBody(owner.continuation) !== null, place, source, item.scope, locals(rest), installed.value);
      if (!kept.ok) return kept;
      return committed(signal(kept.value, effectCompletion(place, rule, item.id.occurrence, shown, rest)));
    }
    case EffectOutcomeTag.BusinessFailure: {
      const admitted = admitValues(ctx.program.options.bounds, outcome.outputs.map(([, value]) => value));
      if (!admitted.ok) return failedWith(admitted.failure);
      // A worker's Error writes the variables reported with it outward too (`ExternalTaskEntity.java:434-437`).
      const [variables, held] = external && rule === LocalValues.ActivityLocals ? [outcome.outputs, []] : [[], outcome.outputs];
      return raiseFrom(write, ctx, item, place, outcome.code, outcome.message, variables, held, state);
    }
    case EffectOutcomeTag.TechnicalFailure:
      if (outcome.worker !== null) {
        // A worker's failure report writes its variables, then its locals, where a success would, but its task stays and
        // no Conditional item is offered the writes (`Writer.offered`); it stores its message and sets the task's retries to
        // its absolute count, opening the incident at 0 (`ExternalTaskEntity.java:402-422`, `:443-453`; R-N3 E3, E4, E7).
        const worker = outcome.worker;
        if (!external) return failed(FailureTag.Rejected, "effect-worker-report-not-external");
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
            if (defined.value !== null) return raiseFrom(write, ctx, item, place, defined.value, message, worker.variables, worker.locals, state);
            const source = occurrenceSource(state, item.id.occurrence);
            const framed = ctxRequireFrame(ctx, state, item.element, item.id.occurrence);
            if (!framed.ok) return failedWith(framed.failure);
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
          if (external) return failed(FailureTag.RolledBack, outcome.cause.code);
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

/**
 * The outputs the raising Activity `host` writes as it leaves (`mappedErrorOutputs`): an `installed` value takes the
 * place of the reported one of its name.
 */
function errorExitOutputs(ctx: Ctx, state: State, host: OccurrenceId, origin: Origin, envelope: Envelope | null,
  installed: readonly Binding[]): Result<readonly Binding[]> {
  switch (ctx.program.options.errorPathOutputs) {
    case ErrorPathOutputs.Mapped: {
      const reported = origin.patch.map(([name, value]): Binding => [name, installed.find(([caught]) => caught === name)?.[1] ?? value]);
      const unreported = installed.filter(([name]) => !origin.patch.some(([held]) => held === name));
      return ctxCompletionOutputs(ctx, state.logicalTimeMs, ctx.program.options.localValues, envelope?.outputs ?? [],
        ctxActivityScope(ctx, state, host, origin.scope), unreported, reported);
    }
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
 * input local or a value reported as a local, whoever reported it, is that local and ends with the Activity; any other is
 * written outward from the frame first, so an output of its name is written after it. The outputs read the result
 * `origin.patch` as a completion's do (`completionOutputs`), an installed value in place of the reported one of its name:
 * CIB's `setVariable` replaces the local it meets (`AbstractVariableScope.java:327-346`), so the two are one value, which
 * only the outputs read before it is lost with the task, a peculiarity of CIB (CIB-EXT-0028). Both writes apply at once
 * through `write` (`Data.writeOutputs`), so that the interrupted host's outputs the search evaluates next read them; the
 * Activity's removal is Propagation's to queue (`hostLeaves`).
 */
export function mappedErrorOutputs(write: WriteOutputs, ctx: Ctx, origin: Origin, installed: readonly Binding[], state: State): Outcome {
  const host = origin.host;
  if (host === null) return semanticFailure(SemanticCause.Invariant, "error-exit-without-host");
  const framed = ctxRequireFrame(ctx, state, origin.element, host);
  if (!framed.ok) return failedWith(framed.failure);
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

/**
 * Lean's `raiseFrom`: the business Error `code` from the effect `item`, `variables` written outward first (R-N3 E2), both
 * writes applied at once and carried on the raise to its catcher's begin (`raiseCarrying`, CIB-EXT-0066).
 */
function raiseFrom(write: WriteOutputs, ctx: Ctx, item: OpenItem, place: LocalPlace, code: string, message: string | null,
  variables: readonly Binding[], patch: readonly Binding[], state: State): Outcome {
  const accepted = errorPatchAccepted(ctx, patch);
  if (!accepted.ok) return failedWith(accepted.failure);
  const owner = occurrenceOf(state, item.id.occurrence);
  if (owner === null) return semanticFailure(SemanticCause.Invariant, "effect-result-without-occurrence");
  const framed = ctxRequireFrame(ctx, state, item.element, item.id.occurrence);
  if (!framed.ok) return failedWith(framed.failure);
  const source = occurrenceSource(state, item.id.occurrence);
  const written = variables.length === 0 ? committed(state)
    : write(ctx, ownScope(state, item.id.occurrence, item.scope), variables, { rule: WriteRule.Outward, source }, state);
  if (!written.ok) return written;
  const locals = ctx.program.options.localValues === LocalValues.OutputSet ? [] : patch;
  const placed = raisedLocals(write, ctx, place, source, owner.scope, locals, written.value);
  if (!placed.ok) return placed;
  return committed(raiseCarrying(placed.value, { tag: RaisedTag.Error, code, message },
    { element: item.element, scope: item.scope, activation: owner.activation, thrower: item.id.occurrence, host: item.id.occurrence, patch, decided: null }));
}

/** Lean's `definedError`: the code of the first error definition that holds, a failure no match when `lenient` (R-N3 E5). */
function definedError(ctx: Ctx, context: EvalContext, lenient: boolean, definitions: readonly ExternalErrorDefinition[]): Result<string | null> {
  for (const { errorRef, code, expression } of definitions) {
    if (errorRef === null || expression === null) continue;
    const evaluation = ctx.evaluate(context, expression);
    switch (evaluation.tag) {
      case EvaluationTag.Value: {
        const holds = asBool(evaluation.result);
        if (!holds.ok) return holds;
        if (holds.value !== true) continue;
        return code === null ? failed(FailureTag.RolledBack, "error-definition-without-code") : committed(code);
      }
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
 * §13.3.3; §10.4.1 "Receive Task Mapping"). A task with a Data Output requires a payload (`message-payload-required`)
 * and writes it through its outputs (`WorkHooks.payloadBindings`); a task without one rejects a payload
 * (`message-payload-not-accepted`), where BPMN lets it "not flow" (§10.4.1), account P1's restriction. The wait models
 * no key, since admission refuses a Receive Task correlation (`work.receive.correlation`), so a criterion is an API
 * criterion: `unsupported` under `ModeledKey`, which does not select one, and checked in the task's own scope under
 * `ApiCriteria` (`WorkHooks.criteriaHold`), as a Message subscription checks it. The delivery's own variables follow
 * the mapped outputs among the completion's writes, as on a catch (CIB-EXT-0025); `Hooks.delivered` admits them only
 * under `DeliveryVariables.Installs`. Its local ones land in the task's frame first (`deliveryLocals`): a Receive Task
 * with a Message is its own CIB scope and event scope (`BpmnParse.java:2753-2756`). CIB keeps its triggered-scope ones
 * in a map no later operation of the task reads (`EventHandlerImpl.java:64-69`, CIB-LIM-0197), so they are refused. A
 * Timer's fire is a timeout listener's (`fireTimeout`): its site stands at an Activity and holds a Timer, so neither
 * `activity-timer-without-timer` nor `feature/subscriptions.ts#trigger`'s arm at that site is reachable on either path
 * a fire takes (`Proofs.Step.timerFire_activity`, `Proofs.Step.dispatchFire_activity`).
 */
export function triggerActivity(
  hooks: WorkHooks,
  write: WriteOutputs,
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
      if (delivery.triggeredScopeVariables.length > 0) {
        // dynamic-only(extension CIB-LIM-0197): a delivery's lists are its caller's
        return failed(FailureTag.Unsupported, "delivery-variables-triggered-scope-receive-task");
      }
      const framed = deliveryLocals(write, ctx, item.id.occurrence, delivery.localVariables, state);
      if (!framed.ok) return failedWith(framed.failure);
      return committed(signal(framed.value, completeSignal(item.id.occurrence, leaveOutgoing, outputValues([...mapped, ...delivery.variables]), WriteRule.Outward)));
    }
  }
  return assertNever(fired);
}

/** `Hooks.completeCall`: only a Call Activity starts a called instance. */
export function completeCall(
  hooks: WorkHooks,
  write: WriteOutputs,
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
      return Call.returnFromCall(write, ctx, header, payload, work.payload, calledRoot, owner, (process, event, at, current) =>
        hooks.calledListen(ctx, process, event, at, current), (own, passed) =>
        completionLocals(write, ctx, continuationBody(owner.continuation) !== null, localPlace(ctx, owner.element, owner.id, owner.scope, passed),
          occurrenceSource(passed, owner.id), owner.scope, own, passed), state);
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
