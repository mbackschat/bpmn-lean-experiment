/**
 * Kernel hooks, transcribed from `Kernel/Hooks.lean`.
 *
 * The one seam between the generic step and the features. `step.ts` dispatches on element, event role, input and
 * signal and calls the field for that case; `registry.ts` fills the fields from the features. A lifecycle field a
 * registry leaves at its default refuses with `unsupported`, so an unregistered mechanism never silently drops a token;
 * the notification fields default to no-ops. The order in which `step.ts` calls hooks is semantic and owned by it
 * alone. Features never call each other: a feature that needs another feature's mechanism enqueues a `Signal`.
 */
// guard-exception(10): the Hooks layer imports only IL and State and has no family, so a split-off hooks module could not
// read `Ctx` without a layering finding (`scripts/kernel-structure.ts`, `mayImport`), and its Lean pair, at 699 nonblank
// lines on 2026-12-18, has no size reason to split; the transcription's switch arms make this file the longer half.
import {
  taskPriority,
  type VariableCopy,
  VariableCopyTag,
  untypedNull,
  MappingDialect,
  MappingSourceTag,
  OutputContext,
  ValueTag,
  ValueSourceTag,
  assertNever,
  compareStrings,
  mergeSort,
  elementEnvelope,
  elementEvent,
  elementGateway,
  elementHeader,
  elementScope,
  elementStart,
  eventPayloadCatch,
  programBoundary,
  triggerMessage,
  RootOutputsRerun,
  AbnormalScopeEnd,
  InterruptedScopeEnd,
  elementParameters,
  programElement,
  programFramesElement,
  programPublicId, programPublicNamed,
  utf8ByteSize,
  type ActivityPayload,
  type Boundary,
  type CorrelationCriterion,
  type Element,
  type ElementId,
  type Envelope,
  type EventPayload,
  type Expression,
  type FlowId,
  type GatewayPayload,
  type Header,
  type Mapping,
  type MappingSource,
  type MessageTrigger,
  type ParameterNode,
  type MultiInstance,
  type Program,
  type ScopePayload,
  type StartPayload,
  type Subscription,
  type Throw,
  type Trigger,
  type Value,
  type ValueSource,
  LocalValues, distinctCount,
} from "./il/types.js";
import { retryCycle, retryDue, type RetryCycle } from "./il/timer.js";
// The Timer lexemes reach the features through this hub, as Lean's `Kernel.Hooks` imports `Kernel.IL.Timer` publicly,
// so `il/timer.ts` keeps five direct importers (guard 15).
export { ClassifiedTag, TimerCode, TimerKind, armAt, classify, dynamicCode, periodMs, resolve, type Resolved } from "./il/timer.js";
export {
  addDoubles, decimalBound, decimalOfDouble, digitCount, divideDoubles, doubleNumeral, doubleOfDecimal, finiteDouble, multiplyDoubles, nearestDouble,
  negateDouble, orderDoubles,
  remainderDoubles, subtractDoubles, textOfDouble, wholeOfDouble, writtenDecimal,
} from "./il/double.js";
export { arrayBytes, canonicalDecimal, columnDateTime, entriesBytes, inValueDomain, integerBound, localDateTime, portableInteger, stringBytes, valueBytes, zonedDateTime } from "./il/values.js";
export { admitThen, admitValues } from "./state/values.js";
export { MomentViewTag, NumberViewTag, TextViewTag, asBool, asMoment, asNumber, asText } from "./state/views.js";
import { TextViewTag, asText } from "./state/views.js";
import {
  DeliveryTriggerTag,
  FailureTag,
  type HostRequest,
  SignalTag,
  WriteRule,
  committed,
  failed,
  instanceOf, instanceRoot, instanceText, root, handling, interrupt,
  type InstanceFailure,
  keyOf,
  keyed,
  leaveFlows,
  compensationsHeld,
  continuationBody,
  instanceRunning,
  occurrenceOf,
  openKindView,
  jobPhaseView,
  signal,
  visible,
  visibleOutside,
  type Binding,
  type IncidentDetail,
  type Issuer,
  type ConditionChoice,
  type CorrelationMatch,
  type DeliveryInput,
  type DeliveryTrigger,
  type EffectOutcome,
  type EvalContext,
  type FailedRun,
  type Fired,
  type Leave,
  type ListenerEvent,
  type MessageChannel,
  type MultiInstanceRun,
  type Occurrence,
  type OccurrenceName,
  type OccurrenceRef,
  type OpenItem,
  type UserTaskDetail,
  type UserTaskUpdate,
  type Origin,
  type Outcome,
  type Raised,
  type Result,
  type Resume,
  type ScopeOccurrence,
  type ScopeOccurrenceId,
  type StartInput,
  type StartTrigger,
  type State,
  type WaitView,
  type WriteEvent, type WriteSource, type Writer,
  SemanticCause,
  semanticFailure,
  issueNotAfter, type Issue, type IssueTable, type OccurrenceId, type ParkedIndex, type UnitKey, activationCount, ClaimSlotTag,
  compareClaimSlot, compareIssue, compareIssuePlace, freshIssue, type InstanceName, instanceTextWith, orderedEntries, orderedGet,
  scopeOf, type ActivationSlot, orderedSize, compareOccurrenceId, compareOccurrenceKey, inOpenOrder, ActivationRole, requested,
  spelledRole,
  activationRoleIsElement, activationRoleSharesCounter, siteRole, siteView,
  localScope, ownVariables, failedWith, type Answers,
  outputValues, occurrenceSource,
  type FlowSource,
} from "./state.js";
// Lean's `Kernel.Hooks` re-exports `Kernel.State.Removal` to the features and `Kernel.Step`; so does this module, which
// keeps the removal module's direct importers to this hub (guard 15).
export {
  attachedItems, cancelOccurrence, clearInside, closeOwnItems, disarm, failExit, idleWithout, interruptedIn, leaveScope, removeOccurrence, rewriteFrames, standingJobs, takeHeld, withdrawHeld, withdrawHeldOf, withdrawHost, withdrawInside, withdrawOccurrence,
} from "./state/removal.js";
import { clearInside, idleWithout, withdrawHost } from "./state/removal.js";
import { putHeld } from "./state/summarized.js";
// The closure's token take, re-exported to `step.ts`, as Lean's `Kernel.Hooks` re-exports `Kernel.State.Summarized`
// (guard 15).
export { holdWrites, offerCounted, rekindItem, takeToken } from "./state/summarized.js";
export { behind, crossed, stateCrossJob } from "./state/crossing.js";
import { crossed } from "./state/crossing.js";
export { heldWithin, inSubtree, inside, insideHas, itemKeysWithin, ownItems } from "./state/tree.js";
import { ownItems } from "./state/tree.js";

/**
 * An in-kernel evaluation. A failure is an absent reference (`unknown-variable`), which `Mapping.dialect` reads, or a
 * JUEL evaluation error (`juel.*`), which rolls the command back (CIB-OP-0004); `unsupported` is a value or Java
 * surface the kernel does not represent, never a semantic outcome
 * ([expression semantics](../../../docs/kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md#failure-semantics)).
 */
export enum EvaluationTag {
  Value = "value",
  Failure = "failure",
  Unsupported = "unsupported",
  Request = "request",
}

export type Evaluation =
  | { readonly tag: EvaluationTag.Value; readonly result: Value }
  | { readonly tag: EvaluationTag.Failure; readonly code: string }
  | { readonly tag: EvaluationTag.Unsupported; readonly code: string }
  /**
   * A script value whose answer the input does not carry: the site ends the input in this request (`HaltTag.Request`),
   * which its host answers before it runs the input again.
   */
  | { readonly tag: EvaluationTag.Request; readonly request: HostRequest };

/**
 * Whether a scope occurrence is a Multi-Instance instance, a compensation handler's context or ordinary (`scopeRole`).
 */
export enum ScopeRole {
  Ordinary = "ordinary",
  MultiInstanceInstance = "multiInstanceInstance",
  CompensationHandler = "compensationHandler",
}

/**
 * What the scope occurrence `scope` is, for a search that must not treat it as ordinary. It speaks of the scope
 * occurrence and its own element only: an instance scope of a Multi-Instance Sub-Process, or the root a Multi-Instance
 * Call's instance calls, is `MultiInstanceInstance` while the elements running in it are instances of nothing, which
 * `runsAsInstance` answers. It is read from the slots, since the occurrences that ended there may be gone when an
 * event arrives, and is a function of the state, never a query of `Ctx`.
 */
export function scopeRole(state: State, scope: ScopeOccurrenceId): ScopeRole {
  const owned = scopeOf(state, scope)?.occurrence ?? null;
  const owner = owned === null ? null : occurrenceOf(state, owned);
  const ownedByInstance = owner !== null && continuationBody(owner.continuation) !== null;
  if (compensationsHeld(state.slots.compensation, scope)) return ScopeRole.CompensationHandler;
  if (ownedByInstance || instanceRunning((body) => scopeOf(state, body)?.occurrence ?? null, state.slots.multiInstances, scope)) {
    return ScopeRole.MultiInstanceInstance;
  }
  return ScopeRole.Ordinary;
}

/**
 * Lean's `TakeOrder`: the order a leave takes its flows in (CIB-EXT-0027, CIB-OP-0016): `Declared`, as CIB takes them
 * while a process start, an element entry or a flow take of the innermost command runs beneath the take; `LastFirst`, as
 * CIB takes them when none does, because command code resumed a wait and its leave runs at the command's top
 * (`PvmAtomicOperationTransitionDestroyScope.java:128-134`, `CommandInvocationContext.java:93-136`); `Undecided` where
 * the kernel cannot tell the two apart, which `feature/flow.ts` refuses for a leave of two or more takes. `Ctx.takeOrder`
 * answers it; only `feature/flow.ts` reads it.
 */
export enum TakeOrder {
  Declared = "declared",
  LastFirst = "lastFirst",
  Undecided = "undecided",
}

/** The channel a Message trigger waits on: its Message's and Operation's identifiers, never its name (PC-MESSAGE-01). */
export function messageTriggerChannel(trigger: MessageTrigger): MessageChannel {
  return { messageId: trigger.messageRef, interfaceRef: trigger.interfaceRef, operationRef: trigger.operationRef };
}

export function deliveryTriggerChannel(trigger: DeliveryTrigger): MessageChannel | null {
  switch (trigger.tag) {
    case DeliveryTriggerTag.Message:
      return trigger.channel;
    case DeliveryTriggerTag.Signal:
      return null;
  }
  return assertNever(trigger);
}

/**
 * The members of an input collection in order, `null` for a value that is not a collection; a String List's members
 * are Strings.
 */
export function collectionItems(collection: Value): readonly Value[] | null {
  switch (collection.tag) {
    case ValueTag.StringList:
      return collection.items.map((value): Value => ({ tag: ValueTag.String, value }));
    case ValueTag.List:
      return collection.items;
    case ValueTag.Null:
    case ValueTag.Bool:
    case ValueTag.Int:
    case ValueTag.Decimal:
    case ValueTag.Double:
    case ValueTag.Date:
    case ValueTag.String:
    case ValueTag.Map:
    case ValueTag.Opaque:
      return null;
  }
  return assertNever(collection);
}

/**
 * The start Event a start input starts among the starts its trigger fired (`Hooks.startsFired`): the one it names, else
 * the only one; several unnamed are `start-ambiguous`, since one input starts one instance at one start.
 */
export function chooseStart(named: ElementId | null, fired: readonly ElementId[]): Result<ElementId> {
  if (named !== null) return fired.includes(named) ? committed(named) : failed(FailureTag.Rejected, "no-start-event");
  const [only, ...others] = fired;
  if (only === undefined) return failed(FailureTag.Rejected, "no-start-event");
  return others.length === 0 ? committed(only) : failed(FailureTag.Rejected, "start-ambiguous");
}

/**
 * Hold an occurrence whose InputSet is unavailable (`FeatureSlots.held`), and record it in the micro-step's Ready list:
 * the one writer of `Transition.ready`, so the list names exactly the occurrences the micro-step holds.
 */
export function hold(state: State, occurrence: Occurrence): State {
  return { ...putHeld(state, occurrence), draft: { ...state.draft, ready: [...state.draft.ready, keyOf(state, occurrence)] } };
}

/** Lean's `Listened`: what the listeners of one site did (`Hooks.listen`): none ran, they ran through, or one raised, which is queued. */
export enum Listened {
  Silent = "silent",
  Ran = "ran",
  Raised = "raised",
}

/**
 * Lean's `InstanceCompletion`: how a Multi-Instance instance's completion ends (`Hooks.instanceCompleted`): `Counted`, the loop
 * goes on from it; `Interrupted`, its writes' offer interrupted the body, so the completion is only checked and the loop
 * takes none of its continuation (`continueAfter` in `step.ts`).
 */
export enum InstanceCompletion {
  Counted = "counted",
  Interrupted = "interrupted",
}

/** What an expression evaluated from `scope` reads. */
export function evalContext(state: State, program: Program, scope: ScopeOccurrenceId): EvalContext {
  return { variables: visible(state, program, scope), nowMs: state.logicalTimeMs, bounds: program.options.bounds };
}

/**
 * What an expression of a site that belongs to `element` but stands outside it reads from `scope`, the element's own frame
 * or its loop's (`visibleOutside`).
 */
export function outsideContext(state: State, program: Program, element: ElementId, scope: ScopeOccurrenceId): EvalContext {
  return { variables: visibleOutside(state, program, element, scope), nowMs: state.logicalTimeMs, bounds: program.options.bounds };
}

/** How a catch trigger catches a raised event: its precedence, lower first, and the variables it writes. */
export interface Catch {
  readonly rank: number;
  readonly writes: readonly Binding[];
}

/**
 * What every hook may read: the program, the evaluator the profile selects, and the cross-owner queries. A feature
 * that needs to inspect a guarded type it does not own asks that type's owner through one of these queries, which
 * `step.ts` fills from the `Hooks` field of the same name.
 */
export interface Ctx {
  readonly program: Program;
  readonly evaluate: (context: EvalContext, expression: Expression) => Evaluation;
  /**
   * The value a structured mapping source builds from its node table (`MappingSource`), which `ctxEvaluateSource`
   * reads; `Hooks.construct`'s default is `unsupported` `mapping.structuredParameter`, the answer of a registry that
   * builds none.
   */
  readonly construct: (context: EvalContext, nodes: readonly ParameterNode[]) => Evaluation;
  /** Subscriptions: how a catch trigger catches a raised event, or `null` when it does not catch it. */
  readonly catches: (raised: Raised, trigger: Trigger) => Catch | null;
  /** Scopes: the start subscription and interrupting flag of an Event Sub-Process, `null` for another scope. */
  readonly eventStart: (payload: ScopePayload) => readonly [Subscription, boolean] | null;
  /**
   * `step.ts`: the running input's ranking of competing Conditional items (`ConditionChoice`), which only
   * `feature/subscriptions` reads.
   */
  readonly conditionChoices: readonly ConditionChoice[];
  /**
   * `step.ts`: the running input's issuing user (`Input.issuer`), whose evaluator `evaluate` is (`issuerContext`); an
   * effect and a thrown Signal record it (`ctxRecordedIssuer`).
   */
  readonly issuer: Issuer | null;
  /**
   * `step.ts`: whether the input is an effect result, which carries no user (`issuer-not-admitted`) while CIB runs its
   * continuation as a user: a synchronous delegate's in the command that reached the effect (CIB-OP-0002), an external
   * task's in its worker's own command (`HandleExternalTaskCmd.java:21-23`). Set from the input alone, so the closure's
   * context reads no before-state. Only `feature/work/call.ts` reads it, for a called instance's initiator (R-61,
   * CIB-LIM-0187).
   */
  readonly userUnknown: boolean;
  /**
   * `step.ts`: the running input's answers to host requests (`Input.answers`), which `feature/listeners.ts` reads for a
   * listener's (`issuerContext`); the evaluator reads a script's through `EvalContext.answers`.
   */
  readonly answers: Answers;
  /**
   * `step.ts`: the closure's order of units, which orders the pending positions its units issued (DC13,
   * `issueNotAfter`): breadth-first by default, the run log's under `declarationDepthFirst` (`unitCtx`). Read only
   * through `ctxPositionLe`.
   */
  readonly issuerOrder: (a: UnitKey, b: UnitKey) => number;
  /**
   * `step.ts`: a fresh issue's place in the closure's run order (DC13): under `declarationDepthFirst` its `orderKey`,
   * `[0, 0]` under `orderInvariant` and by default (`unitCtx`). A compensation record keeps its completion's
   * (`Compensable.rank`), so its order outlives the commit's renaming. `issued` resolves a fresh issue's unit.
   */
  readonly issueRank: (issued: IssueTable, issue: Issue) => readonly [number, number];
  /**
   * `step.ts`: under `declarationDepthFirst`, the fresh arrivals parked before the running unit, each at its place by its
   * issuing unit's run position (`runsOf`, DC14), which only `feature/flow.ts` and `step/offer.ts` read; empty under
   * `orderInvariant` (`unitCtx`). A read checks each place against the parked map.
   */
  readonly parkedRuns: ParkedIndex;
  /**
   * `step.ts`: whether `ctxProvisional`'s numbers are the commit's: where the schedule fixes the order of the closure's
   * units (`oneAtATime` in `step/offer.ts`), no unit yet to run issues an activation before one already issued (`unitCtx`);
   * not by default. Only `ctxNameFits` reads it.
   */
  readonly numbersExact: boolean;
  /**
   * `step.ts`: the order in which the occurrence named leaves, read in the state its leave runs from (`TakeOrder`), which
   * only `feature/flow.ts` reads. Fixed for the input's closure by `step` from the input and the state the input found
   * (`withTakeOrder` in `step/context.ts`); `Declared` by default, for a start and a cancellation, which CIB runs inside
   * a loop, and as a population evaluation or a publication takes no flow.
   */
  readonly takeOrder: (state: State, occurrence: OccurrenceId) => TakeOrder;
}

/** Lean's default `Ctx.issueRank`: no place in a run order, `[0, 0]`. */
export function unranked(): readonly [number, number] {
  return [0, 0];
}

/**
 * Lean's `Ctx.recordedIssuer`: the issuer an effect or a thrown Signal's intent records (`EffectDetail.issuer`,
 * `BroadcastIntent.issuer`): the running input's, or `null` when `behind` says its own unit runs past a transaction
 * boundary (an `asyncBefore` on the effect's Activity, an asynchronous Signal), as CIB's job executor runs a job
 * unauthenticated (`ExecuteJobsCmd.java:92-99`). Behind an earlier boundary the input crossed (`crossed`), CIB runs the
 * unit in a job when the boundary lies on its path and in the issuer's command when on a parallel one; the kernel does
 * not track the path, so an input carrying an issuer is `unsupported` there rather than recording either.
 */
export function ctxRecordedIssuer(ctx: Ctx, state: State, behind: boolean): Result<Issuer | null> {
  if (ctx.issuer === null || behind) return committed(null);
  // dynamic-only(mechanism CIB-LIM-0091): whether a closure crossed a boundary before the unit depends on the run's data and order
  if (crossed(ctx.program, state)) return failed(FailureTag.Unsupported, "issuer-after-async-boundary");
  return committed(ctx.issuer);
}

/**
 * Lean's `publishedNameCharacters`: the characters (Unicode code points) of a Message or Signal name, or a Signal
 * reference's namespace, at most. CIB persists a subscription's name in `ACT_RU_EVENT_SUBSCR.EVENT_NAME_`, varchar(255)
 * (`activiti.postgres.create.engine.sql:250`), which PostgreSQL counts in characters, and the Temporal host publishes
 * every name, bounding a literal one at deployment (`publishedNames` in `host.ts`, CIB-LIM-0142). A name an
 * expression evaluates to past it is `unsupported` where it is evaluated (`resolveName` and `signalAddress` in
 * `feature/subscriptions.ts`, `thrownAddress` in `feature/propagation/throws.ts`).
 */
export const publishedNameCharacters = 255;

/**
 * Lean's `nameWithinBound`: whether the name `text` is within `publishedNameCharacters`. The string iterator counts code
 * points, as Lean's `String.length` does, so an astral character counts once, not as its two UTF-16 units.
 */
export function nameWithinBound(text: string): boolean {
  let characters = 0;
  for (const _ of text) characters += 1;
  return characters <= publishedNameCharacters;
}

/**
 * A user's or group's identifier or a business key a run computed, held to `Bounds.keyBytes`: `text` itself, or
 * `unsupported`. It is checked where the finished identifier stands, since the expression's own result check does not see
 * a variable read (`ExpressionTag.Variable`), a List's member or an entry of a comma-separated text, and holds a text to
 * `Bounds.textBytes`.
 */
export function ctxIdentifier(ctx: Ctx, text: string): Result<string> {
  return utf8ByteSize(text) <= ctx.program.options.bounds.keyBytes
    ? committed(text)
    // dynamic-only(capacity CIB-LIM-0198): a computed identifier's length is the run's data; admission holds a stated one
    : failed(FailureTag.Unsupported, "identifier-bound");
}

/**
 * Lean's `incidentCauseUnits`: the UTF-16 code units of an incident's cause at most. CIB keeps a failed job's or external
 * task's message to its first 666 Java `char`s (`StringUtil.java:47,178`, `JobEntity.java:523`,
 * `ExternalTaskEntity.java:67,306`).
 */
export const incidentCauseUnits = 666;

/**
 * Lean's `cutCause`: the incident cause `text` cut to the longest prefix of whole characters within `incidentCauseUnits`,
 * an astral character counting its two UTF-16 units as a JavaScript string's and Java's lengths do. Where CIB's cut
 * splits a surrogate pair, keeping its first unit, the kernel drops the character, as Lean's text holds only whole
 * characters (CIB-LIM-0171).
 */
export function cutCause(text: string): string {
  if (text.length <= incidentCauseUnits) return text;
  let kept = 0;
  for (const character of text) {
    if (kept + character.length > incidentCauseUnits) break;
    kept += character.length;
  }
  return text.slice(0, kept);
}

/**
 * Lean's `lowered`: one retry fewer than `retries`, the profile's `defaultJobRetries` before a first failure: what one
 * failed run of a job, a Timer or an effect's job leaves (`DefaultJobRetryCmd#executeStandardStrategy`), whose incident
 * opens at none.
 */
export function lowered(defaultRetries: number, retries: number | null): number {
  return Math.max((retries ?? defaultRetries) - 1, 0);
}

/**
 * Lean's `retryCycleOf`: the retry cycle of the job `item` stands for, the `camunda:failedJobRetryTimeCycle` CIB's
 * `DefaultFailedJobParseListener` sets on its activity: a boundary's own; on a Multi-Instance element, an instance's on
 * its loop characteristics and its body's on the element itself, as CIB sets the element's own cycle on
 * `<id>#multiInstanceBody`, which carries the element's marks (`DefaultFailedJobParseListener.java:163-169`,
 * `BpmnParse.java:2412-2426`); any other element's on itself. An item stands for an instance where its anchor numbers on
 * the element's own counter (`siteRole`), an instance's effect, or where it is an instance's `asyncAfter` job
 * (`JobPhaseView.countsInstance`, R-04), CIB's at the inner activity; any other job's anchor numbers on the job counter, and a
 * looping element stands only its body's jobs there (`elementJobBefore`, `elementJobAfter`). An absent or empty text reads the
 * profile's `defaultRetryCycle`. An Activity without an asynchronous mark, or an instance whose loop characteristics
 * carry none, gets no cycle at all, not even the default, as CIB sets one only on an asynchronous activity
 * (`DefaultFailedJobParseListener.java:161-179`). Nor does a User Task's timeout listener's Timer, whatever its task
 * carries, nor a Signal delivery job (R-35): CIB looks a cycle up for the handler types it lists only, which omit
 * `timer-task-listener` and `event` (`SiteView.retryCycle`)
 * (`DefaultJobRetryCmd.java:47-53,63-67,126-142`). `null` is CIB's standard strategy, also for a text outside the subset.
 *
 * An expression is evaluated as the run fails, in the scope occurrence the item stands in, as CIB evaluates it on the
 * job's execution (`DefaultJobRetryCmd.java:148-186`): a String value is read as a literal's text, and any other value
 * or an evaluation that fails gives the standard strategy, since CIB logs that failure and reads `null`. CIB evaluates a
 * value that is itself an expression again, which the kernel reads as a text outside the subset. Admission refuses every
 * expression (`job.retryCycleExpression`), so the evaluation is the shape a later admission widens into.
 */
export function retryCycleOf(ctx: Ctx, state: State, item: OpenItem): Result<RetryCycle | null> {
  const program = ctx.program;
  if (!siteView(item.site).retryCycle) return committed(null);
  // `null`: CIB parses no cycle for the element.
  const texts = ((): readonly ValueSource[] | null => {
    const boundary = programBoundary(program, item.element);
    if (boundary !== null) return boundary[1].envelope.retryCycles;
    const found = programElement(program, item.element);
    if (found === null) return [];
    const envelope = elementEnvelope(found);
    if (envelope !== null) {
      const job = openKindView(item.kind).job;
      const instance = activationRoleIsElement(siteRole(item.site)) || (job !== null && jobPhaseView(job.phase).countsInstance);
      const loop = instance ? envelope.multiInstance : null;
      if (loop !== null) return loop.asyncBefore || loop.asyncAfter ? loop.retryCycles : null;
      return envelope.asyncBefore || envelope.asyncAfter ? envelope.retryCycles : null;
    }
    const payload = elementEvent(found)?.[1] ?? elementGateway(found)?.[1] ?? elementStart(found)?.[1] ?? null;
    return payload?.envelope.retryCycles ?? [];
  })();
  if (texts === null) return committed(null);
  const first = texts[0];
  const text = first === undefined ? committed(program.options.defaultRetryCycle) : retryCycleText(ctx, state, item, first);
  if (!text.ok) return text;
  return committed(text.value === null ? null : retryCycle(text.value));
}

/**
 * Lean's `jobPriority`: a job's or an external task's priority as CIB determines it when it creates one, the decimal text of
 * a Java `long`; a value that is no integer, or a failed evaluation, rolls the creating command back.
 */
export function jobPriority(ctx: Ctx, context: EvalContext, source: ValueSource | null): Result<string | null> {
  if (source === null) return committed(null);
  switch (source.tag) {
    case ValueSourceTag.Literal: {
      const value = taskPriority(source.value);
      // dynamic-only(mechanism PLAN:G): CIB refuses deploying such a text, and admission refuses every priority (`job.priority`)
      return value === null ? failed(FailureTag.Unsupported, "job-priority-text") : committed(String(value));
    }
    case ValueSourceTag.Expression: {
      const evaluation = ctx.evaluate(context, source.body);
      switch (evaluation.tag) {
        case EvaluationTag.Value: {
          const result = evaluation.result;
          switch (result.tag) {
            case ValueTag.Int: return committed(String(result.value));
            case ValueTag.Null: case ValueTag.Bool: case ValueTag.Decimal: case ValueTag.Double: case ValueTag.String:
            case ValueTag.Date: case ValueTag.StringList: case ValueTag.List: case ValueTag.Map: case ValueTag.Opaque:
              return failed(FailureTag.RolledBack, "job-priority-type");
          }
          return assertNever(result);
        }
        case EvaluationTag.Failure: return failed(FailureTag.RolledBack, evaluation.code);
        case EvaluationTag.Unsupported: return failed(FailureTag.Unsupported, evaluation.code);
        case EvaluationTag.Request: return requested(evaluation.request);
      }
      return assertNever(evaluation);
    }
  }
  return assertNever(source);
}

/** Lean's `retryCycleOf` text: a literal's, the profile's default for an empty one, or an expression's String value. */
function retryCycleText(ctx: Ctx, state: State, item: OpenItem, source: ValueSource): Result<string | null> {
  switch (source.tag) {
    case ValueSourceTag.Literal:
      return committed(source.value.length === 0 ? ctx.program.options.defaultRetryCycle : source.value);
    case ValueSourceTag.Expression: {
      const evaluation = ctx.evaluate(evalContext(state, ctx.program, item.scope), source.body);
      switch (evaluation.tag) {
        case EvaluationTag.Value: {
          const result = evaluation.result;
          switch (result.tag) {
            case ValueTag.String:
              return committed(result.value);
            case ValueTag.Null:
            case ValueTag.Bool:
            case ValueTag.Int:
            case ValueTag.Decimal:
            case ValueTag.Double:
            case ValueTag.Date:
            case ValueTag.StringList:
            case ValueTag.List:
            case ValueTag.Map:
            case ValueTag.Opaque:
              return committed(null);
          }
          return assertNever(result);
        }
        case EvaluationTag.Failure:
          return committed(null);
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

/**
 * Lean's `failedRun`: what a failed run leaves its job, a Timer's or an effect's, the retries left and, under a retry
 * cycle, the due time of its next run (`DefaultJobRetryCmd.java:94-123`). Without a cycle the job loses one retry and
 * keeps its due time; with one, its first failure (`retries === null`, CIB's `isFirstJobExecution`) starts from the
 * cycle's retries, and the next run waits `retryDue`; `null` when that time is past `maxDeadlineMs`.
 */
export function failedRun(
  defaultRetries: number, cycle: RetryCycle | null, retries: number | null, nowMs: number,
): readonly [number, number | null] | null {
  if (cycle === null) return [lowered(defaultRetries, retries), null];
  const left = retries ?? cycle.retries;
  const dueMs = retryDue(cycle, left, nowMs);
  return dueMs === null ? null : [Math.max(left - 1, 0), dueMs];
}

/**
 * Lean's `Ctx.positionLe`: whether the order position `left` comes no later than `right` in the closure in progress
 * (DC13), reading the units of pending positions from `state`'s issue table; every site that orders open items or other
 * positions reads this.
 */
export function ctxPositionLe(ctx: Ctx, state: State): (left: Issue, right: Issue) => boolean {
  return (left, right) => issueNotAfter(ctx.issuerOrder, state.issued, left, right);
}

/**
 * Lean's `State.pendingNumber`: a number for `activation` in the closure in progress; a pending activation's is its
 * counter's count, which no step of a closure writes, plus the issues `earlier` counts before it on its counter, which
 * also reads the unit that issued it, as this kernel's issue table, not the issue, holds it. A committed activation is
 * its number; a fresh issue tabled under another slot, which no well-formed issuer holds as an activation, its index.
 */
function pendingNumber(state: State, earlier: (activation: Issue, slot: ActivationSlot, unit: UnitKey) => number): (activation: Issue) => number {
  return (activation) => {
    const fresh = freshIssue(activation);
    if (fresh === null) return activation as number;
    const own = orderedGet(state.issued, activation, compareIssue);
    if (own === undefined || own.slot.tag !== ClaimSlotTag.Activation) return fresh.index;
    return activationCount(state, own.slot.slot) + earlier(activation, own.slot.slot, own.unit);
  };
}

/**
 * Lean's `Ctx.provisional`: the number the commit gives `activation` if no unit yet to run issues another of its counter
 * before it: the `pendingNumber` that counts the issues of its counter the closure made so far that `ctxPositionLe`
 * places no later, itself included. Exact under `declarationDepthFirst`; under `orderInvariant` a lower bound.
 */
export function ctxProvisional(ctx: Ctx, state: State): (activation: Issue) => number {
  return pendingNumber(state, (activation, own, ownUnit) => {
    const claim = { tag: ClaimSlotTag.Activation, slot: own } as const;
    let count = 0;
    for (const [issue, { slot, unit }] of orderedEntries(state.issued)) {
      const unitOf = (key: unknown) => (key === freshIssue(issue) ? unit : ownUnit);
      if (compareClaimSlot(slot, claim) === 0 && compareIssuePlace(ctx.issuerOrder, unitOf, issue, activation) <= 0) count += 1;
    }
    return count;
  });
}

/** Lean's `State.numberCeiling`: a bound on `ctxProvisional` read without its count, the `pendingNumber` that counts every issue of the closure. */
function numberCeiling(state: State): (activation: Issue) => number {
  return pendingNumber(state, () => orderedSize(state.issued));
}

/** Lean's `Ctx.nameText`: the identifier `name` denotes in the closure in progress, its pending activations numbered `ctxProvisional`ly. */
export function ctxNameText(ctx: Ctx, state: State, name: InstanceName): string {
  return instanceTextWith(name, ctxProvisional(ctx, state));
}

/**
 * Lean's `Ctx.nameFits`: whether a name issued in the closure may stand against `bound` UTF-8 bytes while it runs. Where
 * its numbers are not yet the commit's (`Ctx.numbersExact`) any may: which activations were issued before it depends on
 * the schedule, so the commit alone judges it (`step/commit.ts` `boundIdentities`). Elsewhere `ctxNameText` must fit: an
 * identifier grows with its numbers, so the one `numberCeiling` gives decides it when that one fits, and the count
 * `ctxProvisional` makes runs only near the bound (`Laws.Hooks.nameFits_eq`).
 */
export function ctxNameFits(ctx: Ctx, state: State, name: InstanceName, bound: number): boolean {
  return !ctx.numbersExact || utf8ByteSize(instanceTextWith(name, numberCeiling(state))) <= bound ||
    utf8ByteSize(ctxNameText(ctx, state, name)) <= bound;
}

/**
 * Whether `element`, running in the scope occurrence `scope`, is an instance of its own Multi-Instance Activity:
 * `scope` is a Multi-Instance instance's and belongs to `element`. An element inside an instance of an enclosing
 * Multi-Instance Sub-Process, or inside a called instance of a Multi-Instance Call, runs in a scope of another element
 * (#116). The scope's element is asked first: one lookup rules out the scopes of other elements, nearly every scope,
 * before the role (`scopeRole`) may pass over the running Multi-Instance Activities.
 */
export function runsAsInstance(state: State, element: ElementId, scope: ScopeOccurrenceId): boolean {
  return scopeOf(state, scope)?.element === element && scopeRole(state, scope) === ScopeRole.MultiInstanceInstance;
}

/**
 * Whether the occurrence `id`, running directly in `scope`, is the last path there: nothing would remain once it, its
 * items, what is attached to it and the scope occurrence it owns were gone (`idleWithout`), an `id` already gone
 * included. It is the kernel's reading of whether CIB runs that path on a concurrent execution
 * (`PvmAtomicOperationActivityEnd.java:75-88`): a queued token, a begun occurrence, a child scope occurrence, a
 * non-passive open item and an arrival parked or held at a join are each another path, as CIB keeps a concurrent
 * execution for each, an inactive one for an arrival waiting at a join. Every reader of that fact asks here: an instance
 * end that reruns output parameters (`ctxRerunsOutputs`), a raise caught at a busy called root (`propagation.ts`'s
 * `passCallOutputs`), a local value of an element without a frame (`localPlace` in `feature/work.ts`) and a delivery's
 * triggered-scope values at an interrupting boundary (`boundaryTargets` in `feature/subscriptions.ts`).
 */
export function ctxLastPath(ctx: Ctx, state: State, scope: ScopeOccurrenceId, id: OccurrenceId): boolean {
  return idleWithout(state, ctxPositionLe(ctx, state), scope, id);
}

/**
 * Lean's `Ctx.frameWrite`: a delivery's values that CIB sets on its receiver's own execution (CIB-EXT-0025,
 * `setVariablesLocal`), queued as a write into the frame of the receiving occurrence `owner` (`ctxDeliveryFrame`): CIB parses a
 * catch outside an Event-Based Gateway, a Receive Task with a Message and a boundary's host as a scope (R-49), so the
 * values end with it, a Multi-Instance host's in its body's scope occurrence. Under `LocalValues.OutputSet` no receiver
 * keeps a frame, so they are refused, never moved outward. Under `ActivityLocals` every receiver given values is one of
 * those, since a delivery on the unspecified channel, the one an addressless Receive Task takes, carries none
 * (`delivered`), so a receiver without its frame fails as an invariant: a begun receiver keeps its frame until its
 * removal (R-49).
 */
export function ctxFrameWrite(ctx: Ctx, owner: OccurrenceId, values: readonly Binding[], state: State): Result<State> {
  if (values.length === 0) return committed(state);
  const frame = ctxDeliveryFrame(ctx, owner, state);
  if (!frame.ok) return frame;
  return committed(signal(state, {
    tag: SignalTag.Write, scope: frame.value, writes: values, writer: { rule: WriteRule.Own, source: occurrenceSource(state, owner) },
  }));
}

/**
 * Lean's `Ctx.deliveryFrame`: the frame of the receiving occurrence `owner` that a delivery's local values land in
 * (`ctxFrameWrite`), the one owner of that choice and of its refusal and invariant failure.
 */
export function ctxDeliveryFrame(ctx: Ctx, owner: OccurrenceId, state: State): Result<ScopeOccurrenceId> {
  const selected = ctx.program.options.localValues;
  switch (selected) {
    case LocalValues.OutputSet:
      // dynamic-only(mechanism CIB-EXT-0025): whether a delivery sets local values is its caller's
      return failed(FailureTag.Unsupported, "delivery-variables-without-frame");
    case LocalValues.ActivityLocals: {
      const frame = localScope(state, owner);
      return frame === null ? semanticFailure(SemanticCause.Invariant, "delivery-frame-gone") : committed(frame);
    }
  }
  return assertNever(selected);
}

/**
 * Lean's `Ctx.requireFrame`: the check every site that writes from the frame of the occurrence `occurrence` of `element`
 * runs first, where a missing frame would send the values outside it (R-49): a framed element (`programFramesElement`)
 * whose frame does not stand fails as an invariant, a begun occurrence of a framed element keeping its frame until its
 * removal. An element without a frame passes, since its enclosing scope occurrence is its own (clause 6).
 */
export function ctxRequireFrame(ctx: Ctx, state: State, element: ElementId, occurrence: OccurrenceId): Result<null> {
  const entry = programElement(ctx.program, element);
  if (entry !== null && programFramesElement(ctx.program, entry) && localScope(state, occurrence) === null) {
    return semanticFailure(SemanticCause.Invariant, "own-frame-gone");
  }
  return committed(null);
}

/**
 * Whether a Terminate End in `scope` ends the process instance abnormally (CIB-INT-0007): the instance's own root under
 * `AbnormalScopeEnd.WithoutOutflow`, since "the entire Process is abnormally terminated" (BPMN 2.0.2 §13.5.6). CIB
 * completes the instance.
 */
export function ctxEndsInstance(ctx: Ctx, scope: ScopeOccurrenceId): boolean {
  const selected = ctx.program.options.abnormalScopeEnd;
  switch (selected) {
    case AbnormalScopeEnd.WithoutOutflow:
      return scope === root;
    case AbnormalScopeEnd.CompletesNormally:
      return false;
  }
  return assertNever(selected);
}

/**
 * Whether a Sub-Process an interrupting Event Sub-Process interrupted ends terminated or failed once the handler ends
 * (`InterruptedScopeEnd.Terminated`, CIB-INT-0007).
 */
export function ctxInterruptedEnds(ctx: Ctx): boolean {
  const selected = ctx.program.options.interruptedScopeEnd;
  switch (selected) {
    case InterruptedScopeEnd.Terminated:
      return true;
    case InterruptedScopeEnd.Completed:
      return false;
  }
  return assertNever(selected);
}

/**
 * Whether the end of an interrupting Event Sub-Process of `scope` ends the process instance abnormally: the instance's own
 * root under `InterruptedScopeEnd.Terminated` (BPMN 2.0.2 §13.5.4).
 */
export function ctxInterruptionEndsInstance(ctx: Ctx, scope: ScopeOccurrenceId): boolean {
  return ctxInterruptedEnds(ctx) && scope === root;
}

/**
 * Lean's `Ctx.interruptInside`: an interrupting Event Sub-Process's clearing of the scope occurrence `scope` it interrupts,
 * keeping `keep`; its begin clears (`enterSubProcess`), or, where it stands its `asyncBefore` as a job (R-06), the step its
 * firing queues (`SignalTag.Interrupt`).
 */
export function ctxInterruptInside(
  ctx: Ctx, scope: ScopeOccurrenceId, keep: readonly OccurrenceId[], handled: InstanceFailure | null, state: State,
): State {
  const inside = clearInside(withdrawHost(state, scope), ctxPositionLe(ctx, state), scope, keep);
  const interrupted = ctxInterruptedEnds(ctx) ? interrupt(inside, scope) : inside;
  return ctxInterruptionEndsInstance(ctx, scope) ? handling(interrupted, handled) : interrupted;
}

/**
 * Whether the flow node `element`, which leaves by no flow as the occurrence `id` in `scope`, ends its instance by a
 * command CIB rolls back (`RootOutputsRerun.RollsBack`, CIB-LIM-0006): it carries output parameters
 * (`elementParameters`), it runs directly in its instance's root, a called one included, and its path is the last there
 * (`ctxLastPath`). CIB ends such a path with `end(true)`, which destroys the node's scope execution, running its output
 * parameters once, and leaves the node set on the process-instance execution, whose destruction runs them again
 * (`PvmAtomicOperationActivityEnd.java:60-88`, `PvmAtomicOperationProcessEnd.java:83`, `ExecutionEntity.java:521-525`);
 * they write to its parent scope, which a process instance lacks (`IoParameter.java:50-51`, `OutputParameter.java:44-53`).
 * The leaves that reach it are an uncaught Error under `UnhandledError.EndsThrowingPath` and a completion with no
 * outgoing flow (`flow.ts`'s `outflow`), a Sub-Process's included. No Multi-Instance node reaches it: admission refuses
 * its output parameters (`multiInstance.mappings`), as CIB does at deployment (`BpmnParse.java:4854-4856`). An End
 * Event's outputs are refused at admission, as CIB refuses them (`:4851-4853`), and so is every Event's parameters
 * (`event.inputOutput`), which lifting widens this to an intermediate Event; a compensation handler completes into its
 * run, never through a leave with no flow.
 */
export function ctxRerunsOutputs(ctx: Ctx, state: State, element: ElementId, scope: ScopeOccurrenceId, id: OccurrenceId): boolean {
  const selected = ctx.program.options.rootOutputsRerun;
  switch (selected) {
    case RootOutputsRerun.None:
      return false;
    case RootOutputsRerun.RollsBack: {
      const node = programElement(ctx.program, element);
      return node !== null && elementParameters(node)[1].length > 0 && instanceRoot(state, scope) === scope &&
        ctxLastPath(ctx, state, scope, id);
    }
  }
  return assertNever(selected);
}

/**
 * `bindings` with only the last binding of each target, by target name: a target bound twice keeps the value written
 * last, as CIB's sequential writes do, and the bindings, one per target, then commute, so they are kept in the name
 * order a publication shows them in.
 */
export function lastWrites(bindings: readonly Binding[]): readonly Binding[] {
  return mergeSort(keyed(bindings), (left, right) => compareStrings(left[0], right[0]) <= 0);
}

/** A mapping source's evaluation: an expression's by the profile's evaluator, a structured value's by `Ctx.construct`. */
export function ctxEvaluateSource(ctx: Ctx, context: EvalContext, source: MappingSource): Evaluation {
  switch (source.tag) {
    case MappingSourceTag.Expression: return ctx.evaluate(context, source.body);
    case MappingSourceTag.Structured: return ctx.construct(context, source.nodes);
  }
  return assertNever(source);
}

/**
 * Evaluate each mapping's source in document order, as CIB runs a parameter list one at a time (`IoMapping.java:38-48`),
 * against `reads(earlier)`, the context given the bindings `earlier` the mappings before it made. A failed source is
 * read by the mapping's dialect: a Data Association's source is unavailable (`null`, BPMN 2.0.2 §10.4.2, which the
 * caller decides on) and the later sources are still evaluated, an `ioParameter` source, an expression or a structured
 * value, rolls the command back with the evaluation's own code (CIB-EXT-0024), and a `callVariable` copy reads null
 * (CIB-EXT-0021). The first rollback or `unsupported` ends the evaluation, so a later mapping is never reached, as in
 * CIB, where the first throwing parameter ends the command. A target bound twice keeps its last value (`lastWrites`).
 * Features share it here because they never import each other.
 */
export function ctxEvaluateMappingsWith(
  ctx: Ctx,
  reads: (earlier: readonly Binding[]) => EvalContext,
  mappings: readonly Mapping[],
): Result<readonly Binding[] | null> {
  const made: Binding[] = [];
  let available = true;
  for (const mapping of mappings) {
    const next = mappingStep(mapping, ctxEvaluateSource(ctx, reads(made), mapping.source));
    if (!next.ok) return next;
    if (next.value === null) available = false;
    else made.push([mapping.target, next.value]);
  }
  return committed(available ? lastWrites(made) : null);
}

/**
 * A CIB business key, a Signal throw's (CIB-EXT-0040) or a called instance's (`camunda:in businessKey`): a String,
 * `null` being none; another type is CIB's failed cast (`CallableElement.getBusinessKey`), which rolls back with
 * `castFailure`. A key is an identifier (`ctxIdentifier`). Features share it here because they never import each other.
 */
export function ctxEvaluateBusinessKey(
  ctx: Ctx,
  context: EvalContext,
  castFailure: string,
  expression: Expression | null,
): Result<string | null> {
  if (expression === null) return committed(null);
  const evaluation = ctx.evaluate(context, expression);
  switch (evaluation.tag) {
    case EvaluationTag.Value: {
      const text = asText(evaluation.result);
      if (!text.ok) return text;
      switch (text.value.tag) {
        case TextViewTag.Text:
          return ctxIdentifier(ctx, text.value.value);
        case TextViewTag.Null:
          return committed(null);
        case TextViewTag.Other:
          return failed(FailureTag.RolledBack, castFailure);
      }
      return assertNever(text.value);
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

/**
 * Lean's `Ctx.spliceCopies`: a copy list's bindings in document order (CIB-EXT-0021, CIB-EXT-0040): each value copy
 * evaluated against `context` as `ctxEvaluateMappings` evaluates it, and each `variables="all"` entry copying
 * `all(scopeLocal)`, innermost frame first, a later target replacing an earlier (`CallableElement.java:127-135`). CIB
 * collects an all-entry's name from the nearest frame that holds it (`AbstractVariableScope.java:110-125`), so its
 * bindings are reversed: a shadowed name's innermost binding comes last and `lastWrites` keeps it. An unavailable source
 * leaves the later entries evaluated and the list unavailable (`null`).
 */
export function ctxSpliceCopies(
  ctx: Ctx, context: EvalContext, all: (scopeLocal: boolean) => readonly Binding[], copies: readonly VariableCopy[],
): Result<readonly Binding[] | null> {
  const made: Binding[] = [];
  let available = true;
  for (const entry of copies) {
    const bindings = spliceEntry(ctx, context, all, entry);
    if (!bindings.ok) return bindings;
    if (bindings.value === null) available = false;
    else made.push(...bindings.value);
  }
  return committed(available ? lastWrites(made) : null);
}

/** One entry of `ctxSpliceCopies`: a value copy's binding, `null` when unavailable, or an all-entry's reversed bindings. */
function spliceEntry(
  ctx: Ctx, context: EvalContext, all: (scopeLocal: boolean) => readonly Binding[], entry: VariableCopy,
): Result<readonly Binding[] | null> {
  switch (entry.tag) {
    case VariableCopyTag.Copy:
      return ctxEvaluateMappings(ctx, context, [entry.mapping]);
    case VariableCopyTag.AllVariables:
      return committed([...all(entry.scopeLocal)].reverse());
  }
  return assertNever(entry);
}

/** `ctxEvaluateMappingsWith` where every mapping reads `context`, which no earlier mapping changes. */
export function ctxEvaluateMappings(ctx: Ctx, context: EvalContext, mappings: readonly Mapping[]): Result<readonly Binding[] | null> {
  return ctxEvaluateMappingsWith(ctx, () => context, mappings);
}

/** One mapping's binding, `null` when its Data Association source is unavailable. */
function mappingStep(mapping: Mapping, evaluation: Evaluation): Result<Value | null> {
  switch (evaluation.tag) {
    case EvaluationTag.Value:
      return committed(evaluation.result);
    case EvaluationTag.Unsupported:
      return failed(FailureTag.Unsupported, evaluation.code);
    case EvaluationTag.Failure:
      return unavailableSource(mapping, evaluation.code);
    case EvaluationTag.Request:
      return requested(evaluation.request);
  }
  return assertNever(evaluation);
}

function unavailableSource(mapping: Mapping, code: string): Result<Value | null> {
  switch (mapping.dialect) {
    case MappingDialect.DataAssociation:
      return committed(null);
    case MappingDialect.IoParameter:
      return failed(FailureTag.RolledBack, code);
    case MappingDialect.CallVariable:
      return committed(untypedNull);
  }
  return assertNever(mapping.dialect);
}

/**
 * What an Activity's or a Scope's next output mapping reads, given the outputs `written` before it: `own`, the frame's
 * submitted values and own locals, `installed`, the values the frame set before its outputs run, then `outer`, the
 * chain the outputs are written into. Under `OutputContext.activityScope` the outputs read every name where CIB holds
 * it when the next parameter resolves in the frame. CIB writes each output parameter into the outer scope before it
 * evaluates the next one (`IoMapping.java:44-48`, `OutputParameter.java:44-52`), so the outputs already written stand
 * behind `own`, the latest first. An installed value went through `setVariable` on the frame's execution
 * (`AbstractVariableScope.java:331-345`): one of a name the frame holds is that local and shadows, any other reached
 * its nearest owner or the root, where a later write of the same name replaces it, so it stands behind the written
 * outputs and ahead of the outer chain (CIB-EXT-0031).
 */
export function ctxOutputReads(
  ctx: Ctx, nowMs: number, own: readonly Binding[], installed: readonly Binding[], outer: readonly Binding[],
): (written: readonly Binding[]) => EvalContext {
  switch (ctx.program.options.outputContext) {
    case OutputContext.Submission:
      return () => ({ variables: [...installed, ...own, ...outer], nowMs, bounds: ctx.program.options.bounds });
    case OutputContext.ActivityScope: {
      const owned = (name: string): boolean => own.some(([other]) => other === name);
      const held = installed.filter(([name]) => owned(name));
      const outward = installed.filter(([name]) => !owned(name));
      return (written) => ({
        variables: [...held, ...own, ...[...written].reverse(), ...outward, ...outer], nowMs, bounds: ctx.program.options.bounds,
      });
    }
  }
  return assertNever(ctx.program.options.outputContext);
}

/** The bindings of `mappings` where an unavailable source has no state to wait in, a semantic failure. */
export function ctxRequireMappingsWith(
  ctx: Ctx, reads: (earlier: readonly Binding[]) => EvalContext, mappings: readonly Mapping[],
): Result<readonly Binding[]> {
  const evaluated = ctxEvaluateMappingsWith(ctx, reads, mappings);
  if (!evaluated.ok) return evaluated;
  return evaluated.value === null
    ? semanticFailure(SemanticCause.Model, "mapping-source-unavailable")
    : committed(evaluated.value);
}

/** `ctxRequireMappingsWith` where every mapping reads `context`. */
export function ctxRequireMappings(ctx: Ctx, context: EvalContext, mappings: readonly Mapping[]): Result<readonly Binding[]> {
  return ctxRequireMappingsWith(ctx, () => context, mappings);
}

/**
 * The frame the outputs of the Activity occurrence `occurrence` in `scope` read besides the submitted values: nothing
 * under the standards reading; under `OutputContext.ActivityScope` (CIB-EXT-0031) its own locals, the captured inputs,
 * and the chain from `scope`, into which the outputs are written, which `ctxOutputReads` orders.
 */
export function ctxActivityScope(ctx: Ctx, state: State, occurrence: OccurrenceId, scope: ScopeOccurrenceId): readonly [readonly Binding[], readonly Binding[]] {
  switch (ctx.program.options.outputContext) {
    case OutputContext.Submission:
      return [[], []];
    case OutputContext.ActivityScope: {
      const local = localScope(state, occurrence);
      return [local === null ? [] : ownVariables(state, local), visible(state, ctx.program, scope)];
    }
  }
  return assertNever(ctx.program.options.outputContext);
}

/**
 * The outputs a completion writes, from the values it submits. The submission must be exactly the Activity's OutputSet
 * (BPMN 2.0.2 §10.4.1): every output mapping evaluates against the submitted values alone, no name is submitted twice,
 * and no submitted value is superfluous (dropping it leaves the outputs evaluable). Anything else is rejected, so a
 * completion never commits a partial or unmediated write. Under `LocalValues.ActivityLocals` a superfluous value is an
 * Activity local that ends with the Activity, never written (CIB-EXT-0015). The mappings also read `scope` behind the
 * submitted values (`ctxActivityScope`), and `installed`, the values the completion set through the Activity's frame
 * before its outputs run, where that write left them (`ctxOutputReads`); no name is installed twice either.
 */
export function ctxCompletionOutputs(
  ctx: Ctx,
  nowMs: number,
  unconsumed: LocalValues,
  mappings: readonly Mapping[],
  scope: readonly [readonly Binding[], readonly Binding[]],
  installed: readonly Binding[],
  values: readonly Binding[],
): Result<readonly Binding[]> {
  const evaluated = (variables: readonly Binding[]): Result<readonly Binding[] | null> =>
    ctxEvaluateMappingsWith(ctx, ctxOutputReads(ctx, nowMs, [...variables, ...scope[0]], installed, scope[1]), mappings);
  const fills = (variables: readonly Binding[]): boolean => {
    const result = evaluated(variables);
    return result.ok && result.value !== null;
  };
  const names = values.map(([name]) => name);
  const given = [...names, ...installed.map(([name]) => name)];
  if (distinctCount(given) !== given.length) return failed(FailureTag.Rejected, "duplicate-output");
  const written = evaluated(values);
  if (!written.ok) return failedWith(written.failure);
  if (written.value === null) return failed(FailureTag.Rejected, "output-unavailable");
  switch (unconsumed) {
    case LocalValues.ActivityLocals:
      return committed(written.value);
    case LocalValues.OutputSet:
      return names.some((name) => fills(values.filter(([other]) => other !== name)))
        ? failed(FailureTag.Rejected, "undeclared-output")
        : committed(written.value);
  }
  return assertNever(unconsumed);
}

/**
 * Lean's `Ctx.refOccurrences`: the occurrences the reference `ref` may name, in key order, one lookup in the reference
 * index (`State.refs`) for each element its public identifier names (`programPublicNamed`, DC21).
 */
export function refOccurrences(ctx: Ctx, state: State, ref: OccurrenceRef): Occurrence[] {
  return programPublicNamed(ctx.program, ref.element).flatMap((element) => {
    const id = orderedGet(state.refs, { processInstanceId: ref.processInstanceId, element, activation: ref.activation, role: spelledRole(ref) },
      compareOccurrenceKey);
    const found = id === undefined ? null : occurrenceOf(state, id);
    return found === null ? [] : [found];
  }).sort((left, right) => compareOccurrenceId(left.id, right.id));
}

/**
 * The open item with the public identity `occurrence` whose view has the detail `detail` reads, with that detail: the
 * first in the order the items opened among the items of the occurrences the reference may name (`refOccurrences`),
 * each read as its key range (`ownItems`), never a pass over the open items.
 */
export function itemDetailOf<T>(
  ctx: Ctx, state: State, occurrence: OccurrenceRef, detail: (view: WaitView) => T | null,
): readonly [OpenItem, T] | null {
  const items = refOccurrences(ctx, state, occurrence).flatMap((found) => ownItems(state, found.id));
  for (const item of inOpenOrder(ctxPositionLe(ctx, state), items)) {
    const owner = occurrenceOf(state, item.id.occurrence);
    if (programPublicId(ctx.program, item.element) !== occurrence.element ||
      owner?.activation !== occurrence.activation || // a committed activation is its number
      instanceText(instanceOf(state, item.scope)) !== occurrence.processInstanceId ||
      owner === null || !activationRoleSharesCounter(owner.role, spelledRole(occurrence))) continue;
    const found = detail(openKindView(item.kind));
    if (found !== null) return [item, found];
  }
  return null;
}

/** The open item with the public identity `occurrence` whose view has the detail `detail` reads. */
export function itemOf(ctx: Ctx, state: State, occurrence: OccurrenceRef, detail: (view: WaitView) => unknown): OpenItem | null {
  return itemDetailOf(ctx, state, occurrence, detail)?.[0] ?? null;
}

/**
 * Lean's `ownSubscription?`: the subscription `element` itself opens its item with, a catch Event's or an Event
 * Sub-Process start's. An Activity's own subscription (a Receive Task) is the work feature's.
 */
function ownSubscription(ctx: Ctx, element: Element): Subscription | null {
  const event = elementEvent(element);
  const catchEvent = event === null ? null : eventPayloadCatch(event[1]);
  if (catchEvent !== null) return catchEvent;
  const start = elementStart(element);
  const parent = start === null || start[0].parent === null ? null : programElement(ctx.program, start[0].parent);
  const scope = parent === null ? null : elementScope(parent);
  return (scope === null ? null : ctx.eventStart(scope[1]))?.[0] ?? null;
}

/**
 * The subscription the element `id` opens its item with: a boundary's or its own (`ownSubscription`). Subscriptions and
 * Correlation share it here because features never import each other; Subscriptions asks it of an open item's element and
 * of an element a ranking names.
 */
export function subscriptionOf(ctx: Ctx, id: ElementId): Subscription | null {
  const boundary = programBoundary(ctx.program, id);
  if (boundary !== null) return boundary[1].subscription;
  const element = programElement(ctx.program, id);
  return element === null ? null : ownSubscription(ctx, element);
}

/**
 * Lean's `subscribers`: every element of the program that opens an item with a subscription, with that subscription: all
 * `subscriptionOf` finds, in one pass over the program.
 */
export function subscribers(ctx: Ctx): readonly (readonly [ElementId, Subscription])[] {
  return ctx.program.elements.flatMap((element) => {
    const boundaries = (elementEnvelope(element)?.boundaries ?? []).map((boundary) => [boundary.id, boundary.subscription] as const);
    const own = ownSubscription(ctx, element);
    return own === null ? boundaries : [...boundaries, [elementHeader(element).id, own] as const];
  });
}

/**
 * Lean's `Trigger.modeledKeys`: the correlation keys a trigger models, which a publication is matched with: the one
 * reading of them, which `Hooks.correlates` asks of a waiting item and the commit of every subscriber (`keyedElements` in
 * `step/commit.ts`).
 */
export function triggerModeledKeys(trigger: Trigger): readonly CorrelationCriterion[] {
  return triggerMessage(trigger)?.correlation ?? [];
}

/**
 * The one way a boundary fires: an interrupting boundary first cancels the occurrence `host` it hangs on, if any; then
 * the boundary's occurrence, the reservation `reserved` or a fresh one, begins and leaves on its flows in `scope`
 * (BPMN 2.0.2 §13.5.3, §10.5.6). A fresh one's begin offers `offers`, a caught raise's (`SignalTag.Occur`); a reservation
 * is a subscription's, whose firing carries none.
 */
export function boundaryFire(
  boundary: Boundary,
  host: OccurrenceId | null,
  reserved: OccurrenceId | null,
  scope: ScopeOccurrenceId,
  writes: readonly Binding[],
  offers: readonly WriteEvent[],
  state: State,
): State {
  const interrupted = boundary.interrupting && host !== null
    ? signal(state, { tag: SignalTag.Cancel, occurrence: host })
    : state;
  const leave = leaveFlows(boundary.outgoing);
  return signal(interrupted, reserved !== null
    ? { tag: SignalTag.Complete, occurrence: reserved, leave, outputs: outputValues(writes), rule: WriteRule.Outward }
    : { tag: SignalTag.Occur, element: boundary.id, scope, leave, writes, rule: WriteRule.Outward, offers });
}

/**
 * What a Scope begins with besides its evaluated inputs. `inner` is the reservation of an Event Sub-Process's start
 * Event, when a subscription triggered it, `handled` the Error that began it, when one did, `locals` the values a
 * Message delivery sets on the triggered scope (`BeginRequest.locals`), and `offers` the writes a raise it caught left
 * unoffered (`BeginRequest.offers`), which its outer dispatch offers (`step/begin.ts#Proceeds.carried`).
 */
export interface ScopeEntry {
  readonly inner: OccurrenceId | null;
  readonly handled: InstanceFailure | null;
  readonly locals: readonly Binding[];
  readonly offers?: readonly WriteEvent[];
}

/** The default of every lifecycle hook: the mechanism is not registered, a wiring defect `registry.ts#hooks` excludes. */
function refuse(code: string): Outcome {
  return semanticFailure(SemanticCause.Invariant, code);
}

export interface Hooks {
  /** Starts: a start Event's occurrence began; what its trigger carried is written already (`step.ts#beginRoot`). */
  readonly arriveStart: (ctx: Ctx, header: Header, payload: StartPayload, occurrence: Occurrence, state: State) => Outcome;
  /** Starts: what a start Event's trigger writes, with the state at its logical time (`startValues` in `feature/starts.ts`). */
  readonly startValues: (ctx: Ctx, payload: StartPayload, trigger: StartTrigger, state: State) => Result<readonly [State, readonly Binding[]]>;
  /**
   * Work: an Activity occurrence's entry, the first stage of its begin (R-69, `step/begin.ts#activityEntry`): its inputs
   * evaluated and its local scope entered, or the occurrence held (`null`).
   */
  readonly enterActivity: (
    ctx: Ctx, header: Header, payload: ActivityPayload, occurrence: Occurrence, state: State) => Result<readonly [State, readonly Binding[] | null]>;
  /**
   * Work: an entered Activity's behaviour, its begin's last stage, given its inputs, the state its begin started from and
   * the state its earlier stages left.
   */
  readonly behaveActivity: (
    ctx: Ctx, header: Header, payload: ActivityPayload, occurrence: Occurrence, inputs: readonly Binding[], arrived: State, state: State) => Outcome;
  /**
   * MultiInstance: a body occurrence's entry (R-69): the body scope occurrence it enters, its counters unset, or the body
   * held (`null`).
   */
  readonly enterBody: (
    ctx: Ctx, header: Header, envelope: Envelope, loop: MultiInstance, occurrence: Occurrence, state: State) => Result<readonly [State, ScopeOccurrenceId | null]>;
  /**
   * MultiInstance: an entered body's behaviour in the scope occurrence its entry entered: its count read, then the body
   * completed at once or its counters set and its instances begun or staged.
   */
  readonly behaveBody: (
    ctx: Ctx, header: Header, envelope: Envelope, loop: MultiInstance, occurrence: Occurrence, scope: ScopeOccurrenceId, state: State) => Outcome;
  /**
   * Scopes: a Scope occurrence's entry (R-69): an interrupting Event Sub-Process's clearing and the scope occurrence it
   * enters with its inputs, or the occurrence held (`null`).
   */
  readonly enterSubProcess: (
    ctx: Ctx, header: Header, payload: ScopePayload, occurrence: Occurrence, entry: ScopeEntry, state: State) => Result<readonly [State, ScopeOccurrenceId | null]>;
  /** Scopes: an entered Scope's behaviour, its start Event begun inside the scope occurrence it entered. */
  readonly behaveSubProcess: (
    ctx: Ctx, header: Header, payload: ScopePayload, entry: ScopeEntry, scope: ScopeOccurrenceId, state: State) => Outcome;
  /**
   * Flow: a Gateway occurrence's behaviour, its begin's last stage, and what a parked join's offer runs again
   * (`step/offer.ts#offerParked`), which is no begin.
   */
  readonly arriveGateway: (ctx: Ctx, header: Header, payload: GatewayPayload, occurrence: Occurrence, state: State) => Outcome;
  /** Work: a catching or throwing Event's frame with its inputs (R-16), or the state unchanged where it has none. */
  readonly enterEvent: (ctx: Ctx, header: Header, payload: EventPayload, occurrence: Occurrence, state: State) => Outcome;
  /** Subscriptions: a catch Event's own opening (R-69's stage 2, D5): its subscription's item, unevaluated. */
  readonly openCatch: (ctx: Ctx, subscription: Subscription, occurrence: Occurrence, state: State) => Outcome;
  /**
   * Subscriptions: a catch Event's behaviour: its own item evaluated once where it is Conditional
   * (`IntermediateConditionalEventBehavior.execute`), and fired when it holds.
   */
  readonly behaveCatch: (ctx: Ctx, occurrence: Occurrence, state: State) => Outcome;
  /** Propagation. */
  readonly arriveThrow: (
    ctx: Ctx, header: Header, payload: EventPayload, thrown: Throw, occurrence: Occurrence, state: State) => Outcome;
  /** Flow. */
  readonly arriveLink: (ctx: Ctx, header: Header, payload: EventPayload, occurrence: Occurrence, state: State) => Outcome;
  /** Scopes: the scope occurrence of a Scope element is idle. The last argument is its owning occurrence. */
  readonly completeScope: (
    ctx: Ctx, header: Header, payload: ScopePayload, scope: ScopeOccurrence, owner: Occurrence, state: State) => Outcome;
  /** Work: the root of a called process instance is idle; the header and payload are its Call Activity's. */
  readonly completeCall: (
    ctx: Ctx, header: Header, payload: ActivityPayload, root: ScopeOccurrence, owner: Occurrence, state: State) => Outcome;
  /** MultiInstance: the scope occurrence of a Multi-Instance body is idle. */
  readonly completeBody: (
    ctx: Ctx, header: Header, envelope: Envelope, loop: MultiInstance, occurrence: Occurrence, state: State) => Outcome;
  /** Work: complete an open User Task with the submitted values. */
  readonly completeUserTask: (
    ctx: Ctx, header: Header, payload: ActivityPayload, item: OpenItem, values: readonly Binding[], state: State) => Outcome;
  /** Work: change the open User Task `item`, whose detail is given, as the host's update says. */
  readonly updateUserTask: (ctx: Ctx, item: OpenItem, task: UserTaskDetail, update: UserTaskUpdate, state: State) => Outcome;
  /** Work: the outcome of an open effect. */
  readonly effectResult: (ctx: Ctx, item: OpenItem, outcome: EffectOutcome, state: State) => Outcome;
  /** Work: retry the open incident `item`, whose detail is given, for the generation the command names. */
  readonly retryIncident: (ctx: Ctx, item: OpenItem, incident: IncidentDetail, state: State) => Outcome;
  /**
   * Work: end the instance as cancelled, for an open incident whose generation and cancellability `command` checked, or for
   * the general cancellation `cancelInstance` admitted.
   */
  readonly cancelIncidentProcess: (ctx: Ctx, state: State) => Outcome;
  /**
   * Subscriptions: set the retries of the open job or Timer item, which a failed run lowers (`step/jobs.ts#jobFailure`)
   * and a retry of its incident raises (`step/inputs.ts`).
   */
  readonly setJobRetries: (ctx: Ctx, item: OpenItem, retries: number, failed: FailedRun | null, state: State) => Outcome;
  /** Work: a message or timer subscription an Activity opened itself (a Receive Task) fired. */
  readonly triggerActivity: (
    ctx: Ctx, header: Header, payload: ActivityPayload, item: OpenItem, fired: Fired, state: State) => Outcome;
  /** Subscriptions: any other message or timer subscription fired. */
  readonly trigger: (ctx: Ctx, item: OpenItem, fired: Fired, state: State) => Outcome;
  /**
   * Subscriptions: open, inside a begin (R-69 stage 2), the begun occurrence's boundaries or arms when asked and the Event
   * Sub-Process starts of the scope occurrence its entry opened, evaluating none.
   */
  readonly openBegun: (ctx: Ctx, host: Occurrence, boundaries: boolean, opened: ScopeOccurrenceId | null, state: State) => Outcome;
  /** Work: open the Timers an Activity's begin opens itself, the last of R-69's stage 2: a User Task's timeouts. */
  readonly openTimers: (ctx: Ctx, payload: ActivityPayload, occurrence: Occurrence, state: State) => Outcome;
  /**
   * Subscriptions: a begin's outer dispatch of the writes given, after its start listeners, to the open items it did not
   * open, then, unless a firing of that dispatch interrupts the begun occurrence, the first evaluation (R-69 stage 4b) of
   * the Conditionals `openBegun` opened; and whether a firing either queued interrupts the begun occurrence, whose
   * behaviour then does not run.
   */
  readonly evaluateBegun: (
    ctx: Ctx, host: Occurrence, boundaries: boolean, opened: ScopeOccurrenceId | null, writes: readonly WriteEvent[],
    state: State) => Result<readonly [State, boolean]>;
  /**
   * Subscriptions: the offer of a take's listener writes to the open items, and whether a firing it queued removes the
   * scope occurrence the flow lies in, whose target then does not begin.
   */
  readonly evaluateTaken: (ctx: Ctx, scope: ScopeOccurrenceId, writes: readonly WriteEvent[], state: State) => Result<readonly [State, boolean]>;
  /**
   * Subscriptions: the first evaluation of the Event Sub-Process starts of the instance root `at`, the root's or a called
   * root's, before its start Event begins (`step/begin.ts#openInstance`), offering no write: the start Event's begin offers
   * the instance's delayed writes (`step/begin.ts#offerDelayed`). The answer is whether a firing withdraws the instance's
   * work, so the start Event does not begin.
   */
  readonly evaluateRoot: (ctx: Ctx, at: ScopeOccurrenceId, state: State) => Result<readonly [State, boolean]>;
  /**
   * Subscriptions: open the root's Event Sub-Process starts, evaluating none, before a root start begins or stands as its
   * job (`step/begin.ts#openRootStart`); the instance-start unit evaluates them first (`evaluateRoot`, `step/begin.ts#openInstance`).
   */
  readonly openRoot: (ctx: Ctx, state: State) => Outcome;
  /** Propagation: `Signal.raise`. */
  readonly raise: (ctx: Ctx, raised: Raised, origin: Origin, state: State) => Result<readonly [State, boolean]>;
  /** Compensation: `Signal.compensate`. */
  readonly compensate: (
    ctx: Ctx,
    scope: ScopeOccurrenceId,
    activity: ElementId | null,
    trigger: OccurrenceName,
    leave: OccurrenceId | null,
    resume: Resume | null,
    state: State,
  ) => Outcome;
  /** Compensation: `Signal.compensationReady`. */
  readonly compensationReady: (ctx: Ctx, scope: ScopeOccurrenceId, trigger: OccurrenceName, ordinal: number, state: State) =>
    Outcome;
  // The completion pipeline, in the order `step.ts` runs it
  /** Subscriptions: disarm the items attached to the completing occurrence. */
  readonly leave: (ctx: Ctx, occurrence: Occurrence, state: State) => Outcome;
  /**
   * Flow: resolve a completion's outgoing flows when the profile evaluates its conditions before its output writes
   * (`ConditionOrder.beforeOutputs`); otherwise the leave is unchanged and `outflow` resolves it.
   */
  readonly select: (ctx: Ctx, occurrence: Occurrence, leave: Leave, state: State) => Result<Leave>;
  /**
   * Listeners: run a begun occurrence's start listeners (`leave` null) or a completing one's end listeners in order, each
   * asked of the host and its writes landing at once; a listener that throws a BPMN error queues its raise, carrying the
   * given writes an earlier raise left unoffered (a begin's `step/begin.ts#Proceeds.carried`) before the micro-step's own
   * (`raiseCarrying`), and ends the run. A site that declares none answers `Silent` and changes nothing.
   */
  readonly listen: (
    ctx: Ctx, occurrence: Occurrence, leave: Leave | null, carried: readonly WriteEvent[], state: State,
  ) => Result<readonly [State, Listened]>;
  /**
   * Listeners: run the take listeners of a flow whose token stands in the scope occurrence, left by the element
   * occurrence of the activation the token carries (`Token.flow`), as `listen` runs a site's.
   */
  readonly take: (ctx: Ctx, flow: FlowId, scope: ScopeOccurrenceId, source: FlowSource | null, state: State) => Result<readonly [State, Listened]>;
  /** Data: apply writes from a scope occurrence: a completion's, and `Signal.write`. */
  readonly writeOutputs: (ctx: Ctx, scope: ScopeOccurrenceId, writes: readonly Binding[], writer: Writer, state: State) => Outcome;
  /** Data: `Signal.remove`. */
  readonly removeVariables: (ctx: Ctx, scope: ScopeOccurrenceId, names: readonly string[], source: WriteSource, state: State) => Outcome;
  /** Compensation: retain the completed occurrence when its element has a handler. */
  readonly completed: (ctx: Ctx, occurrence: Occurrence, state: State) => Outcome;
  /** Flow: leave through flows. */
  readonly outflow: (ctx: Ctx, occurrence: Occurrence, leave: Leave, state: State) => Outcome;
  /**
   * Flow: `element` stands its `asyncBefore` as a job in the scope occurrence instead of beginning: a token taken on
   * `incoming` reached it (`elementJobBefore`), or no flow did, as for a start Event (`programStandingStart`).
   */
  readonly standBefore: (ctx: Ctx, element: ElementId, incoming: FlowId | null, scope: ScopeOccurrenceId, state: State) => Outcome;
  /** MultiInstance: one instance of the body occurrence completed, ending as `InstanceCompletion` tells. */
  readonly instanceCompleted: (ctx: Ctx, body: OccurrenceId, occurrence: Occurrence, writes: readonly Binding[], completion: InstanceCompletion, state: State) => Outcome;
  /** MultiInstance: one instance of the body occurrence left without completing, raised away from a body that stays. */
  readonly instanceEnded: (ctx: Ctx, body: OccurrenceId, occurrence: Occurrence, state: State) => Outcome;
  /** Compensation: a compensation handler's occurrence completed. */
  readonly handlerCompleted: (ctx: Ctx, occurrence: Occurrence, state: State) => Outcome;
  /** Compensation: a compensation handler's occurrence left without completing, raised by an event. */
  readonly handlerEnded: (ctx: Ctx, occurrence: Occurrence, state: State) => Outcome;
  // Notifications
  /** A generic cancellation removed the occurrence; a feature that must react has this one place. */
  readonly cancelled: (ctx: Ctx, occurrence: Occurrence, state: State) => Outcome;
  /**
   * Listeners: run the start listeners (`Start`) or end listeners (`End`, `CancelledEnd`) of the process whose instance has
   * the root `at`, the root's or a called root's, in order at that root, each asked of the host and its writes landing from the root; a raise rolls the input back, as CIB
   * handles no BPMN error from a process listener (`AbstractPvmEventAtomicOperation.java:43,62`).
   */
  readonly processListen: (ctx: Ctx, event: ListenerEvent, at: ScopeOccurrenceId, state: State) => Outcome;
  /** Subscriptions: variables were written (PC-CONDITION-01). */
  readonly written: (ctx: Ctx, writes: readonly WriteEvent[], state: State) => Outcome;
  // Queries and the evaluator
  /** The evaluator, given the running input's issuer (`Ctx.issuer`), which `step.ts` fixes for the input's closure as `Ctx.evaluate`. */
  readonly evaluate: (issuer: Issuer | null, context: EvalContext, expression: Expression) => Evaluation;
  /** `Ctx.construct`, given the issuer as `evaluate` is: a structured value's leaves are expressions, which read the authenticated user. */
  readonly construct: (issuer: Issuer | null, context: EvalContext, nodes: readonly ParameterNode[]) => Evaluation;
  /** Subscriptions: `Ctx.catches`. */
  readonly catches: (raised: Raised, trigger: Trigger) => Catch | null;
  /** Flow: whether a Gateway's begin opens its arms (an Event-Based Gateway's, R-69's stage 2). */
  readonly opensArms: (ctx: Ctx, header: Header, payload: GatewayPayload, occurrence: Occurrence) => boolean;
  /** Scopes: `Ctx.eventStart`. */
  readonly eventStart: (payload: ScopePayload) => readonly [Subscription, boolean] | null;
  /**
   * Subscriptions: whether `element`, a public element identity, opens a Conditional item (a catch, an Event-Based
   * Gateway arm, a boundary or an Event Sub-Process start, interrupting or not), so `step.ts` rejects a ranking that
   * names anything else before the transition.
   */
  readonly competes: (ctx: Ctx, element: ElementId) => boolean;
  /**
   * Subscriptions: the root start Events a start input's trigger fires, in document order; `chooseStart` picks the one
   * the input starts. `population.ts` asks it too, to start every fired start.
   */
  readonly startsFired: (ctx: Ctx, input: StartInput) => Result<readonly ElementId[]>;
  /**
   * Correlation: whether a publication on the channel with these criteria reaches the open item, read in the current
   * state: a Message subscription, or a Receive Task's own wait under `MessageCorrelation.ApiCriteria`; `false` for any
   * other item. `population.ts` asks it to find a publication's receivers.
   */
  readonly correlates: (
    ctx: Ctx, item: OpenItem, channel: MessageChannel, correlation: readonly CorrelationMatch[], state: State) => Result<boolean>;
  /** Subscriptions: the open item a `deliver` input fires, with its firing, or the delivery's refusal; `step.ts` fires it. */
  readonly delivered: (ctx: Ctx, data: DeliveryInput, state: State) => Result<readonly [OpenItem, Fired]>;
}

/**
 * Lean's `Hooks.marking`: `hooks` whose writer is `mark`ed for each list of writes, which Step's pipeline hands it as
 * before: how the runner's `transientWrites` fixture sets a variable for its transaction alone, since no input's marks reach
 * the writer (R-41).
 */
export function markingHooks(hooks: Hooks, mark: (writes: readonly Binding[], writer: Writer) => Writer): Hooks {
  // guard-exception(17): the hook the pipeline calls, wrapped beside its declaration.
  return { ...hooks, writeOutputs: (ctx, scope, writes, writer, state) => hooks.writeOutputs(ctx, scope, writes, mark(writes, writer), state) };
}

export const defaultHooks: Hooks = {
  arriveStart: () => refuse("start"),
  startValues: () => semanticFailure(SemanticCause.Invariant, "startValues"),
  enterActivity: () => semanticFailure(SemanticCause.Invariant, "activity"),
  behaveActivity: () => refuse("activity"),
  enterBody: () => semanticFailure(SemanticCause.Invariant, "multiInstance"),
  behaveBody: () => refuse("multiInstance"),
  enterSubProcess: () => semanticFailure(SemanticCause.Invariant, "scope"),
  behaveSubProcess: () => refuse("scope"),
  arriveGateway: () => refuse("gateway"),
  enterEvent: () => refuse("event"),
  openCatch: () => refuse("catchEvent"),
  behaveCatch: () => refuse("catchEvent"),
  arriveThrow: () => refuse("throwEvent"),
  arriveLink: () => refuse("linkEvent"),
  completeScope: () => refuse("completeScope"),
  completeCall: () => refuse("completeCall"),
  completeBody: () => refuse("completeBody"),
  completeUserTask: () => refuse("completeUserTask"),
  updateUserTask: () => refuse("updateUserTask"),
  effectResult: () => refuse("effectResult"),
  retryIncident: () => refuse("retryIncident"),
  cancelIncidentProcess: () => refuse("cancelIncidentProcess"),
  setJobRetries: () => refuse("setJobRetries"),
  triggerActivity: () => refuse("triggerActivity"),
  trigger: () => refuse("trigger"),
  openBegun: () => refuse("openBegun"),
  openTimers: () => refuse("openTimers"),
  evaluateBegun: () => semanticFailure(SemanticCause.Invariant, "evaluateBegun"),
  evaluateTaken: () => semanticFailure(SemanticCause.Invariant, "evaluateTaken"),
  evaluateRoot: () => semanticFailure(SemanticCause.Invariant, "evaluateRoot"),
  openRoot: () => refuse("openRoot"),
  raise: () => semanticFailure(SemanticCause.Invariant, "raise"),
  compensate: () => refuse("compensate"),
  compensationReady: () => refuse("compensationReady"),
  leave: () => refuse("leave"),
  select: () => semanticFailure(SemanticCause.Invariant, "select"), // a registry without the hook
  listen: () => semanticFailure(SemanticCause.Invariant, "listen"),
  take: () => semanticFailure(SemanticCause.Invariant, "take"),
  writeOutputs: () => refuse("writeOutputs"),
  removeVariables: () => refuse("removeVariables"),
  completed: () => refuse("completed"),
  outflow: () => refuse("outflow"),
  standBefore: () => refuse("standBefore"),
  instanceCompleted: () => refuse("instanceCompleted"),
  instanceEnded: () => refuse("instanceEnded"),
  handlerCompleted: () => refuse("handlerCompleted"),
  handlerEnded: () => refuse("handlerEnded"),
  cancelled: (_ctx, _occurrence, state) => committed(state),
  processListen: (_ctx, _event, _at, state) => committed(state),
  written: (_ctx, _writes, state) => committed(state),
  evaluate: () => ({ tag: EvaluationTag.Failure, code: "no-evaluator" }),
  // a registry that builds no structured value answers this for a source admission admitted.
  construct: () => ({ tag: EvaluationTag.Unsupported, code: "mapping.structuredParameter" }),
  catches: () => null,
  opensArms: () => false,
  eventStart: () => null,
  competes: () => false,
  startsFired: () => committed([]),
  correlates: () => semanticFailure(SemanticCause.Invariant, "correlates"), // a registry without the hook
  delivered: () => semanticFailure(SemanticCause.Invariant, "delivered"), // a registry without the hook
};
