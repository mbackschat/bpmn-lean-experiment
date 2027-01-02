/**
 * Open-wait details, transcribed from `Kernel/State/Wait.lean`: what an open item publishes besides its identity,
 * one typed detail per `OpenKind`, and `WaitView`, the uniform reading of an open wait. Part of `state.ts`, which
 * re-exports it.
 */
import { assertNever, type ElementId, type FlowId, JobDefinitionKind, type QName, type TimerRecurrence, type Value } from "../il/types.js";
import { successor } from "../il/timer.js";

export type Binding = readonly [string, Value];

/**
 * What an open User Task publishes besides its identity. Metadata is published only when the task carries candidate
 * groups; form fields are `(key, type)` pairs. `description` is CIB's task description, which only a profile publishing
 * it fills (`TaskDescription.Published`, CIB-EXT-0050), and a task without one publishes no `description` member.
 * `owner`, `delegation` and `locals`, the task's own variables, only a host's update sets (`feature/work.ts`
 * `updateUserTask`), and each is published only when set; the locals end with the item, as CIB deletes a task's variables
 * with the task (`TaskManager.java:88-90`).
 */
export interface UserTaskDetail {
  readonly name: string | null;
  readonly assignee: string | null;
  readonly candidateUsers: readonly string[];
  readonly candidateGroups: readonly string[];
  readonly formKey: string | null;
  readonly formFields: readonly (readonly [string, string])[];
  readonly dueDate: string | null;
  readonly followUpDate: string | null;
  readonly priority: number | null;
  readonly inputs: readonly Binding[];
  readonly description: string | null;
  readonly owner: string | null;
  readonly delegation: Delegation | null;
  readonly locals: readonly Binding[];
}

/** Lean's `Delegation`: a task's delegation as CIB records it (`DelegationState`, CIB-EXT-0065). */
export enum Delegation {
  Pending = "pending",
  Resolved = "resolved",
}

/**
 * A Message address: the Message's identifier and, when the model routes it through an Operation, that Operation.
 * `messageId = null` is an unspecified Message.
 */
export interface MessageChannel {
  readonly messageId: string | null;
  readonly interfaceRef: string | null;
  readonly operationRef: string | null;
}

/** Lean's derived `DecidableEq MessageChannel`. */
export function messageChannelEquals(left: MessageChannel, right: MessageChannel): boolean {
  return left.messageId === right.messageId && left.interfaceRef === right.interfaceRef &&
    left.operationRef === right.operationRef;
}

/** `Option MessageChannel` equality. */
export function optionalChannelEquals(left: MessageChannel | null, right: MessageChannel | null): boolean {
  return left === null || right === null ? left === right : messageChannelEquals(left, right);
}

/**
 * `payload`: the delivery carries a payload the wait writes. `criteria` are the correlation keys a delivery must match:
 * such a wait is published as a definition-scoped correlated publication, never as a directly addressed delivery.
 */
export interface MessageWaitDetail {
  readonly channel: MessageChannel;
  readonly payload: boolean;
  readonly criteria: readonly string[];
  /**
   * The Message name the subscription resolved when it opened, under `MessageNames.addresses` (CIB-LIM-0022), which an
   * engine-wide publication addresses; `null` otherwise.
   */
  readonly name: string | null;
}

/**
 * A Signal address: the Signal's QName under `SignalNames.identifier` (BPMN 2.0.2 Table 10.100), its evaluated name
 * under `SignalNames.addresses`.
 */
export enum SignalAddressTag { Qualified = "qualified", Named = "named" }

export type SignalAddress =
  | { readonly tag: SignalAddressTag.Qualified; readonly ref: QName }
  | { readonly tag: SignalAddressTag.Named; readonly name: string };

/**
 * The one match of a Signal delivery, intent or start trigger against a subscription: an equal address of the same
 * kind, so a name never reaches a QName subscription or the reverse. Lean derives it (`DecidableEq SignalAddress`).
 */
export function signalAddressMatches(delivered: SignalAddress, subscribed: SignalAddress): boolean {
  switch (delivered.tag) {
    case SignalAddressTag.Qualified:
      return subscribed.tag === SignalAddressTag.Qualified && delivered.ref.namespace === subscribed.ref.namespace &&
        delivered.ref.localName === subscribed.ref.localName;
    case SignalAddressTag.Named:
      return subscribed.tag === SignalAddressTag.Named && delivered.name === subscribed.name;
  }
  return assertNever(delivered);
}

export interface SignalWaitDetail { readonly address: SignalAddress; readonly payload: boolean; }

/** `lastValue` is the most recent evaluation under `conditionalRetrigger.edge`; `null` under `eachWrite`, where every passing write is its own fact (PC-CONDITION-01). */
export interface ConditionalWaitDetail {
  readonly variableName: string | null;
  readonly variableEvents: readonly string[];
  readonly lastValue: boolean | null;
}

/**
 * Lean's `JobFailure`: what a failed run left on its job or Timer: the activity that failed, CIB's failed activity of the job
 * (`locate` in `step/jobs.ts`), the item's own element when the firing itself failed; the failure's stable code, in place
 * of CIB's exception message; and the logical time of the run. CIB keeps the message on the job, also while retries are left, and freezes it
 * on the `failedJob` incident it opens at none (`JobEntity.java:381-383`); both read it here, since nothing but a failed
 * run changes it. Stored and unpublished (CIB-LIM-0131).
 */
export interface JobFailure { readonly activity: ElementId; readonly code: string; readonly atMs: number; }

/**
 * Lean's `FailedRun`: a failed run as it lowers a job's or a Timer's retries (`step/jobs.ts#jobFailure`): the time its
 * retry cycle moved the next run to, `null` without a cycle, and its failure.
 */
export interface FailedRun { readonly dueMs: number | null; readonly failure: JobFailure; }

/**
 * A Timer, which CIB fires in a job of its own (`TimerEntity` is a `JobEntity`), so a firing that fails fails that job
 * (`step/jobs.ts#jobRun`): `retries` the executions left once one failed (`null` before the first failure, CIB's default
 * of three then counting down, `setJobRetries` in `feature/subscriptions.ts`), `failures` its incidents, `suspension`
 * whether its job is suspended, absent when active, as a job's (`suspensionOf`), and `cancellable` fixed when its incident
 * opens, as a job's (`JobDetail`). A failed Timer stays this item, at its deadline,
 * and its incident is read from it (`timerIncidentOpen`). A cycle's next occurrence is armed once per Timer
 * (`timerFollowUp`): by its first failure, or else by its firing.
 */
export interface TimerDetail {
  readonly deadlineMs: number;
  readonly recurrence: TimerRecurrence | null;
  readonly retries: number | null;
  readonly failures: number;
  readonly suspension?: StoredSuspension;
  /**
   * The priority CIB evaluates when it creates the job (`DefaultJobPriorityProvider.java:38-46`), the decimal text of a
   * Java `long`, absent until admission admits a priority (`job.priority`, S15).
   */
  readonly priority?: string;
  readonly cancellable: boolean;
  /** The last failed run's failure, absent before the first. */
  readonly lastFailure?: JobFailure;
}

/** Lean's `TimerDetail.incidentOpen`: a failed Timer's incident is open while it has no retries left, as a job's is. */
export function timerIncidentOpen(timer: TimerDetail): boolean {
  return timer.retries === 0;
}

/**
 * Lean's `TimerDetail.followUp`: a cycle Timer's next occurrence (`il/timer.ts#successor`: one period, or the next Cron match, after
 * the deadline it fired at, never after the firing's own time), `null` once its count is spent or for a Timer that
 * failed before, whose first failure armed it already, as CIB arms the next cycle's job when a cycle's job first fails
 * (`RepeatingFailedJobListener.java:57-70`) and marks the failed one so its later run arms none
 * (`TimerEntity.java:85-86`). The next occurrence keeps the Timer's priority and suspension, as CIB copies the job it
 * follows (`TimerEntity.java:64-80`) and evaluates no priority again.
 */
export function timerFollowUp(timer: TimerDetail): TimerDetail | null {
  const recurrence = timer.recurrence;
  if (timer.retries !== null || recurrence === null) return null;
  const followed = successor(timer.deadlineMs, recurrence);
  return followed === null ? null : {
    deadlineMs: followed[0], recurrence: { ...recurrence, remaining: followed[1].remaining }, retries: null, failures: 0,
    ...(timer.suspension === undefined ? {} : { suspension: timer.suspension }),
    ...(timer.priority === undefined ? {} : { priority: timer.priority }),
    cancellable: false,
  };
}

/** What a Send Task's or throwing Message's effect addresses (PC-AUTO-04, PC-MESSAGE-09). */
export interface SendDescriptor { readonly recipient: string | null; readonly correlation: readonly Binding[]; }

/**
 * The user a CIB call is authenticated as (`IdentityService#setAuthentication`): its user and, when the caller states
 * them, its groups, where `null` and `[]` differ as CIB's null and empty lists do (`CommandContextFunctions.java:31-46`).
 * An input carries one as `issuer`, `null` for an unauthenticated call; `step.ts` rejects one it does not admit
 * (`admitHeadThen`).
 */
export interface Issuer {
  readonly userId: string;
  readonly groupIds: readonly string[] | null;
}

/**
 * `failures` counts the incidents this effect occurrence has had; a retry reopens it with the same activation. `issuer`
 * is the issuer of the unit that opened it (`ctxRecordedIssuer`), as CIB runs a synchronous delegate and its
 * continuation in the command that reached it (CIB-OP-0002), while the kernel commits at the effect; nothing reads it.
 * `retries` is the runs of the effect's job left once one failed, as CIB counts a job's retries, `null` before the first
 * failure, when the job has the profile's `defaultJobRetries` or its retry cycle's (`effectResult` in `feature/work.ts`), and `dueMs`
 * the time its next run is due once a retry cycle moved it (`failedRun`): the host starts that run no earlier, and a
 * result before it is refused (`deliverEffectResult` in `step/inputs.ts`). `suspension` is whether its job or external task is suspended, as CIB keeps a suspension state on both
 * (`JobEntity`, `ExternalTaskEntity`), absent when active (`suspensionOf`).
 */
export interface EffectDetail {
  readonly protocol: string;
  readonly operation: string;
  readonly arguments: readonly Binding[];
  readonly failures: number;
  readonly send: SendDescriptor | null;
  readonly issuer: Issuer | null;
  readonly retries: number | null;
  readonly dueMs: number | null;
  readonly suspension?: StoredSuspension;
  /**
   * The priority CIB evaluates when it creates the job (`DefaultJobPriorityProvider.java:38-46`), the decimal text of a
   * Java `long`, absent until admission admits a priority (`job.priority`, S15).
   */
  readonly priority?: string;
  /**
   * The message of the external task worker's last failure report, cut as CIB cuts it (`cutCause`), which a later report
   * replaces and an Error definition's match raises with (`ExternalTaskEntity.java:305-309`, R-N3 E3), absent for none.
   */
  readonly errorMessage?: string;
}

/**
 * Whether a process instance or a job is suspended: CIB excludes a suspended execution from Signal broadcast and Message
 * correlation and acquires no suspended job (`EventSubscription.xml:144,155,170`, `DefaultCorrelationHandler.java:131`),
 * so a population fan-out reads it. Every instance and job is `Active` until the owner scopes suspension's behaviour
 * (O-S-2, recommended for P2); the shape is here so that scope changes no state shape.
 */
export enum SuspensionState {
  Active = "active",
  Suspended = "suspended",
}

/**
 * The `suspension` member a state record stores: Lean's field is required, but here `Active` is the absent member, because
 * the Temporal host stores committed state whole and an always-present member costs every record its bytes. Read it only
 * through `suspensionOf`.
 */
export type StoredSuspension = Exclude<SuspensionState, SuspensionState.Active>;

/** A record's suspension: absent is `Active`. */
export function suspensionOf(record: { readonly suspension?: StoredSuspension }): SuspensionState {
  return record.suspension ?? SuspensionState.Active;
}

/** Which side of its element a job stands on (Lean's `JobPhase`). */
export enum JobPhaseTag {
  Before = "before", After = "after", Finish = "finish", Staged = "staged", Counted = "counted", Handler = "handler",
  Delivery = "delivery",
}

/**
 * Lean's `JobPhase`: `Before` stands in place of an element's begin, which its job input makes afresh, arriving by
 * `incoming`, the flow whose arrival opened it, or by none, as a root start's does (`programStandingStart`); `After` stands
 * once the element's occurrence completed, and its job input moves a fresh token on `flow`, one job per flow the
 * completion left by (CIB-EXT-0027); `Finish` stands once the occurrence of an element with no outgoing flow completed,
 * and its job input ends the path there, as CIB's `asyncAfter` defers `ACTIVITY_END`
 * (`PvmAtomicOperationActivityEnd.java:41-43`); `Staged` is a Multi-Instance instance's `asyncBefore` job (R-01), on the
 * instance's own reservation on its element's counter, staged at the instance's generation in item order
 * (`openInstanceJob`), whose run begins that reservation and resumes by no flow; `Counted` is a Multi-Instance
 * instance's `asyncAfter` job (R-04), on an anchor reservation on its element's job counter in the instance's scope
 * occurrence, continuing into the body, opened once the instance completed (`openInstanceAfterJob`), whose run completes
 * the anchor by no flow, whose continuation counts the instance (`instanceCompleted` in `feature/multi-instance.ts`);
 * `Handler` is a Compensation Event Sub-Process's `asyncBefore` job (R-07), on an anchor reservation on the handler's job
 * counter in the handler's context, whose key is the handler's child key of the run's scope occurrence
 * (`openHandlerJob`), whose run completes the anchor by no flow and begins the handler afresh there, continuing into the
 * run its context's key names. CIB stands it on the compensating execution before it creates the Event Sub-Process's
 * scope (`CompensationEventHandler.java:70-71`, `PvmAtomicOperationActivityStartCreateScope.java:30`); `Delivery` is a
 * Signal delivery job (R-35) at the `Delivery` site of its catch or Event-Based Gateway, on an anchor reservation on the
 * catch's job counter, whose run completes the anchor by no flow and fires the Signal item it delivers to with no
 * variables (`fireDelivery`), as CIB's `ProcessEventJobHandler` calls `eventReceived(null, false)`
 * (`ProcessEventJobHandler.java:36-46`).
 * Identifying data only: none carries a request or a continuation.
 */
export type JobPhase =
  | { readonly tag: JobPhaseTag.Before; readonly incoming: FlowId | null }
  | { readonly tag: JobPhaseTag.After; readonly flow: FlowId }
  | { readonly tag: JobPhaseTag.Finish }
  | { readonly tag: JobPhaseTag.Staged }
  | { readonly tag: JobPhaseTag.Counted }
  | { readonly tag: JobPhaseTag.Handler }
  | { readonly tag: JobPhaseTag.Delivery };

/** Lean's `JobPhaseView`: what a job's phase says to publication, the retry cycle and the committed flow. */
export interface JobPhaseView {
  /** The side of its element the job stands on, by the name publication gives it (`jobFields` in `run.ts`). */
  readonly side: string;
  /** The flow the job's token is committed to, which its element's completion chose. */
  readonly flow: FlowId | null;
  /**
   * Whether the job stands for a Multi-Instance instance, not its body, though its anchor numbers on the job counter
   * (`retryCycleOf` in `hooks.ts`).
   */
  readonly countsInstance: boolean;
  /**
   * The kind of the job definition the job is created under, and whether it is a looping element's instance definition,
   * CIB's inner activity's (`BpmnParse.java:2412-2426`), not its body's or a plain element's: the phase-to-kind mapping
   * `jobDefinitions` in `host.ts` publishes (R-31). `null` for a Signal delivery job, whose `event` job definition the
   * kernel does not publish.
   */
  readonly definition: readonly [JobDefinitionKind, boolean] | null;
  /**
   * Whether the job's run begins its element afresh where the job stood (`fireJob`, `fireInstance` in
   * `feature/subscriptions.ts`), not completing an anchor that left already: where an admission walk of the run's closure
   * lands (`jobLanding` in `admission-registry.ts`).
   */
  readonly beginsAfresh: boolean;
}

/** Lean's `JobPhase.view`. */
export function jobPhaseView(phase: JobPhase): JobPhaseView {
  switch (phase.tag) {
    case JobPhaseTag.Before:
      return { side: "before", flow: null, countsInstance: false, definition: [JobDefinitionKind.AsyncBefore, false], beginsAfresh: true };
    case JobPhaseTag.After:
      return { side: "after", flow: phase.flow, countsInstance: false, definition: [JobDefinitionKind.AsyncAfter, false], beginsAfresh: false };
    case JobPhaseTag.Finish:
      return { side: "finish", flow: null, countsInstance: false, definition: [JobDefinitionKind.AsyncAfter, false], beginsAfresh: false };
    case JobPhaseTag.Staged:
      return { side: "instance", flow: null, countsInstance: false, definition: [JobDefinitionKind.AsyncBefore, true], beginsAfresh: true };
    case JobPhaseTag.Counted:
      return { side: "instanceAfter", flow: null, countsInstance: true, definition: [JobDefinitionKind.AsyncAfter, true], beginsAfresh: false };
    case JobPhaseTag.Handler:
      return { side: "before", flow: null, countsInstance: false, definition: [JobDefinitionKind.AsyncBefore, false], beginsAfresh: true };
    case JobPhaseTag.Delivery:
      return { side: "delivery", flow: null, countsInstance: false, definition: null, beginsAfresh: false };
  }
  return assertNever(phase);
}

/**
 * Lean's `JobPhase.mapFlows`: the phase with each flow it names replaced by `f`'s, as publication names a flow as its
 * author wrote it (`publicJob` in `host.ts`).
 */
export function jobPhaseMapFlows(f: (flow: FlowId) => FlowId, phase: JobPhase): JobPhase {
  switch (phase.tag) {
    case JobPhaseTag.Before: return { tag: JobPhaseTag.Before, incoming: phase.incoming === null ? null : f(phase.incoming) };
    case JobPhaseTag.After: return { tag: JobPhaseTag.After, flow: f(phase.flow) };
    case JobPhaseTag.Finish: return phase;
    case JobPhaseTag.Staged: return phase;
    case JobPhaseTag.Counted: return phase;
    case JobPhaseTag.Handler: return phase;
    case JobPhaseTag.Delivery: return phase;
  }
  return assertNever(phase);
}

/**
 * The job of an asynchronous continuation no effect stands for, which the kernel runs as an input of its own (AD8): an
 * open item on its element's job counter (`ActivationRole.Job`) standing at `phase`, due at `dueMs`, with `retries` the
 * executions left once one failed (`null` before the first failure, CIB's default of three then counting down,
 * `setJobRetries` in `feature/subscriptions.ts`), `failures` its incidents and `suspension` whether it is suspended
 * (`suspensionOf`).
 *
 * A failed job stays this item: its incident is read from it (`jobIncidentOpen`), never an incident item, so the item
 * keeps waiting for its trigger on its unbegun anchor. `cancellable` is fixed when its incident opens, as an effect
 * incident's is (`IncidentDetail.cancellable`). `incidentHeld` is CIB's failed job whose retries an operator raised by job
 * definition, which leaves its incident open (`setJobRetriesByJobDefinitionId`, `SetJobRetriesCmd` updates only the jobs'
 * retries); `step/inputs.ts` admits no such command, so it is never set.
 */
export interface JobDetail {
  readonly phase: JobPhase;
  readonly dueMs: number;
  readonly retries: number | null;
  readonly failures: number;
  readonly suspension?: StoredSuspension;
  /**
   * The priority CIB evaluates when it creates the job (`DefaultJobPriorityProvider.java:38-46`), the decimal text of a
   * Java `long`, absent until admission admits a priority (`job.priority`, S15).
   */
  readonly priority?: string;
  readonly cancellable: boolean;
  readonly incidentHeld: boolean;
  /** The last failed run's failure, absent before the first. */
  readonly lastFailure?: JobFailure;
}

/**
 * Lean's `JobDetail.incidentOpen`: whether a job's incident is open (owner decision 2026-12-09, K2 option d): CIB opens a
 * failed job's incident when its retries reach zero and resolves it when they rise above zero (`JobEntity.java:319-329`),
 * and an operator's raise by job definition holds it open (`incidentHeld`). The one reading of a job's incident.
 */
export function jobIncidentOpen(job: JobDetail): boolean {
  return job.retries === 0 || job.incidentHeld;
}

/**
 * What an incident item's failure belongs to: an effect. A failed job is no incident item but the job's own item, an
 * asynchronous continuation's (`jobIncidentOpen`) or a Timer's (`timerIncidentOpen`).
 */
export enum IncidentSubjectTag {
  Effect = "effect",
}

export type IncidentSubject = { readonly tag: IncidentSubjectTag.Effect; readonly detail: EffectDetail };

/**
 * `cancellable` publishes the `cancelIncidentProcess` interaction beside `retryIncident`. `cause` is the failure's message
 * as its host reported it (`EffectOutcome` technical failure), CIB's incident message, published as the incident's
 * `cause` (`incidentFields` in `run.ts`) and cut to CIB's length by `cutCause` in `hooks.ts`.
 */
export interface IncidentDetail {
  readonly subject: IncidentSubject;
  readonly generation: number;
  readonly cancellable: boolean;
  readonly cause: string | null;
}

/**
 * Guarded type: only `openKindView` and the codec match on it. Each kind carries the typed detail its public
 * observation needs, filled by the feature that opens the item.
 */
export enum OpenKindTag {
  UserTask = "userTask",
  Message = "message",
  Signal = "signal",
  Conditional = "conditional",
  Timer = "timer",
  Effect = "effect",
  Incident = "incident",
  Job = "job",
}

export type OpenKind =
  | { readonly tag: OpenKindTag.UserTask; readonly detail: UserTaskDetail }
  | { readonly tag: OpenKindTag.Message; readonly detail: MessageWaitDetail }
  | { readonly tag: OpenKindTag.Signal; readonly detail: SignalWaitDetail }
  | { readonly tag: OpenKindTag.Conditional; readonly detail: ConditionalWaitDetail }
  | { readonly tag: OpenKindTag.Timer; readonly detail: TimerDetail }
  | { readonly tag: OpenKindTag.Effect; readonly detail: EffectDetail }
  | { readonly tag: OpenKindTag.Incident; readonly detail: IncidentDetail }
  | { readonly tag: OpenKindTag.Job; readonly detail: JobDetail };

/** Guarded type: `step.ts` owns matching on it. The inputs a host can submit, one per `Input` constructor. */
export enum InputTag {
  Start = "start",
  Command = "command",
  Deliver = "deliver",
  TimerFire = "timerFire",
  EffectResult = "effectResult",
  CancelInstance = "cancelInstance",
}

/** An input that a caller closes a wait with. */
export type CallerInput = InputTag.Command | InputTag.Deliver;

/**
 * The run a host owes a Timer or a job: when it is due, and which attempt it is, the incidents the work has had and the
 * runs left once one failed.
 */
export interface Firing {
  readonly dueMs: number;
  readonly failures: number;
  readonly retries: number | null;
}

function owedTimerFiring(timer: TimerDetail): Firing {
  return { dueMs: timer.deadlineMs, failures: timer.failures, retries: timer.retries };
}

function owedJobFiring(job: JobDetail): Firing {
  return { dueMs: job.dueMs, failures: job.failures, retries: job.retries };
}

export enum ClosingTag {
  Write = "write",
  Caller = "caller",
  Timer = "timer",
  Job = "job",
  Effect = "effect",
}

/**
 * Guarded type: how an open wait ends, and for a wait its host ends, which attempt is owed and when. The one source a host
 * arms, starts, holds and releases work by, so a Timer or a job whose incident is open, which a command closes, names no
 * run at all (R3). It keeps the run and not the whole detail of a Timer or job, since a view's detail changes where the run
 * does not: publication renames a job's flow (`publicJob`) and a suspended definition suspends a new Timer
 * (`openKindCreated`).
 */
export type Closing =
  /** A variable write closes it. */
  | { readonly tag: ClosingTag.Write }
  | { readonly tag: ClosingTag.Caller; readonly input: CallerInput }
  | { readonly tag: ClosingTag.Timer; readonly firing: Firing }
  | { readonly tag: ClosingTag.Job; readonly firing: Firing }
  | { readonly tag: ClosingTag.Effect; readonly detail: EffectDetail };

/** The input that closes a wait, `null` for one a variable write closes. */
export function closingInput(closing: Closing): InputTag | null {
  switch (closing.tag) {
    case ClosingTag.Write: return null;
    case ClosingTag.Caller: return closing.input;
    case ClosingTag.Timer:
    case ClosingTag.Job: return InputTag.TimerFire;
    case ClosingTag.Effect: return InputTag.EffectResult;
  }
  return assertNever(closing);
}

/** The deadline of a Timer its host fires, `null` for a job, whose due time publication would take for a Timer's. */
export function closingDeadlineMs(closing: Closing): number | null {
  switch (closing.tag) {
    case ClosingTag.Timer: return closing.firing.dueMs;
    case ClosingTag.Write:
    case ClosingTag.Caller:
    case ClosingTag.Job:
    case ClosingTag.Effect: return null;
  }
  return assertNever(closing);
}

/**
 * One open wait, read uniformly: how it ends, how publication names it, and its typed detail. No consumer matches
 * `OpenKind`; each reads the field it is about.
 */
export interface WaitView {
  readonly closing: Closing;
  readonly published: readonly [string, number] | null;
  readonly recurrence: TimerRecurrence | null;
  readonly channel: MessageChannel | null;
  readonly payload: boolean;
  readonly criteria: readonly string[];
  readonly name: string | null;
  readonly signal: SignalWaitDetail | null;
  readonly conditional: ConditionalWaitDetail | null;
  readonly userTask: UserTaskDetail | null;
  readonly effect: EffectDetail | null;
  readonly incident: IncidentDetail | null;
  readonly job: JobDetail | null;
  readonly timer: TimerDetail | null;
}

/** What a kind that does not say otherwise has; how it ends, each kind says. */
const emptyView: Omit<WaitView, "closing"> = {
  published: null,
  recurrence: null,
  channel: null,
  payload: false,
  criteria: [],
  name: null,
  signal: null,
  conditional: null,
  userTask: null,
  effect: null,
  incident: null,
  job: null,
  timer: null,
};

const byCommand: Closing = { tag: ClosingTag.Caller, input: InputTag.Command };
const byDelivery: Closing = { tag: ClosingTag.Caller, input: InputTag.Deliver };

export function openKindView(kind: OpenKind): WaitView {
  switch (kind.tag) {
    case OpenKindTag.UserTask:
      return { ...emptyView, closing: byCommand, published: ["userTask", 0], userTask: kind.detail };
    case OpenKindTag.Message:
      return {
        ...emptyView,
        closing: byDelivery,
        published: ["message", 1],
        channel: kind.detail.channel,
        payload: kind.detail.payload,
        criteria: kind.detail.criteria,
        name: kind.detail.name,
      };
    case OpenKindTag.Signal:
      return { ...emptyView, closing: byDelivery, signal: kind.detail, payload: kind.detail.payload };
    case OpenKindTag.Conditional: return { ...emptyView, closing: { tag: ClosingTag.Write }, conditional: kind.detail };
    // A Timer whose incident is open publishes as a job's does, and no due time, so nothing fires it (R3).
    case OpenKindTag.Timer:
      return timerIncidentOpen(kind.detail)
        ? { ...emptyView, closing: byCommand, published: ["incident", 4], timer: kind.detail }
        : {
          ...emptyView,
          closing: { tag: ClosingTag.Timer, firing: owedTimerFiring(kind.detail) },
          published: ["timer", 2],
          recurrence: kind.detail.recurrence,
          timer: kind.detail,
        };
    case OpenKindTag.Effect:
      return { ...emptyView, closing: { tag: ClosingTag.Effect, detail: kind.detail }, published: ["effect", 3], effect: kind.detail };
    case OpenKindTag.Incident:
      return { ...emptyView, closing: byCommand, published: ["incident", 4], incident: kind.detail };
    // A job's due time is its arrival's or a later one a retry cycle set. A job whose incident is open publishes as an
    // incident, closed by an incident command, at an incident's place (R4), and no firing, as CIB acquires no job without
    // retries (R3).
    case OpenKindTag.Job:
      return jobIncidentOpen(kind.detail)
        ? { ...emptyView, closing: byCommand, published: ["incident", 4], job: kind.detail }
        : { ...emptyView, closing: { tag: ClosingTag.Job, firing: owedJobFiring(kind.detail) }, published: ["job", 5], job: kind.detail };
  }
  return assertNever(kind);
}

/**
 * Lean's `WaitView.jobSuspension?`: the suspension state of the job a wait stands for, `null` for a wait no job stands
 * for: an asynchronous continuation's, a Timer's, an effect's, or the failed effect's an incident item holds, since CIB
 * suspends a job and an external task alike (`JobEntity`, `ExternalTaskEntity`). The one reading of a job's suspension;
 * the suspension commands address a job through it.
 */
export function jobSuspension(view: WaitView): SuspensionState | null {
  const held = view.job ?? view.timer ?? view.effect ?? view.incident?.subject.detail ?? null;
  return held === null ? null : suspensionOf(held);
}

/**
 * Lean's `JobDefinitionRef`: a job definition of the program as the state names it (R-31): the element it sits on, by
 * its internal identifier, which is unique across the processes one program carries; its kind; and whether it is a
 * looping element's instance definition (`JobPhaseView.definition`). A host translates a published `JobDefinitionKey` of
 * a deployed definition into it.
 */
export interface JobDefinitionRef {
  readonly element: ElementId;
  readonly kind: JobDefinitionKind;
  readonly inner: boolean;
}

/**
 * Lean's `OpenKind.createdJob`: `kind`, whose job is `detail`, as a job created for `element`: suspended where `suspended`
 * holds for the definition its phase names, kept where its phase names none, a Signal delivery job's.
 */
function openKindCreatedJob(suspended: (definition: JobDefinitionRef) => boolean, element: ElementId, detail: JobDetail,
  kind: OpenKind): OpenKind {
  const definition = jobPhaseView(detail.phase).definition;
  if (definition === null) return kind;
  const [named, inner] = definition;
  return suspended({ element, kind: named, inner })
    ? { tag: OpenKindTag.Job, detail: { ...detail, suspension: SuspensionState.Suspended } }
    : kind;
}

/** Lean's `OpenKind.createdTimer`: `kind`, whose Timer is `armed`, as a Timer created for `element`. */
function openKindCreatedTimer(suspended: (definition: JobDefinitionRef) => boolean, element: ElementId, armed: TimerDetail,
  kind: OpenKind): OpenKind {
  return suspended({ element, kind: JobDefinitionKind.Timer, inner: false })
    ? { tag: OpenKindTag.Timer, detail: { ...armed, suspension: SuspensionState.Suspended } }
    : kind;
}

/**
 * Lean's `OpenKind.created`: `kind` as a job created for `element` under a suspended job definition: its job or Timer
 * suspended, as CIB's `JobDeclaration.createJobInstance` takes the definition's suspension state
 * (`JobDeclaration.java:90-104`), each wait kind's change left to its own function. Any other kind is kept as it is: an
 * effect, CIB's external task, names no job definition and is created active (`ExternalTaskEntity.java:568-587`).
 */
export function openKindCreated(suspended: (definition: JobDefinitionRef) => boolean, element: ElementId, kind: OpenKind): OpenKind {
  const view = openKindView(kind);
  if (view.job !== null) return openKindCreatedJob(suspended, element, view.job, kind);
  if (view.timer !== null) return openKindCreatedTimer(suspended, element, view.timer, kind);
  return kind;
}

/**
 * Lean's `WaitView.openIncident?`: the open incident a wait publishes and the incident commands address, as its
 * generation and whether it publishes `cancelIncidentProcess`: an incident item's, or a job's or a Timer's whose incident
 * is open (`jobIncidentOpen`, `timerIncidentOpen`). A generation counts the incidents of the failing work, an effect's, a
 * job's or a Timer's (`failures`).
 */
export function openIncident(view: WaitView): readonly [number, boolean] | null {
  if (view.incident !== null) return [view.incident.generation, view.incident.cancellable];
  if (view.job !== null && jobIncidentOpen(view.job)) return [view.job.failures, view.job.cancellable];
  return view.timer !== null && timerIncidentOpen(view.timer) ? [view.timer.failures, view.timer.cancellable] : null;
}
