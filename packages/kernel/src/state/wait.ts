/**
 * Open-wait details, transcribed from `Kernel/State/Wait.lean`: what an open item publishes besides its identity,
 * one typed detail per `OpenKind`, and `WaitView`, the uniform reading of an open wait. Part of `state.ts`, which
 * re-exports it.
 */
import { assertNever, type FlowId, type QName, type TimerRecurrence, type Value } from "../il/types.js";

export type Binding = readonly [string, Value];

/**
 * What an open User Task publishes besides its identity. Metadata is published only when the task carries candidate
 * groups; form fields are `(key, type)` pairs. `description` is CIB's task description, which only a profile publishing
 * it fills (`TaskDescription.Published`, CIB-EXT-0050), and a task without one publishes no `description` member.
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
 * `retries` is the executions left once the Timer's job failed, as CIB counts a timer job's retries; nothing fills it.
 */
export interface TimerDetail { readonly deadlineMs: number; readonly recurrence: TimerRecurrence | null; readonly retries: number | null; }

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
 * `retries` is the executions left once one failed, as CIB counts an external job's retries; nothing fills it.
 */
export interface EffectDetail {
  readonly protocol: string;
  readonly operation: string;
  readonly arguments: readonly Binding[];
  readonly failures: number;
  readonly send: SendDescriptor | null;
  readonly issuer: Issuer | null;
  readonly retries: number | null;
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
export enum JobPhaseTag { Before = "before", After = "after" }

/**
 * Lean's `JobPhase`: `Before` stands in place of an arrival by `incoming`, which its job input makes afresh; `After` stands
 * once the element's occurrence completed, and its job input moves a fresh token on `flow`, one job per flow the
 * completion left by (CIB-EXT-0027). Identifying data only: neither carries a request or a continuation.
 */
export type JobPhase =
  | { readonly tag: JobPhaseTag.Before; readonly incoming: FlowId }
  | { readonly tag: JobPhaseTag.After; readonly flow: FlowId };

/**
 * The job of an asynchronous continuation no effect stands for, which the kernel runs as an input of its own (AD8): an
 * open item on its element's job counter (`ActivationRole.Job`) standing at `phase`, due at `dueMs`, with `retries` the
 * executions left once one failed, `failures` its incidents and `suspension` whether it is suspended (`suspensionOf`).
 */
export interface JobDetail {
  readonly phase: JobPhase;
  readonly dueMs: number;
  readonly retries: number | null;
  readonly failures: number;
  readonly suspension?: StoredSuspension;
}

/**
 * A failed job no effect stands for, which the kernel runs as an input of its own (AD8): an asynchronous continuation's
 * (`JobDetail`), or a Timer's firing, which CIB runs as a job too (`TimerEntity` is a `JobEntity`; `timer-job-failure`).
 * No feature opens an incident of either until the job model's stage does; the shapes are here so that stage changes no
 * state shape.
 */
export enum JobSubjectTag {
  Continuation = "continuation",
  Timer = "timer",
}

export type JobSubject =
  | { readonly tag: JobSubjectTag.Continuation; readonly detail: JobDetail }
  | { readonly tag: JobSubjectTag.Timer; readonly detail: TimerDetail };

/** What an incident's failure belongs to: an effect, or a job the kernel runs itself. */
export enum IncidentSubjectTag {
  Effect = "effect",
  Job = "job",
}

export type IncidentSubject =
  | { readonly tag: IncidentSubjectTag.Effect; readonly detail: EffectDetail }
  | { readonly tag: IncidentSubjectTag.Job; readonly job: JobSubject };

/**
 * `cancellable` publishes the `cancelIncidentProcess` interaction beside `retryIncident`. `cause` is the failure's message
 * as its host reported it (`EffectOutcome` technical failure), CIB's incident message; nothing publishes it.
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

/**
 * One open wait, read uniformly: which input closes it, `null` for a wait a variable write closes, how publication
 * names it, and its typed detail. No consumer matches `OpenKind`; each reads the field it is about.
 */
export interface WaitView {
  readonly input: InputTag | null;
  readonly published: readonly [string, number] | null;
  readonly deadlineMs: number | null;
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
}

const emptyView: WaitView = {
  input: null,
  published: null,
  deadlineMs: null,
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
};

export function openKindView(kind: OpenKind): WaitView {
  switch (kind.tag) {
    case OpenKindTag.UserTask:
      return { ...emptyView, input: InputTag.Command, published: ["userTask", 0], userTask: kind.detail };
    case OpenKindTag.Message:
      return {
        ...emptyView,
        input: InputTag.Deliver,
        published: ["message", 1],
        channel: kind.detail.channel,
        payload: kind.detail.payload,
        criteria: kind.detail.criteria,
        name: kind.detail.name,
      };
    case OpenKindTag.Signal:
      return { ...emptyView, input: InputTag.Deliver, signal: kind.detail, payload: kind.detail.payload };
    case OpenKindTag.Conditional: return { ...emptyView, input: null, conditional: kind.detail };
    case OpenKindTag.Timer:
      return {
        ...emptyView,
        input: InputTag.TimerFire,
        published: ["timer", 2],
        deadlineMs: kind.detail.deadlineMs,
        recurrence: kind.detail.recurrence,
      };
    case OpenKindTag.Effect:
      return { ...emptyView, input: InputTag.EffectResult, published: ["effect", 3], effect: kind.detail };
    case OpenKindTag.Incident:
      return { ...emptyView, input: InputTag.Command, published: ["incident", 4], incident: kind.detail };
    // No `deadlineMs`: a Timer firing finds no job item until the job model's stage fills `Hooks.failJob` (AD8).
    case OpenKindTag.Job:
      return { ...emptyView, input: InputTag.TimerFire, published: ["job", 5], job: kind.detail };
  }
  return assertNever(kind);
}
