import type { DeepReadonly } from "@bpmn-lean/contract-types";

import type { PublicationIdentity } from "./publication-identity.js";
import type { PublicJsonObject } from "./public-json-value.js";

export const executionPublicationExportFormat = "bpmn-lean.execution-publication" as const;

export const VariableValueKind = {
  Boolean: "boolean",
  Integer: "integer",
  String: "string",
  StringList: "stringList",
  Null: "null",
} as const;

/** The value arms Product 2 submits to a start or a task completion. */
export type VariableValue = DeepReadonly<
  | { kind: typeof VariableValueKind.Boolean; value: boolean }
  | { kind: typeof VariableValueKind.Integer; value: number }
  | { kind: typeof VariableValueKind.String; value: string }
  | { kind: typeof VariableValueKind.StringList; value: string[] }
  | { kind: typeof VariableValueKind.Null }
>;

export type VariableBinding = DeepReadonly<{
  name: string;
  value: VariableValue;
}>;

export type ExecutionPublicationRequest = DeepReadonly<{
  afterRevision: number;
  limit?: number;
}>;

export type ExecutionPublicationDecodeContext = DeepReadonly<
  PublicationIdentity & ExecutionPublicationRequest
>;

/** The kernel input that the first batch of a committed input begins with (`Kernel.Run.causeJson`). */
export const ExecutionInputKind = {
  Start: "start",
  Command: "command",
  Deliver: "deliver",
  TimerFire: "timerFire",
  EffectResult: "effectResult",
  CancelInstance: "cancelInstance",
} as const;

export type ExecutionInputKind = typeof ExecutionInputKind[keyof typeof ExecutionInputKind];

/** What caused one kernel micro-step, published as the transition's role. */
export const ExecutionRoleKind = {
  Input: "input",
  Signal: "signal",
  Arrive: "arrive",
  Idle: "idle",
} as const;

export type ExecutionRole = DeepReadonly<
  | { kind: typeof ExecutionRoleKind.Input; input: ExecutionInputKind }
  | { kind: typeof ExecutionRoleKind.Signal; signal: string }
  | { kind: typeof ExecutionRoleKind.Arrive; flow: string }
  | { kind: typeof ExecutionRoleKind.Idle }
>;

/**
 * One committed kernel micro-step: the element it acted on with the source type that element began with. `element` and
 * `sourceType` are `null` for a step that acts on no element; the kernel's scope-occurrence ordinals are not published.
 */
export type CommittedTransitionRecord = DeepReadonly<{
  revision: number;
  role: ExecutionRole;
  element: string | null;
  sourceType: string | null;
}>;

/**
 * Micro-steps of one committed input, numbered as consecutive revisions. A long input has several batches, one after another
 * with the same `commandId`; the first of them begins with the role `input`, and a page may end between two.
 */
export type CommittedTransitionBatch = DeepReadonly<{
  commandId: string;
  fromRevision: number;
  throughRevision: number;
  transitions: [CommittedTransitionRecord, ...CommittedTransitionRecord[]];
}>;

export const ProcessStatus = {
  Running: "running",
  Completed: "completed",
  Cancelled: "cancelled",
  Failed: "failed",
  Terminated: "terminated",
} as const;

export type ProcessStatus = typeof ProcessStatus[keyof typeof ProcessStatus];

/**
 * The roles an engine-published occurrence identity names besides the element's own, which is spelled by absence: the
 * `role` enum of `scenario.schema.json#/$defs/publishedOccurrenceId`, which scripts/occurrence-role-schema.test.ts holds
 * this list to. A Multi-Instance body shares element and activation with its first instance, and a job and an Error
 * exit count on counters of their own.
 */
export const stateOccurrenceRoles = ["multiInstanceBody", "job", "errorExit"] as const;

export type StateOccurrenceRole = typeof stateOccurrenceRoles[number];

/** An engine-published occurrence identity (`scenario.schema.json#/$defs/publishedOccurrenceId`). */
export type StateOccurrenceId = DeepReadonly<{
  processInstanceId: string;
  elementId: string;
  activation: number;
  role?: StateOccurrenceRole;
}>;

/*
 * The state types below are Readonly with readonly arrays rather than DeepReadonly: PublicJsonValue is already
 * immutable, and mapping DeepReadonly over that recursive alias makes every assignability check instantiate it without
 * bound (TS2589).
 */

/** A variable binding as the engine observes it; the value keeps the engine's typed form. */
export type StateVariableBinding = Readonly<{
  name: string;
  value: PublicJsonObject;
}>;

/**
 * One open wait of the committed state: its occurrence, the called definition it runs in (`null` in the root
 * instance), the input that closes it, and its engine-typed detail, whose `kind` names the detail form.
 */
export type StateOpenWait = Readonly<{
  id: StateOccurrenceId;
  /** The process of a called instance (`canonical-result.schema.json#/$defs/definitionRef`), `null` in the instance itself. */
  definition: ({ key: string } & PublicJsonObject) | null;
  input: string | null;
  detail: { kind: string } & PublicJsonObject;
}>;

/** A Signal a committed input threw to the population (`canonical-result.schema.json#/$defs/broadcast`). */
export type StateBroadcast = Readonly<{
  variables: readonly StateVariableBinding[];
  businessKey?: string;
  origin: StateOccurrenceId;
}> & (Readonly<{ name: string }> | Readonly<{ signalRef: Readonly<{ id: string; namespace?: string }> }>);

/**
 * Why a failed instance failed (`canonical-result.schema.json#/$defs/instanceFailure`): its code and message, the
 * failed occurrence, and the occurrences the failure names, such as a Compensation's trigger and handler.
 */
export type StateInstanceFailure = Readonly<{
  code: string;
  message: string | null;
  occurrence: StateOccurrenceId;
  related: readonly Readonly<{ name: string; occurrence: StateOccurrenceId }>[];
}>;

/**
 * The canonical state observation (`canonical-result.schema.json#/$defs/state`); `failure` only when failed and
 * `broadcasts` only after an input that threw a Signal.
 */
export type ExecutionState = Readonly<{
  kind: "state";
  instanceId: string;
  status: ProcessStatus;
  logicalTimeMs: number;
  variables: readonly StateVariableBinding[];
  scopes: readonly PublicJsonObject[];
  openWaits: readonly StateOpenWait[];
  broadcasts?: readonly StateBroadcast[];
  failure?: StateInstanceFailure;
}>;

/**
 * Why an instance whose last state is still `running` goes on no more: the engine stopped it; its execution was ended
 * outside the engine, which need be nobody's act, since the engine's host may do it itself; or nothing tells why.
 */
export const ProcessStop = {
  StoppedByEngine: "stoppedByEngine",
  EndedOutsideEngine: "endedOutsideEngine",
  StoppedUnknown: "stoppedUnknown",
} as const;

export type ProcessStop = typeof ProcessStop[keyof typeof ProcessStop];

/** Why the engine stopped an instance: it did not take note of what the instance waits for, so no Message or Signal could reach it. */
export const ProcessStopReason = {
  /** As many instances as the engine takes were waiting for a Message or a Signal already. */
  WaitingInstancesFull: "waitingInstancesFull",
  /** The waiting instances waited at as many points as the engine takes, each instance's own counted: two that wait for one Signal are two. */
  WaitedAddressesFull: "waitedAddressesFull",
  /** The part of the engine's record that this instance belongs to was full, although the whole was not. */
  RecordPartFull: "recordPartFull",
  /** An earlier instance of the same identity ended outside the engine and left an entry that is taken for a later one. */
  EarlierEntry: "earlierEntry",
  /** Its identity is longer than the engine takes note of. */
  IdentityTooLong: "identityTooLong",
} as const;

export type ProcessStopReason = typeof ProcessStopReason[keyof typeof ProcessStopReason];

/**
 * `stopped` is present exactly when the instance stopped without a BPMN end; `state` is then its last one. `stopReason` may be
 * there where the engine stopped it: a reason this release does not know is left out.
 */
export type CurrentCommittedExecution = Readonly<{
  revision: number;
  state: ExecutionState;
  stopped?: ProcessStop;
  stopReason?: ProcessStopReason;
}>;

/**
 * The steps after `afterRevision` and through `throughRevision`, which the platform had not read when it could still reach
 * them. `early` is set where they were gone although the time for which the engine keeps them had not passed, or was not known.
 */
export type ExecutionHistoryGap = Readonly<{
  afterRevision: number;
  throughRevision: number;
  noticedAtEpochMs: number;
  early?: true;
}>;

/**
 * The state as the platform answers it. `released` is set where an operator released the instance, because the engine did not know
 * it: `state` is then only the last one that was read, and nobody knows how the instance went on.
 */
export type PublicCommittedExecution = CurrentCommittedExecution & Readonly<{ released?: true }>;

/**
 * A page as the engine answers it: `batches` follow on one another without a break, and `current` is present exactly on the
 * page that reaches the head, as the state committed there.
 */
export type ExecutionPublicationPage = PublicationIdentity & Readonly<{
  requestedAfterRevision: number;
  pageThroughRevision: number;
  headRevision: number;
  batches: readonly CommittedTransitionBatch[];
  current: CurrentCommittedExecution | null;
}>;

/** A page as the platform answers it: `batches` and `gaps`, which is always there, follow on one another without a break. */
export type PublicExecutionPublicationPage = Omit<ExecutionPublicationPage, "current"> & Readonly<{
  gaps: readonly ExecutionHistoryGap[];
  current: PublicCommittedExecution | null;
}>;

export const ExecutionPublicationResultKind = {
  Available: "available",
  NotFound: "notFound",
  Unavailable: "unavailable",
  Gap: "gap",
  IntegrityFailure: "integrityFailure",
} as const;

/**
 * `notFound`: the engine does not know the instance; `gap`: the engine no longer reaches the requested
 * revisions, but those after `retainedAfterRevision` (`early` as in `ExecutionHistoryGap`); `integrityFailure`: the
 * instance's chain runs another definition or instance than expected; `unavailable` with `stopped`: the instance was ended
 * outside the engine and can be read no more, so what is retained of it is all there is, unless a later reading succeeds;
 * with `paused`: the engine could not read an earlier part of the history back and tries again only after a minute or more,
 * or the instance has not committed a step yet.
 */
export type ExecutionPublicationResult =
  | Readonly<{ kind: typeof ExecutionPublicationResultKind.Available; page: ExecutionPublicationPage }>
  | Readonly<{ kind: typeof ExecutionPublicationResultKind.NotFound }>
  | Readonly<{ kind: typeof ExecutionPublicationResultKind.Unavailable; stopped?: typeof ProcessStop.EndedOutsideEngine; paused?: true }>
  | Readonly<{ kind: typeof ExecutionPublicationResultKind.Gap; retainedAfterRevision: number; early: boolean }>
  | Readonly<{ kind: typeof ExecutionPublicationResultKind.IntegrityFailure }>;

export type ExecutionPublicationExport = PublicationIdentity & Readonly<{
  format: typeof executionPublicationExportFormat;
  headRevision: number;
  /** Empty only where a gap reaches to the head. */
  batches: readonly CommittedTransitionBatch[];
  gaps: readonly ExecutionHistoryGap[];
  current: PublicCommittedExecution;
}>;
