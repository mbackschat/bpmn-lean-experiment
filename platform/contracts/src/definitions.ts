import type { StatedHistoryDays, VersionHistoryDays } from "./history-days.js";
import type { PublicTimerStart } from "./timer-starts.js";
import type { DeepReadonly } from "@bpmn-lean/contract-types";

/** Public deployment outcomes. Engine reason codes remain deliberately opaque to product 2. */
export const DefinitionDeployStatus = {
  Deployed: "deployed",
  Rejected: "rejected",
} as const;

export type DefinitionDeployStatus =
  typeof DefinitionDeployStatus[keyof typeof DefinitionDeployStatus];

/** Exact identity of the source bytes captured during engine admission. */
export type ExactPublicSourceIdentity = Readonly<{
  kind: "bpmnSource";
  id: string;
  sha256: string;
  byteLength: number;
  declaredEncoding: string | null;
  decodedAs: "UTF-8" | null;
}>;

/** One admission fact reported by the engine without platform-side interpretation; `element` is the BPMN element id. */
export type AdmissionDiagnostic = Readonly<{
  code: string;
  element: string | null;
  evidence: string;
}>;

/**
 * Platform-owned projection of one Timer Start capability. `durationMs` is the delay the engine resolved for the
 * Timer start, `null` when the engine resolves none, so no Schedule can be derived from it.
 */
export type PublicTimerStartCapability = Readonly<{
  startEventId: string;
  durationMs: number | null;
}>;

/** Complete operation-addressed public channel of one Message Start capability. */
export type PublicOperationMessageChannel = Readonly<{
  kind: "operationMessage";
  interfaceId: string;
  interfaceOperationId: string;
  messageId: string;
}>;

/** The channel of a Message that its Event names without an Operation, as models made for CIB Seven do. */
export type PublicDirectMessageChannel = Readonly<{ kind: "directMessage"; messageId: string }>;

/** What the model calls the Message that `messageId` identifies. */
export type PublicMessageName = Readonly<{ messageId: string; name: string }>;

/** Platform-owned projection of one resolved Message Start capability. */
export type PublicMessageStartCapability = Readonly<{
  startEventId: string;
  channel: PublicOperationMessageChannel | PublicDirectMessageChannel;
}>;

/** Start capabilities published for one exact deployed definition version. */
export type PublicDefinitionStartCapabilities = Readonly<{
  messageStarts: readonly PublicMessageStartCapability[];
  timerStarts: readonly PublicTimerStartCapability[];
}>;

/** Exact identity of an optional immutable admission overlay. */
export type PublicSourceOverlayIdentity = Readonly<{ id: string; sha256: string }>;

/** Durable public identity of one deployed definition version. */
export type DeployedDefinitionVersion = Readonly<{
  processId: string;
  version: number;
  source: ExactPublicSourceIdentity;
  semanticProfile: string;
  startCapabilities: PublicDefinitionStartCapabilities;
  sourceOverlay: PublicSourceOverlayIdentity | null;
}>;

/**
 * Something the engine accepted but does not execute, which the author is told in the answer to the deployment and
 * later with the version (`DefinitionNoticesResponse`). `element` is the BPMN element id and `detail` the id of what the notice is about; a client must take a
 * `code` it does not know.
 */
export type DeploymentNotice = Readonly<{
  code: string;
  element: string;
  detail: string;
}>;

/**
 * The notices about the model of one exact version, read again from its files. What a deployment tells of the platform and
 * its engine at that moment is not among them. `null` when the engine cannot read the files as it is set up now, or a stored file is missing
 * or damaged, which asking again does not change; whatever passes is an error answer. `isRegisteredOtherwise` is there only where the engine is known to hold the
 * version with another program than it now reads from the files, as after an update: what the notices say need not hold for its
 * instances, and the version takes no new start from here. `messageNames` is there only where a Message with a name starts the process:
 * `startCapabilities` identify a Message, and people know it by its name. `historyDays` is what the platform has stored of the version.
 */
export type DefinitionNoticesResponse = Readonly<{
  processId: string;
  version: number;
  notices: readonly DeploymentNotice[] | null;
  historyDays: VersionHistoryDays;
  isRegisteredOtherwise?: true;
  messageNames?: readonly PublicMessageName[];
}>;

export type DeployedDefinitionResult = Readonly<{
  status: typeof DefinitionDeployStatus.Deployed;
  definition: DeployedDefinitionVersion;
  notices: readonly DeploymentNotice[];
  historyDays: StatedHistoryDays;
  /** The version's timer as it stands now, which is not always as the deployment chose: `setBy` tells why. `null` for a version without a Timer start. */
  timerStart: PublicTimerStart | null;
  /**
   * How many processes in use still call an older version of a process of this file, directly or through others: each has to be deployed
   * again to call the new one. Absent where there is none, `null` where they could not be counted. The page of the version names them.
   */
  callersBehind?: number | null;
}>;

export type RejectedDefinitionResult = Readonly<{
  status: typeof DefinitionDeployStatus.Rejected;
  source: ExactPublicSourceIdentity;
  semanticProfile: string;
  diagnostics: readonly [AdmissionDiagnostic, ...AdmissionDiagnostic[]];
}>;

export type DefinitionDeployResult =
  | DeployedDefinitionResult
  | RejectedDefinitionResult;

/** Current deployed version for every known process identifier. */
export type DefinitionListResponse = Readonly<{
  definitions: ReadonlyArray<DeployedDefinitionVersion>;
  /** How many processes are missing because the record of their current version is damaged; absent without any. */
  unnamed?: number;
}>;

/** Every deployed version for one process identifier, in server-defined stable order. */
export type DefinitionVersionListResponse = Readonly<{
  processId: string;
  versions: ReadonlyArray<DeployedDefinitionVersion>;
  /** The numbers of those that the engine has not taken yet, which can be neither started nor called; absent without any. */
  pending?: ReadonlyArray<number>;
  /** How many versions are missing because their record is damaged; absent without any. */
  unnamed?: number;
}>;

export const PublicApiErrorCode = {
  InvalidRequest: "invalidRequest",
  MethodNotAllowed: "methodNotAllowed",
  UnsupportedMediaType: "unsupportedMediaType",
  PayloadTooLarge: "payloadTooLarge",
  NotFound: "notFound",
  InternalFailure: "internalFailure",
  Conflict: "conflict",
  Forbidden: "forbidden",
  FormValidationFailed: "formValidationFailed",
  FormValueIncompatible: "formValueIncompatible",
  WorkSnapshotUnavailable: "workSnapshotUnavailable",
  IncidentSnapshotUnavailable: "incidentSnapshotUnavailable",
  ExecutionPublicationUnavailable: "executionPublicationUnavailable",
  FlowNodeMetricsUnavailable: "flowNodeMetricsUnavailable",
  OperatorAuditUnavailable: "operatorAuditUnavailable",
  CorrelationUnavailable: "correlationUnavailable",
  StartFailing: "startFailing",
  VersionNotRestorable: "versionNotRestorable",
  EngineVersionsUnavailable: "engineVersionsUnavailable",
  EngineDeploymentsFull: "engineDeploymentsFull",
  VersionPending: "versionPending",
  EngineUnanswered: "engineUnanswered",
  StartUndecided: "startUndecided",
  OperatorNeeded: "operatorNeeded",
  /** A completion of the task is on its way, so its claim stays until that is decided. Nothing was done. */
  CompletionUnderway: "completionUnderway",
  /** A cancellation of the Process instance has no final result yet, so no Retry and no Release of it is taken. Nothing was done. */
  CancelUnderway: "cancelUnderway",
  ScheduleIdTaken: "scheduleIdTaken",
  ScheduleNotInForce: "scheduleNotInForce",
  NoDiagram: "noDiagram",
  /** This installation cannot delete ended instances, so nobody can turn that on. Nothing was changed. */
  DeletionNotAvailable: "deletionNotAvailable",
  /** The instance had ended and its data was deleted. Nothing was done, and its identity stays used up. */
  InstanceDeleted: "instanceDeleted",
  /** Nobody is signed in, or the request did not come through the gateway. Nothing was read or done. */
  NotSignedIn: "notSignedIn",
  /** Another person is signed in than the page was opened for. Nothing was done. */
  PersonChanged: "personChanged",
  /** The gateway sent the request but does not name its person or groups so that they can be read. Nothing was read or done. Where it lets visitors through, a sign-in helps, else whoever runs the platform. */
  PersonNotNamed: "personNotNamed",
} as const;

export type PublicApiErrorCode =
  | typeof PublicApiErrorCode.InvalidRequest
  | typeof PublicApiErrorCode.MethodNotAllowed
  | typeof PublicApiErrorCode.UnsupportedMediaType
  | typeof PublicApiErrorCode.PayloadTooLarge
  | typeof PublicApiErrorCode.NotFound
  | typeof PublicApiErrorCode.InternalFailure
  | typeof PublicApiErrorCode.Conflict;

/** Exact error set retained by every pre-Work route. */
export const LegacyPublicApiErrorCodes = [
  PublicApiErrorCode.InvalidRequest,
  PublicApiErrorCode.MethodNotAllowed,
  PublicApiErrorCode.UnsupportedMediaType,
  PublicApiErrorCode.PayloadTooLarge,
  PublicApiErrorCode.NotFound,
  PublicApiErrorCode.InternalFailure,
  PublicApiErrorCode.Conflict,
] as const satisfies readonly PublicApiErrorCode[];

/**
 * The start of a definition version tells besides that its outcome is open. `startFailing`: the engine has it and fails again and
 * again to carry it on. `startUndecided`: it cannot be confirmed yet, and the instance may already exist. The caller waits and then
 * repeats the PUT to exactly the same URL with the same body, which cannot create a second instance; another version or another
 * `startId` can. `internalFailure` stands for damaged data too, where a repeat does not help.
 *
 * `startUndecided` is a 503 and no 202, because every 2xx answer of this route carries an instance, and there is no resource to ask
 * for the result but the same PUT.
 *
 * `operatorNeeded`: this request started no instance, and none will be before whoever runs the platform acts. It is a 503 without
 * `Retry-After`, because waiting ends nothing. The message says what was then looked up: that the start is stored, so that the platform sends
 * it later by itself and another `startId` would give a second instance; that neither the platform nor the engine knows it; or that an earlier request may have begun it.
 *
 * `instanceDeleted` is a 410: this start once gave an instance, whose data was deleted some days after its end. Nothing was started, and only another `startId` starts one.
 */
export const DefinitionStartApiErrorCodes = [
  ...LegacyPublicApiErrorCodes, PublicApiErrorCode.StartFailing, PublicApiErrorCode.StartUndecided, PublicApiErrorCode.OperatorNeeded, PublicApiErrorCode.InstanceDeleted,
] as const;

/** The pause before a start answered with `startUndecided` is repeated, in seconds: the `Retry-After` of that answer. */
export const undecidedStartRetrySeconds = 5;

/** When a request may be sent again that stored and sent nothing because the engine did not answer its question. */
export const unansweredRetrySeconds = 5;

export type DefinitionStartApiErrorCode = typeof DefinitionStartApiErrorCodes[number];

/**
 * `forbidden`: only the operations group deploys. Nothing of the request was read, and it stored nothing; of an earlier one it says nothing.
 *
 * A deployment tells besides that the engine has no such version of this very file to bring back, and that the engine did not tell
 * which versions it has. Neither stored anything. The third is that the engine takes no more deployments, for good.
 *
 * `versionPending`: the version is stored and the engine has not taken it yet. The platform asks for it again by itself, so sending the
 * file again would only make one more version. It is a 409 and no 503, which a client may answer by such a repeat.
 */
export const DefinitionDeployApiErrorCodes = [
  ...LegacyPublicApiErrorCodes, PublicApiErrorCode.Forbidden, PublicApiErrorCode.VersionNotRestorable, PublicApiErrorCode.EngineVersionsUnavailable,
  PublicApiErrorCode.EngineDeploymentsFull, PublicApiErrorCode.VersionPending,
] as const;

export type DefinitionDeployApiErrorCode = typeof DefinitionDeployApiErrorCodes[number];

/**
 * The presentation of a version tells besides that there is none: `noDiagram`, a 404 whose message says what in the file keeps the
 * platform from drawing it. It stays so for this version.
 */
export const DefinitionPresentationApiErrorCodes = [...LegacyPublicApiErrorCodes, PublicApiErrorCode.NoDiagram] as const;

export type DefinitionPresentationApiErrorCode = typeof DefinitionPresentationApiErrorCodes[number];

/** Every code in the single public catalog, including route-specific Work codes. */
export type PublicApiErrorCatalogCode =
  typeof PublicApiErrorCode[keyof typeof PublicApiErrorCode];

export type PublicApiError<Code extends string = PublicApiErrorCode> = DeepReadonly<{
  code: Code;
  message: string;
  /** With `versionPending` alone: the version that was saved, which a client asks for instead of sending the file again. */
  definition?: { processId: string; version: number };
}>;

export type PublicApiErrorResponse<Code extends string = PublicApiErrorCode> =
  DeepReadonly<{ error: PublicApiError<Code> }>;
