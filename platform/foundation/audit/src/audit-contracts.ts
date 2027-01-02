import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type {
  AuditOrder,
  WorkAuditEvent,
  WorkAuditRequest,
} from "@bpmn-lean/platform-contracts";

import type { HistoryReading } from "./history-entry.js";
import type {
  AuditSnapshotLimits,
  AuditStreamSnapshot,
} from "./bounded-audit-snapshot.js";

export type AuditRepositoryQuery = Readonly<{
  actorId: string;
  taskProcessInstanceId?: string;
  hostingProcessInstanceId?: string;
  actionKind?: "claim" | "release" | "completion";
  order?: AuditOrder;
  /** The page begins behind this ordinal in the order of the read, so in the named order with the event recorded before it. */
  afterOrdinal?: number;
  limit: number;
}>;

export type StoredAuditEvent = Readonly<{
  ordinal: number;
  event: WorkAuditEvent;
}>;

export interface AuditRepository {
  record(item: StoredAuditEvent): Promise<number>;
  /** `signal` ends a wait for the delivery of events, and the read with it. */
  search(query: AuditRepositoryQuery, signal?: AbortSignal): Promise<HistoryReading<WorkAuditEvent>>;
  snapshotHostingProcessInstance(
    hostingProcessInstanceId: string,
    limits: AuditSnapshotLimits,
    signal?: AbortSignal,
  ): Promise<AuditStreamSnapshot<WorkAuditEvent>>;
}

export type AuthorizedAuditSearchRequest = WorkAuditRequest & Readonly<{
  actorId: string;
  limit: number;
}>;

/** Why a history is of no use whose own rows are damaged or differ from the actions that the platform stored. A database that fails is none of these. */
export function historyDisagrees(...cause: readonly [cause?: unknown]): DiagnosedFailure {
  return new DiagnosedFailure(FailureDiagnosis.ActionHistoryDisagrees, cause.length === 0 ? {} : { cause: cause[0] });
}

/** Why a look was refused that took longer than it may, or of which one statement did. */
export function historyTookTooLong(cause: unknown): DiagnosedFailure {
  return new DiagnosedFailure(FailureDiagnosis.ActionHistoryTooLong, { cause });
}

export class AuditEventIntegrityError extends Error {
  constructor(eventId: string) {
    super(`audit event ${eventId} conflicts`, { cause: historyDisagrees() });
    this.name = "AuditEventIntegrityError";
  }
}

export class AuditStoredValueError extends Error {
  constructor(cause: unknown) {
    super("stored audit event is invalid", { cause: historyDisagrees(cause) });
    this.name = "AuditStoredValueError";
  }
}

export class AuditStreamUnavailableError extends Error {
  constructor(cause?: unknown) {
    super("the Work audit stream is unavailable", { cause });
    this.name = "AuditStreamUnavailableError";
  }
}

export class AuditSchemaResetRequiredError extends DiagnosedFailure {
  constructor() {
    super(FailureDiagnosis.LocalWorkAuditSchema);
    this.name = "AuditSchemaResetRequiredError";
  }
}
