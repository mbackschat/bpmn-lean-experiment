import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type {
  AuditOrder,
  IncidentAuditActionKind,
  IncidentAuditEvent,
  IncidentAuditRequest,
  PublicEffectIncidentId,
} from "@bpmn-lean/platform-contracts";

import type {
  AuditSnapshotLimits,
  AuditStreamSnapshot,
} from "./bounded-audit-snapshot.js";
import type { HistoryReading } from "./history-entry.js";
import { historyDisagrees } from "./audit-contracts.js";

export type IncidentAuditRepositoryQuery = Readonly<{
  actorId?: string;
  hostingProcessInstanceId?: string;
  incidentId?: PublicEffectIncidentId;
  actionKind?: IncidentAuditActionKind;
  order?: AuditOrder;
  /** The page begins behind this ordinal in the order of the read, so in the named order with the event recorded before it. */
  afterOrdinal?: number;
  limit: number;
}>;

export type StoredIncidentAuditEvent = Readonly<{
  ordinal: number;
  event: IncidentAuditEvent;
}>;

export interface IncidentAuditRepository {
  record(item: StoredIncidentAuditEvent): Promise<number>;
  /** `signal` ends a wait for the delivery of events, and the read with it. */
  search(
    query: IncidentAuditRepositoryQuery,
    signal?: AbortSignal,
  ): Promise<HistoryReading<IncidentAuditEvent>>;
  snapshotHostingProcessInstance(
    hostingProcessInstanceId: string,
    limits: AuditSnapshotLimits,
    signal?: AbortSignal,
  ): Promise<AuditStreamSnapshot<IncidentAuditEvent>>;
}

export type NormalizedIncidentAuditSearchRequest = IncidentAuditRequest &
  Readonly<{ limit: number }>;

export class IncidentAuditEventIntegrityError extends Error {
  constructor(eventId: string) {
    super(`incident audit event ${eventId} conflicts`, { cause: historyDisagrees() });
    this.name = "IncidentAuditEventIntegrityError";
  }
}

export class IncidentAuditStoredValueError extends Error {
  constructor(cause: unknown) {
    super("stored incident audit event is invalid", { cause: historyDisagrees(cause) });
    this.name = "IncidentAuditStoredValueError";
  }
}

export class IncidentAuditStreamUnavailableError extends Error {
  constructor(cause?: unknown) {
    super("the incident audit stream is unavailable", { cause });
    this.name = "IncidentAuditStreamUnavailableError";
  }
}

export class IncidentAuditSchemaResetRequiredError extends DiagnosedFailure {
  constructor() {
    super(FailureDiagnosis.LocalIncidentAuditSchema);
    this.name = "IncidentAuditSchemaResetRequiredError";
  }
}
