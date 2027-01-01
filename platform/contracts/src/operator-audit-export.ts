import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { isHistoryWhole } from "./history-marks.js";
import type { HistoryCompleteness, HistoryMark } from "./history-marks.js";
import type { IncidentAuditEvent } from "./incident-audit.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";
import type { UnknownInstanceCause } from "./unknown-instances.js";
import type { WorkAuditEvent } from "./work-tasks.js";

export const operatorAuditExportFormat = "bpmn-lean.operator-audit.v1" as const;

export const OperatorAuditMaximumEventsPerStream = 10_000;
export const OperatorAuditMaximumStoredJsonBytesPerStream = 8_000_000;
export const OperatorAuditMaximumCanonicalResponseBytes = 16_777_216;

/** `marks` and `completeness` tell of the entries that concern the instance, and of those of which nobody can say whom they concern. */
export type OperatorAuditStream<Event> = DeepReadonly<{
  headEventId: string | null;
  events: Event[];
  marks: HistoryMark<Event>[];
  completeness: HistoryCompleteness;
}>;

/** Who released the instance and when, because the engine did not know it. An instance is released once at most, and for good. */
export type InstanceReleaseAudit = DeepReadonly<{
  releaseId: string;
  actorId: string;
  recordedAt: string;
  cause: UnknownInstanceCause;
  temporalPutBack: boolean;
}>;

/** Independently captured Work and incident-action audit streams for one confirmed instance, and its release. Each says itself whether it is whole. */
export type OperatorAuditExport = DeepReadonly<{
  format: typeof operatorAuditExportFormat;
  instance: PublicProcessInstanceIdentity;
  work: OperatorAuditStream<WorkAuditEvent>;
  incidentActions: OperatorAuditStream<IncidentAuditEvent>;
  release: InstanceReleaseAudit | null;
}>;

export function isOperatorAuditWhole({ work, incidentActions }: Pick<OperatorAuditExport, "work" | "incidentActions">): boolean {
  return isHistoryWhole(work.completeness) && isHistoryWhole(incidentActions.completeness);
}
