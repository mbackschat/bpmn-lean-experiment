import {
  OperatorAuditMaximumEventsPerStream,
  OperatorAuditMaximumStoredJsonBytesPerStream,
  operatorAuditExportFormat,
  serializeOperatorAuditExport,
} from "@bpmn-lean/platform-contracts";
import type {
  IncidentAuditEvent,
  InstanceReleaseAudit,
  OperatorAuditStream,
  PublicProcessInstanceIdentity,
  WorkAuditEvent,
} from "@bpmn-lean/platform-contracts";

type AuditOutbox = Readonly<{ reconcileAll(): Promise<void> }>;

type AuditSnapshotRepository<Event> = Readonly<{
  snapshotHostingProcessInstance(
    hostingProcessInstanceId: string,
    limits: Readonly<{ maxEvents: number; maxStoredBytes: number }>,
    signal?: AbortSignal,
  ): Promise<OperatorAuditStream<Event>>;
}>;

export type OperatorAuditExportServiceOptions = Readonly<{
  workOutbox: AuditOutbox;
  incidentOutbox: AuditOutbox;
  workAudit: AuditSnapshotRepository<WorkAuditEvent>;
  incidentAudit: AuditSnapshotRepository<IncidentAuditEvent>;
  releases: Readonly<{ audit(processInstanceId: string): Promise<InstanceReleaseAudit | null> }>;
}>;

const snapshotLimits = {
  maxEvents: OperatorAuditMaximumEventsPerStream,
  maxStoredBytes: OperatorAuditMaximumStoredJsonBytesPerStream,
} as const;

/** Reconciles and captures two independent audit streams for one confirmed instance, each with its marks, and its release. */
export class OperatorAuditExportService {
  constructor(private readonly options: OperatorAuditExportServiceOptions) {}

  async create(instance: PublicProcessInstanceIdentity, signal?: AbortSignal): Promise<Uint8Array> {
    await this.options.workOutbox.reconcileAll();
    await this.options.incidentOutbox.reconcileAll();
    const work = await this.options.workAudit.snapshotHostingProcessInstance(
      instance.processInstanceId,
      snapshotLimits,
      signal,
    );
    const incidentActions =
      await this.options.incidentAudit.snapshotHostingProcessInstance(
        instance.processInstanceId,
        snapshotLimits,
        signal,
      );
    return serializeOperatorAuditExport({
      format: operatorAuditExportFormat,
      instance,
      work,
      incidentActions,
      release: await this.options.releases.audit(instance.processInstanceId),
    }, instance);
  }
}
