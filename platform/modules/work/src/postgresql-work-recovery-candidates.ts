import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { RecoveryCandidatePager } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryCandidatePage } from "@bpmn-lean/platform-recovery-runtime";

import { PostgresqlWorkSnapshotGeneration } from "./postgresql-work-snapshot-generation.js";

const maximumCandidateLimit = 1_000;
const auditStreamKey = new TextEncoder().encode("stream");

export enum WorkPostgresqlRecoveryFamily {
  WorkAudit = "work.audit",
  WorkSnapshot = "work.snapshot",
}

/** Bounded candidate discovery over a caller-owned PostgreSQL runtime; one source keeps the place of every family. */
export class PostgresqlWorkRecoveryCandidateSource {
  readonly #pager = new RecoveryCandidatePager();
  readonly #snapshots: PostgresqlWorkSnapshotGeneration;

  constructor(private readonly runtime: PostgresqlRuntime) {
    this.#snapshots = new PostgresqlWorkSnapshotGeneration(runtime);
  }

  async listCandidateKeys(
    family: WorkPostgresqlRecoveryFamily,
    limitValue: number,
    snapshotMaxAgeMs?: number,
  ): Promise<RecoveryCandidatePage> {
    const limit = requirePositiveSafeInteger(limitValue);
    switch (family) {
      case WorkPostgresqlRecoveryFamily.WorkAudit:
        return await this.#pager.singleton(this.runtime, auditStreamKey, `
          SELECT 1
          FROM bpmn_platform.work_audit_outbox
          WHERE delivered = false
        `);
      case WorkPostgresqlRecoveryFamily.WorkSnapshot:
        if (snapshotMaxAgeMs === undefined) {
          throw new TypeError("Work snapshot maximum age is required");
        }
        return await this.#snapshots.listCandidateKeys(limit, snapshotMaxAgeMs);
      default:
        throw new TypeError(`unknown Work PostgreSQL recovery family: ${String(family)}`);
    }
  }
}

function requirePositiveSafeInteger(value: number): number {
  if (!Number.isSafeInteger(value) || value <= 0 || value > maximumCandidateLimit) {
    throw new TypeError(
      `Work PostgreSQL recovery candidate limit must be a positive safe integer at most ${maximumCandidateLimit}`,
    );
  }
  return value;
}
