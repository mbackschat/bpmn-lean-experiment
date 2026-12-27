import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { columnKey, RecoveryCandidatePager } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryCandidatePage } from "@bpmn-lean/platform-recovery-runtime";

import { PostgresqlWorkSnapshotGeneration } from "./postgresql-work-snapshot-generation.js";

const maximumCandidateLimit = 1_000;
const auditStreamKey = new TextEncoder().encode("stream");

/**
 * The actions recovery may send, with an engine's answer known to be lost or with nobody left to wait for it.
 *
 * A first submission belongs to the server that took it for a minute after its reservation, whose event holds the only
 * stored time: a recovery that joined earlier would answer the waiting user `indeterminate` and turn the engine's plain
 * refusal to take the input into an open question. A `reserved` action is a candidate only while its user holds the claim
 * (`recoverCompletion`). The event's JSON is read as text because an identifier in it may hold U+0000, which `jsonb` refuses.
 */
const openCompletions = `
  SELECT completion.action_id AS candidate_key
  FROM bpmn_platform.work_completions AS completion
  WHERE completion.state IN ('reserved', 'submitting', 'indeterminate')
    AND (completion.state = 'indeterminate'
      OR (completion.state = 'submitting' AND completion.result_json IS NOT NULL)
      OR (NOT EXISTS (
          SELECT 1 FROM bpmn_platform.work_audit_outbox AS reservation
          WHERE reservation.action_id = completion.action_id
            AND reservation.action_outcome = 'reserved'
            AND substring(reservation.event_json from '"recordedAt":"([^"]+)"')::timestamptz
              > clock_timestamp() - interval '60 seconds'
        )
        AND (completion.state = 'submitting' OR EXISTS (
          SELECT 1 FROM bpmn_platform.work_claims AS claim
          WHERE claim.hosting_process_instance_id = completion.hosting_process_instance_id
            AND claim.task_process_instance_id = completion.task_process_instance_id
            AND claim.element_id = completion.element_id
            AND claim.activation = completion.activation
            AND claim.claim_generation = completion.claim_generation
            AND claim.actor_id = completion.actor_id
        ))))
`;

export enum WorkPostgresqlRecoveryFamily {
  WorkAudit = "work.audit",
  WorkCompletion = "work.completion",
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
      case WorkPostgresqlRecoveryFamily.WorkCompletion:
        return await this.#pager.page(this.runtime, {
          family,
          text: openCompletions,
          key: columnKey("candidate_key"),
        }, limit);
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
