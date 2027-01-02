import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { columnKey, RecoveryCandidatePager, unansweredAtOnce, unansweredItemsSql, withoutAttemptSql } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryCandidatePage } from "@bpmn-lean/platform-recovery-runtime";

import { submissionOwnedMs } from "./work-contracts.js";

const maximumCandidateLimit = 1_000;
const auditStreamKey = new TextEncoder().encode("stream");

/** Whether the claim that a `completion` was made under still stands. A `reserved` one that lost its claim is never sent. */
export const holdsItsClaimSql = `EXISTS (
  SELECT 1 FROM bpmn_platform.work_claims AS claim
  WHERE claim.hosting_process_instance_id = completion.hosting_process_instance_id
    AND claim.task_process_instance_id = completion.task_process_instance_id
    AND claim.element_id = completion.element_id
    AND claim.activation = completion.activation
    AND claim.claim_generation = completion.claim_generation
    AND claim.actor_id = completion.actor_id
)`;

/**
 * The actions recovery may send, with an engine's answer known to be lost or with nobody left to wait for it.
 *
 * A submission belongs to the process that began it at first (`submissionOwnedMs`): a recovery that joined earlier would answer the waiting
 * user `indeterminate` and turn the engine's plain refusal to take the input into an open question. A `reserved` action
 * whose claim has passed on is never sent, so offering it would only repeat that answer without end.
 */
const maySendSql = `(completion.state = 'indeterminate'
    OR (completion.state IN ('reserved', 'submitting')
        AND completion.submission_started_at <= clock_timestamp() - interval '${String(submissionOwnedMs)} milliseconds'
        AND (completion.state = 'submitting' OR ${holdsItsClaimSql})))`;
const openCompletions = `SELECT completion.action_id AS candidate_key FROM bpmn_platform.work_completions AS completion WHERE ${maySendSql}`;
const isOpenCompletionSql = `EXISTS (SELECT 1 FROM bpmn_platform.work_completions AS completion WHERE completion.action_id = lease.item_key AND ${maySendSql})`;

export enum WorkPostgresqlRecoveryFamily {
  WorkAudit = "work.audit",
  WorkCompletion = "work.completion",
}

/** Bounded candidate discovery over a caller-owned PostgreSQL runtime; one source keeps the place of every family. Of the completions it lists those that recovery did not send yet. */
export class PostgresqlWorkRecoveryCandidateSource {
  readonly #pager = new RecoveryCandidatePager();

  constructor(private readonly runtime: PostgresqlRuntime) {}

  async listCandidateKeys(
    family: WorkPostgresqlRecoveryFamily,
    limitValue: number,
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
          text: withoutAttemptSql(openCompletions, family),
          key: columnKey("candidate_key"),
        }, limit);
      default:
        throw new TypeError(`unknown Work PostgreSQL recovery family: ${String(family)}`);
    }
  }

  /** The completions that recovery sent and that had no answer, once their pause is over. `longestWaitMs` is how far ahead the time of a lease can be. */
  async listUnansweredCompletions(longestWaitMs: number): Promise<RecoveryCandidatePage> {
    return await this.#pager.inOrder(this.runtime, {
      text: unansweredItemsSql(WorkPostgresqlRecoveryFamily.WorkCompletion, isOpenCompletionSql, longestWaitMs), key: columnKey("candidate_key"),
    }, unansweredAtOnce);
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
