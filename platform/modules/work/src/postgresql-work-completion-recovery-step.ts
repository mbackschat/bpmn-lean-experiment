import {
  leaseFencedDatabase,
  RecoveryHandlerOutcomeKind,
  RecoveryLeaseLostError,
  recoveryBackoffMs,
} from "@bpmn-lean/platform-recovery-runtime";
import type {
  RecoveryDatabase,
  RecoveryHandlerContext,
  RecoveryHandlerOutcome,
  RecoveryLease,
} from "@bpmn-lean/platform-recovery-runtime";

import { PostgresqlWorkRepository } from "./postgresql-work-repository.js";
import { decodePostgresqlWorkText } from "./postgresql-work-values.js";
import { recoverCompletion } from "./work-completion-recovery.js";
import type { WorkCompletionRecoveryRepository } from "./work-completion-recovery.js";
import { WorkCompletionIntegrityError, WorkCompletionSubmission } from "./work-completion-submission.js";
import type { WorkCompletionGateway } from "./work-completion-submission.js";
import { WorkRepositoryIntegrityError, WorkRepositoryStoredValueError } from "./work-contracts.js";
import type { WorkAuditEventFactory } from "./work-contracts.js";

export type PostgresqlWorkCompletionRecoveryStepOptions = Readonly<{
  runtime: RecoveryDatabase;
  gateway: WorkCompletionGateway;
  auditEvents: WorkAuditEventFactory;
  retryDelayMs: number;
  /** The transitions over one attempt's database, by default the ones the server's requests use. */
  repository?: (database: RecoveryDatabase) => WorkCompletionRecoveryRepository;
}>;

/** The share of an attempt the engine may use for its answer; the rest is for writing down that it was silent. */
const answerShare = 0.75;

/** Takes one open completion action a submission further under its lease, in a platform that several servers share. */
export class PostgresqlWorkCompletionRecoveryStep {
  constructor(private readonly options: PostgresqlWorkCompletionRecoveryStepOptions) {}

  async handle(
    lease: Pick<RecoveryLease, "itemKey" | "attempt">,
    context: Pick<RecoveryHandlerContext, "applyWhileOwned" | "deadlineEpochMs">,
  ): Promise<RecoveryHandlerOutcome> {
    const { runtime, gateway, auditEvents, retryDelayMs } = this.options;
    const actionId = decodePostgresqlWorkText(Buffer.from(lease.itemKey), "Work completion candidate key");
    const database = leaseFencedDatabase(runtime, context);
    const repository = this.options.repository?.(database) ?? new PostgresqlWorkRepository(database);
    const submission = new WorkCompletionSubmission({
      repository,
      gateway: answeredBefore(gateway, Date.now() + (context.deadlineEpochMs - Date.now()) * answerShare),
      auditEvents,
      // The `work.audit` family delivers what the transitions leave in the outbox.
      outbox: { reconcileAll: async () => undefined },
    });
    try {
      const result = await recoverCompletion(repository, submission, actionId);
      return result?.state === "indeterminate"
        ? { kind: RecoveryHandlerOutcomeKind.Retry, retryDelayMs: recoveryBackoffMs(retryDelayMs, lease.attempt) }
        : nothingLeft;
    } catch (error: unknown) {
      if (error instanceof RecoveryLeaseLostError) return nothingLeft;
      if (error instanceof WorkCompletionIntegrityError || error instanceof WorkRepositoryIntegrityError ||
          error instanceof WorkRepositoryStoredValueError) {
        return {
          kind: RecoveryHandlerOutcomeKind.Fail,
          failureCode: "work-completion-integrity",
          failureEvidence: new TextEncoder().encode(JSON.stringify([error.name, error.message.slice(0, 500)])),
        };
      }
      throw error;
    }
  }
}

const nothingLeft: RecoveryHandlerOutcome = {
  kind: RecoveryHandlerOutcomeKind.Complete,
  apply: async () => undefined,
};

/**
 * The gateway for one attempt. An engine without a Worker never answers, and a loop that merely ended such an attempt
 * would retry it at the family's shortest delay; as a lost answer it backs off, and a later attempt gets the first
 * answer, since the engine keeps it for the repeated action.
 */
function answeredBefore(gateway: WorkCompletionGateway, epochMs: number): WorkCompletionGateway {
  return {
    completeWork: async (request) => {
      let timer: ReturnType<typeof setTimeout> | undefined;
      const silent = new Promise<never>((_resolve, reject) => {
        timer = setTimeout(() => reject(new Error("the engine did not answer in time")), Math.max(0, epochMs - Date.now()));
      });
      try {
        return await Promise.race([gateway.completeWork(request), silent]);
      } finally {
        clearTimeout(timer);
      }
    },
  };
}
