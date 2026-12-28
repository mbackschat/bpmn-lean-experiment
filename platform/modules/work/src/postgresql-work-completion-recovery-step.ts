import {
  answerWithinAttempt,
  leaseFencedDatabase,
  RecoveryHandlerOutcomeKind,
  RecoveryLeaseLostError,
} from "@bpmn-lean/platform-recovery-runtime";
import type {
  RecoveryCause,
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
import { submissionOwnedMs, WorkRepositoryIntegrityError, WorkRepositoryStoredValueError } from "./work-contracts.js";
import type { WorkAuditEventFactory } from "./work-contracts.js";

export type PostgresqlWorkCompletionRecoveryStepOptions = Readonly<{
  runtime: RecoveryDatabase;
  gateway: WorkCompletionGateway;
  auditEvents: WorkAuditEventFactory;
  /**
   * The transitions over one attempt's database, by default the ones the server's requests use, which leave a submission
   * to the process that began it for `submissionOwnedMs`: its user may have sent a listed action again before its turn.
   */
  repository?: (database: RecoveryDatabase) => WorkCompletionRecoveryRepository;
}>;

/** Why a completion action is given up whose stored rows contradict each other or cannot be read. */
export const workCompletionIntegrityReason = "work-completion-integrity";

/** Takes one open completion action a submission further under its lease, in a platform that several servers share. */
export class PostgresqlWorkCompletionRecoveryStep {
  constructor(private readonly options: PostgresqlWorkCompletionRecoveryStepOptions) {}

  async handle(
    lease: Pick<RecoveryLease, "itemKey">,
    context: Pick<RecoveryHandlerContext, "applyWhileOwned" | "deadlineEpochMs">,
  ): Promise<RecoveryHandlerOutcome> {
    const { runtime, gateway, auditEvents } = this.options;
    const actionId = decodePostgresqlWorkText(Buffer.from(lease.itemKey), "Work completion candidate key");
    const database = leaseFencedDatabase(runtime, context);
    const repository = this.options.repository?.(database) ?? new PostgresqlWorkRepository(database, submissionOwnedMs);
    let cause: RecoveryCause = null;
    const submission = new WorkCompletionSubmission({
      repository,
      gateway: {
        completeWork: (request, sendBeforeEpochMs) => answerWithinAttempt(
          (waitsUntilEpochMs) => gateway.completeWork(request, Math.min(waitsUntilEpochMs, sendBeforeEpochMs)), context),
        readWorkDetail: (request) => answerWithinAttempt(() => gateway.readWorkDetail(request), context),
      },
      auditEvents,
      // The `work.audit` family delivers what the transitions leave in the outbox.
      outbox: { reconcileAll: async () => undefined },
      reportFailure: (error) => { cause ??= { error }; },
    });
    try {
      const result = await recoverCompletion(repository, submission, actionId);
      return result?.state === "indeterminate" ? { kind: RecoveryHandlerOutcomeKind.Undecided, cause } : { ...nothingLeft, cause };
    } catch (error: unknown) {
      if (error instanceof RecoveryLeaseLostError) return { ...nothingLeft, cause };
      if (error instanceof WorkCompletionIntegrityError || error instanceof WorkRepositoryIntegrityError ||
          error instanceof WorkRepositoryStoredValueError) {
        return {
          kind: RecoveryHandlerOutcomeKind.Fail,
          cause: { error },
          failureCode: workCompletionIntegrityReason,
          failureEvidence: new TextEncoder().encode(JSON.stringify([error.name, error.message.slice(0, 500)])),
        };
      }
      throw error;
    }
  }
}

const nothingLeft = {
  kind: RecoveryHandlerOutcomeKind.Complete,
  apply: async () => undefined,
  cause: null,
} as const satisfies RecoveryHandlerOutcome;
