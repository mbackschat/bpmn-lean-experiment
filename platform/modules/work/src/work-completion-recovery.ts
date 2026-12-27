import type { WorkCompletionResult } from "@bpmn-lean/platform-contracts";

import type { StoredWorkCompletionAction } from "./work-contracts.js";
import type {
  WorkCompletionSubmission,
  WorkCompletionSubmissionRepository,
} from "./work-completion-submission.js";

export type WorkCompletionRecoveryRepository = WorkCompletionSubmissionRepository & Readonly<{
  getCompletionAction(actionId: string): Promise<StoredWorkCompletionAction | null>;
}>;

/**
 * Takes one retained action a submission further by its stored binding alone, for a user who may never ask again; `null`
 * when there is nothing to recover.
 *
 * An action that may have been sent is always sent again, since only the engine knows what became of it. A `reserved` one
 * was never sent. Its user asked for the completion, so recovery sends it, or the claim's place would stay taken; once the
 * claim has passed on, the submission leaves it as it is.
 */
export async function recoverCompletion(
  repository: WorkCompletionRecoveryRepository,
  submission: WorkCompletionSubmission,
  actionId: string,
): Promise<WorkCompletionResult | null> {
  const action = await repository.getCompletionAction(actionId);
  return action === null ? null : submission.advanceRetained(action);
}

export type WorkCompletionReconciliationOptions = Readonly<{
  repository: Readonly<{ listOpenCompletionActionIds(): Promise<readonly string[]> }>;
  mutations: Readonly<{ recoverCompletion(actionId: string): Promise<WorkCompletionResult | null> }>;
  outbox: Readonly<{ reconcileAll(): Promise<void> }>;
  /** Told why an action could not be recovered; the action stays as it is stored. */
  reportFailure: (error: unknown) => void;
  answerWaitMs?: number;
}>;

/** An engine without a Worker answers nobody, and a start must not wait for one. */
const defaultAnswerWaitMs = 10_000;

/** Recovers every open completion action of a local platform once, at its start, after the pending audit. */
export class WorkCompletionReconciliationService {
  constructor(private readonly options: WorkCompletionReconciliationOptions) {}

  /**
   * Sends all actions at once, so that a silent instance holds up no other, and waits a bounded time. An answer that
   * comes later is still recorded by the running server.
   */
  async reconcileAll(): Promise<void> {
    const { repository, mutations, outbox, reportFailure, answerWaitMs = defaultAnswerWaitMs } = this.options;
    await outbox.reconcileAll();
    const recovered = Promise.all((await repository.listOpenCompletionActionIds()).map(async (actionId) => {
      try {
        await mutations.recoverCompletion(actionId);
      } catch (error: unknown) {
        reportFailure(error);
      }
    }));
    let timer: ReturnType<typeof setTimeout> | undefined;
    const waited = new Promise<void>((resolve) => { timer = setTimeout(resolve, answerWaitMs); });
    try {
      await Promise.race([recovered, waited]);
    } finally {
      clearTimeout(timer);
    }
  }
}
