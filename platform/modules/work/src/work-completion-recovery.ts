import type { WorkCompletionResult } from "@bpmn-lean/platform-contracts";
import { deliverBesideAction, recoverAtStart } from "@bpmn-lean/platform-recovery-runtime";
import type { StartRecoveryOptions } from "@bpmn-lean/platform-recovery-runtime";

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

export type WorkCompletionReconciliationOptions = StartRecoveryOptions & Readonly<{
  repository: Readonly<{ listOpenCompletionActionIds(reportUnreadable: (error: unknown) => void): Promise<readonly string[]> }>;
  mutations: Readonly<{ recoverCompletion(actionId: string): Promise<WorkCompletionResult | null> }>;
  outbox: Readonly<{ reconcileAll(): Promise<void> }>;
}>;

/** Recovers every open completion action of a local platform once, at its start, after the pending audit. */
export class WorkCompletionReconciliationService {
  constructor(private readonly options: WorkCompletionReconciliationOptions) {}

  async reconcileAll(): Promise<void> {
    const { repository, mutations, outbox } = this.options;
    await deliverBesideAction(outbox, this.options.reportFailure);
    await recoverAtStart(
      await repository.listOpenCompletionActionIds(this.options.reportFailure),
      (actionId) => mutations.recoverCompletion(actionId),
      this.options,
    );
  }
}
