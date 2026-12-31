import { recoverAtStart } from "@bpmn-lean/platform-recovery-runtime";
import type { StartRecoveryOptions } from "@bpmn-lean/platform-recovery-runtime";

import type { IncidentActionRepository } from "./incident-contracts.js";
import type { IncidentMutationService } from "./incident-mutation-service.js";
import type { IncidentActionRecoveryAttempt, IncidentActionRecoveryResult } from "./incident-mutation-service.js";

/** Takes the open actions further after a restart. */
export class IncidentActionReconciliationService {
  constructor(
    private readonly repository: IncidentActionRepository,
    private readonly mutations: IncidentMutationService,
  ) {}

  /** Recovers every open action of a local platform once, at its start, within a bounded wait, and delivers the events of all of them once. */
  async reconcileAll(options: StartRecoveryOptions): Promise<void> {
    await recoverAtStart(
      await this.repository.listReconciliableActionIds(options.reportFailure),
      (actionId) => this.mutations.reconcileRetained(actionId),
      options,
    );
    await this.mutations.deliverEvents();
  }

  /** Prepares one exact action step whose mutation remains behind the lease fence. */
  async reconcileAction(
    actionId: string,
    attempt: IncidentActionRecoveryAttempt,
  ): Promise<IncidentActionRecoveryResult> {
    return this.mutations.prepareRecoveryCandidate(actionId, attempt);
  }
}
