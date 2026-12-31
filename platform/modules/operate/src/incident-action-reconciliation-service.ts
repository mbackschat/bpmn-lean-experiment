import { isUnreadableAuditEvent } from "@bpmn-lean/platform-contracts";
import { recoverAtStart } from "@bpmn-lean/platform-recovery-runtime";
import type { StartRecoveryOptions } from "@bpmn-lean/platform-recovery-runtime";

import type { IncidentActionAuditOutboxService } from "./incident-audit-outbox-service.js";
import type { IncidentActionRepository } from "./incident-contracts.js";
import type { IncidentMutationService } from "./incident-mutation-service.js";
import type { IncidentActionRecoveryAttempt, IncidentActionRecoveryResult } from "./incident-mutation-service.js";

/** Replays pending audit first, then exact content-bound uncertain actions after restart. */
export class IncidentActionReconciliationService {
  constructor(
    private readonly repository: IncidentActionRepository,
    private readonly mutations: IncidentMutationService,
    private readonly outbox: Pick<IncidentActionAuditOutboxService, "reconcileAll">,
  ) {}

  /** Recovers every open action of a local platform once, at its start, within a bounded wait. */
  async reconcileAll(options: StartRecoveryOptions): Promise<void> {
    // No action is sent before its earlier events are delivered, so the open ones wait for a later start.
    if (!await this.#deliver()) return;
    await recoverAtStart(
      await this.repository.listReconciliableActionIds(options.reportFailure),
      (actionId) => this.mutations.reconcileRetained(actionId),
      options,
    );
    await this.#deliver();
  }

  /** Whether every event is delivered. False where one cannot be read; the outbox itself tells which. */
  async #deliver(): Promise<boolean> {
    try {
      await this.outbox.reconcileAll();
      return true;
    } catch (error: unknown) {
      if (!isUnreadableAuditEvent(error)) throw error;
      return false;
    }
  }

  /** Prepares one exact action step whose mutation remains behind the lease fence. */
  async reconcileAction(
    actionId: string,
    attempt: IncidentActionRecoveryAttempt,
  ): Promise<IncidentActionRecoveryResult> {
    return this.mutations.prepareRecoveryCandidate(actionId, attempt);
  }
}
