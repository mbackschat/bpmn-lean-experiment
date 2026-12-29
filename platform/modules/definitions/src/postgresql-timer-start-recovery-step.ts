import type { DefinitionTimerStartService } from "./definition-timer-start-service.js";
import { decodeDefinitionsRecoveryCandidateKey, DefinitionsRecoveryFamily } from "./postgresql-definitions-recovery-candidate-source.js";
import { completeWithoutDatabaseChange, retryHostUnavailable } from "./postgresql-definitions-recovery-step.js";
import type { PostgresqlDefinitionsRecoveryStepResult } from "./postgresql-definitions-recovery-step.js";

/**
 * Orders and reads the timers of one process. The rows are written outside the fenced transaction, each only as it was read: the engine
 * refuses an order made on an older revision, so a Worker that lost its lease can do no harm.
 */
export class PostgresqlTimerStartRecoveryStep {
  constructor(private readonly timers: Pick<DefinitionTimerStartService, "settle">) {}

  async prepare(itemKey: Uint8Array): Promise<PostgresqlDefinitionsRecoveryStepResult> {
    const candidate = decodeDefinitionsRecoveryCandidateKey(DefinitionsRecoveryFamily.TimerStart, itemKey);
    if (candidate.family !== DefinitionsRecoveryFamily.TimerStart) throw new TypeError("timer-start candidate family drifted");
    try {
      await this.timers.settle(candidate.processId);
    } catch (error: unknown) {
      return retryHostUnavailable({ error });
    }
    return completeWithoutDatabaseChange();
  }
}
