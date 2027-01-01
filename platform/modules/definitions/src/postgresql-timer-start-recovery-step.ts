import type { DefinitionTimerStartService } from "./definition-timer-start-service.js";
import { decodeDefinitionsRecoveryCandidateKey, DefinitionsRecoveryFamily } from "./postgresql-definitions-recovery-candidate-source.js";
import { isKnownLoss } from "./definition-timer-start-rules.js";
import { PostgresqlDefinitionsRecoveryStepKind, completeWithoutDatabaseChange } from "./postgresql-definitions-recovery-step.js";
import type { PostgresqlDefinitionsRecoveryStepResult } from "./postgresql-definitions-recovery-step.js";

/**
 * Orders and reads the timers of one process. The rows are written outside the fenced transaction, each only as it was read: the engine
 * refuses an order made on an older revision, so a Worker that lost its lease can do no harm.
 */
export class PostgresqlTimerStartRecoveryStep {
  constructor(private readonly timers: Pick<DefinitionTimerStartService, "neededBy" | "settle">) {}

  /** Also for an item of the registrations, whose key is the process as well: without its registration a version's timer does not begin. */
  async neededBy(itemKey: Uint8Array, isLeftBehind = false): Promise<number | null> {
    return await this.timers.neededBy(processOf(itemKey), isLeftBehind);
  }

  async prepare(itemKey: Uint8Array): Promise<PostgresqlDefinitionsRecoveryStepResult> {
    const processId = processOf(itemKey);
    try {
      await this.timers.settle(processId);
    } catch (error: unknown) {
      // Tried again for as long as the process has a timer, so the pause has to grow, which that of `Retry` does not.
      return { kind: PostgresqlDefinitionsRecoveryStepKind.Undecided, apply: async () => undefined, cause: isKnownLoss(error) ? null : { error } };
    }
    return completeWithoutDatabaseChange();
  }
}

function processOf(itemKey: Uint8Array): string {
  const candidate = decodeDefinitionsRecoveryCandidateKey(DefinitionsRecoveryFamily.TimerStart, itemKey);
  if (candidate.family !== DefinitionsRecoveryFamily.TimerStart) throw new TypeError("timer-start candidate family drifted");
  return candidate.processId;
}
