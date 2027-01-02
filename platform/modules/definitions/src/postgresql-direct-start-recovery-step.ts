import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import {
  ConfirmedProcessInstanceState,
} from "./confirmed-process-instance-contracts.js";
import type { DirectProcessInstanceHost, DirectProcessInstanceReadiness } from "./confirmed-process-instance-contracts.js";
import { isStarterLost } from "./confirmed-process-instance-values.js";
import {
  decodeDefinitionsRecoveryCandidateKey,
  DefinitionsRecoveryFamily,
} from "./postgresql-definitions-recovery-candidate-source.js";
import {
  failRecovery,
  PostgresqlDefinitionsRecoveryFailureCode,
  PostgresqlDefinitionsRecoveryFailureEvidence,
  PostgresqlDefinitionsRecoveryIntermediateResult,
  PostgresqlDefinitionsRecoveryStepKind,
  PostgresqlDefinitionsRecoveryStoredValueError,
  startGivenUp,
  undecided,
  completeWithoutDatabaseChange,
} from "./postgresql-definitions-recovery-step.js";
import type {
  PostgresqlDefinitionsRecoveryStepResult,
} from "./postgresql-definitions-recovery-step.js";
import {
  applyConfirmedRecoveryState,
  directReservation,
  readConfirmedRecoveryRecord,
} from "./postgresql-confirmed-process-instance-recovery-storage.js";

export type PostgresqlDirectStartRecoveryStepOptions = Readonly<{
  runtime: PostgresqlRuntime;
  host: DirectProcessInstanceHost;
}>;

/** Prepares one content-bound direct-start lifecycle step without redispatch. */
export class PostgresqlDirectStartRecoveryStep {
  readonly #options: PostgresqlDirectStartRecoveryStepOptions;

  constructor(options: PostgresqlDirectStartRecoveryStepOptions) {
    this.#options = options;
  }

  async prepare(itemKey: Uint8Array): Promise<PostgresqlDefinitionsRecoveryStepResult> {
    const candidate = decodeDefinitionsRecoveryCandidateKey(
      DefinitionsRecoveryFamily.DirectStart,
      itemKey,
    );
    if (candidate.family !== DefinitionsRecoveryFamily.DirectStart) {
      throw new TypeError("direct-start candidate family drifted");
    }
    let record;
    try {
      record = await readConfirmedRecoveryRecord(
        this.#options.runtime,
        candidate.processInstanceId,
        false,
      );
    } catch (error: unknown) {
      if (!(error instanceof PostgresqlDefinitionsRecoveryStoredValueError)) {
        throw error;
      }
      return failRecovery(
        PostgresqlDefinitionsRecoveryFailureCode.StoredCorruption,
        PostgresqlDefinitionsRecoveryFailureEvidence.StoredRow,
        { error },
      );
    }
    if (record === null) return completeWithoutDatabaseChange();
    switch (record.state) {
      case ConfirmedProcessInstanceState.Reserved:
        if (record.intent === null) {
          return failRecovery(
            PostgresqlDefinitionsRecoveryFailureCode.StoredCorruption,
            PostgresqlDefinitionsRecoveryFailureEvidence.RetainedIntent,
            null,
          );
        }
        return await this.#dispatch(record);
      case ConfirmedProcessInstanceState.Starting:
      case ConfirmedProcessInstanceState.Indeterminate:
        return await this.#observe(record);
      case ConfirmedProcessInstanceState.Confirmed:
      case ConfirmedProcessInstanceState.IntegrityFailure:
      case ConfirmedProcessInstanceState.AddressTaken:
      case ConfirmedProcessInstanceState.Deleted:
        return completeWithoutDatabaseChange();
      default:
        return assertNever(record.state);
    }
  }

  /** Whatever can fail without having sent the start runs before the fenced transition, which leaves the row `reserved`. */
  async #dispatch(
    record: NonNullable<Awaited<ReturnType<typeof readConfirmedRecoveryRecord>>>,
  ): Promise<PostgresqlDefinitionsRecoveryStepResult> {
    let readiness: DirectProcessInstanceReadiness;
    try {
      readiness = await this.#options.host.ready(directReservation(record));
    } catch (error: unknown) {
      return undecided({ error });
    }
    if (readiness.status === "undecided") return undecided();
    if (readiness.status !== "ready") return transition(record, ConfirmedProcessInstanceState.IntegrityFailure);
    const { start } = readiness;
    const starting = {
      ...structuredClone(record),
      state: ConfirmedProcessInstanceState.Starting,
    };
    return {
      kind: PostgresqlDefinitionsRecoveryStepKind.Intermediate,
      applyWhileOwned: async (session) =>
        await applyConfirmedRecoveryState(
            session,
            record,
            ConfirmedProcessInstanceState.Starting,
          )
          ? PostgresqlDefinitionsRecoveryIntermediateResult.Applied
          : PostgresqlDefinitionsRecoveryIntermediateResult.LeaseLost,
      continue: async () => {
        let result;
        try {
          result = await start();
        } catch (error: unknown) {
          return undecided({ error });
        }
        switch (result.status) {
          case "started":
            return transition(starting, ConfirmedProcessInstanceState.Confirmed, isStarterLost(result));
          case "addressTaken":
            return transition(starting, ConfirmedProcessInstanceState.AddressTaken);
          case "rejected":
          case "integrityFailure":
            return transition(starting, ConfirmedProcessInstanceState.IntegrityFailure);
          default:
            return assertNever(result);
        }
      },
    };
  }

  async #observe(
    record: NonNullable<Awaited<ReturnType<typeof readConfirmedRecoveryRecord>>>,
  ): Promise<PostgresqlDefinitionsRecoveryStepResult> {
    let description;
    try {
      description = await this.#options.host.describe(directReservation(record));
    } catch (error: unknown) {
      return undecided({ error });
    }
    switch (description.status) {
      case "matching":
        return transition(record, ConfirmedProcessInstanceState.Confirmed);
      case "pending":
      case "failing":
      case "unavailable":
        return undecided();
      case "notCommitted":
        return transition(record, ConfirmedProcessInstanceState.IntegrityFailure);
      case "missing":
        return record.state === ConfirmedProcessInstanceState.Starting
          ? undecided(null, async (session) => {
              await applyConfirmedRecoveryState(session, record, ConfirmedProcessInstanceState.Indeterminate);
            })
          : undecided();
      case "divergent":
        return transition(record, ConfirmedProcessInstanceState.AddressTaken);
      default:
        return assertNever(description.status);
    }
  }
}

function transition(
  record: NonNullable<Awaited<ReturnType<typeof readConfirmedRecoveryRecord>>>,
  next: typeof ConfirmedProcessInstanceState[
    keyof typeof ConfirmedProcessInstanceState
  ],
  losesStarter = false,
): PostgresqlDefinitionsRecoveryStepResult {
  const expected = structuredClone(record);
  return {
    kind: PostgresqlDefinitionsRecoveryStepKind.Complete,
    cause: null,
    apply: async (session) => {
      const applied = await applyConfirmedRecoveryState(session, expected, next, losesStarter);
      if (applied && (next === ConfirmedProcessInstanceState.IntegrityFailure || next === ConfirmedProcessInstanceState.AddressTaken)) return startGivenUp;
    },
  };
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported direct-start recovery variant: ${String(value)}`);
}
