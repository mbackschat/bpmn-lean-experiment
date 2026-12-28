import { UnreadCause } from "@bpmn-lean/platform-contracts";
import type { PublicIncident } from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRuntime,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";
import { answerWithinAttempt } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryCause, RecoveryHandlerContext } from "@bpmn-lean/platform-recovery-runtime";

import type { IncidentOperationsGateway } from "./incident-contracts.js";
import { snapshotObservationResult } from "./incident-values.js";
import {
  decodeOperateRecoveryCandidateKey,
} from "./postgresql-operate-recovery-candidates.js";
import {
  PostgresqlOperateRecoveryFailureCode,
  PostgresqlOperateRecoveryFailureEvidence,
  PostgresqlOperateRecoveryRetryReason,
  PostgresqlOperateRecoveryStepKind,
  undecided,
} from "./postgresql-operate-recovery-step.js";
import type {
  PostgresqlOperateRecoveryStepResult,
} from "./postgresql-operate-recovery-step.js";
import {
  PostgresqlIncidentSnapshotStoredValueError,
  recordUnansweredIncidentSnapshotItem,
} from "./postgresql-incident-snapshot-generation.js";
import {
  applyPreparedIncidentSnapshot,
  IncidentSnapshotObservationKind,
  readPreparedIncidentSnapshotItem,
} from "./postgresql-incident-snapshot-storage.js";
import type {
  PreparedIncidents,
  PreparedIncidentSnapshotItem,
} from "./postgresql-incident-snapshot-storage.js";

export type PostgresqlIncidentSnapshotRecoveryStepOptions = Readonly<{
  runtime: PostgresqlRuntime;
  gateway: Pick<IncidentOperationsGateway, "observeIncidents">;
  maxIncidentsPerProcess: number;
}>;

const noIncidents: PreparedIncidents = { incidents: [], unsupportedIncidents: [], heldSteps: [], untakenSteps: null };

/**
 * Observes one Process outside PostgreSQL and leaves every durable write behind the fence.
 *
 * An unreadable answer is an answer: it settles the item, and the next generation asks again. Without an answer the item
 * is undecided, so it is asked less and less often. Either way the list does not wait for the instance for good.
 */
export class PostgresqlIncidentSnapshotRecoveryStep {
  readonly #options: PostgresqlIncidentSnapshotRecoveryStepOptions;

  constructor(options: PostgresqlIncidentSnapshotRecoveryStepOptions) {
    requireCeiling(options.maxIncidentsPerProcess);
    this.#options = options;
  }

  /** `attempt` bounds the question, so that a silent instance leaves time to write down its silence. */
  async prepare(
    candidateKey: Uint8Array,
    attempt: Pick<RecoveryHandlerContext, "deadlineEpochMs">,
  ): Promise<PostgresqlOperateRecoveryStepResult> {
    const processInstanceId = decodeOperateRecoveryCandidateKey(candidateKey);
    let prepared: PreparedIncidentSnapshotItem | null;
    try {
      prepared = await readPreparedIncidentSnapshotItem(
        this.#options.runtime,
        processInstanceId,
      );
    } catch (error: unknown) {
      return error instanceof PostgresqlIncidentSnapshotStoredValueError
        ? failStored(error)
        : retryUnavailable(error);
    }
    if (prepared === null) return completeWithoutChange();
    if (prepared.currentRegistration.observation === "closed") {
      return complete(
        prepared,
        IncidentSnapshotObservationKind.RetainedClosed,
        noIncidents,
        this.#options.maxIncidentsPerProcess,
        false,
        null,
      );
    }

    const { locator } = prepared.currentRegistration;
    const unreadable = (error: unknown) =>
      complete(prepared, IncidentSnapshotObservationKind.Unreadable, noIncidents, this.#options.maxIncidentsPerProcess, true, { error });
    let result: unknown;
    try {
      result = await answerWithinAttempt(
        async () => await this.#options.gateway.observeIncidents({ locator, hostingProcessInstanceId: processInstanceId }),
        attempt,
      );
    } catch (error: unknown) {
      return unanswered(prepared, UnreadCause.Unanswered, { error });
    }
    let observation;
    try {
      observation = snapshotObservationResult(result, processInstanceId);
    } catch (error: unknown) {
      return unreadable(error);
    }
    switch (observation.status) {
      case "unknown":
        return unanswered(prepared, UnreadCause.Unknown, null);
      case "unavailable":
        return unanswered(prepared, UnreadCause.Unanswered, null);
      case "unreadable":
        return unreadable(observation.cause);
      case "closed":
        return complete(
          prepared,
          IncidentSnapshotObservationKind.Closed,
          noIncidents,
          this.#options.maxIncidentsPerProcess,
          true,
          null,
        );
      case "observed": {
        const { unsupportedIncidents, heldSteps, untakenSteps } = observation;
        if (observation.incidents.length + unsupportedIncidents.length + heldSteps.length > this.#options.maxIncidentsPerProcess) {
          return unreadable(new RangeError("the instance has more incidents and held steps than its ceiling allows"));
        }
        const incidents: PublicIncident[] = observation.incidents.map((published) => ({
          hostingInstance: structuredClone(prepared.currentRegistration.instance),
          incident: structuredClone(published.incident),
          availableInteractions: structuredClone(published.interactions),
        }));
        return complete(
          prepared,
          IncidentSnapshotObservationKind.Observed,
          { incidents, unsupportedIncidents, heldSteps, untakenSteps },
          this.#options.maxIncidentsPerProcess,
          true,
          null,
        );
      }
    }
  }
}

function complete(
  preparedValue: PreparedIncidentSnapshotItem,
  kind: IncidentSnapshotObservationKind,
  incidentsValue: PreparedIncidents,
  ceiling: number,
  productObservationContributed: boolean,
  cause: RecoveryCause,
): PostgresqlOperateRecoveryStepResult {
  const prepared = structuredClone(preparedValue);
  const incidents = structuredClone(incidentsValue);
  return {
    kind: PostgresqlOperateRecoveryStepKind.Complete,
    cause,
    apply: async (session: PostgresqlSession) => {
      await applyPreparedIncidentSnapshot(
        session,
        prepared,
        kind,
        incidents,
        ceiling,
        productObservationContributed,
      );
    },
  };
}

function completeWithoutChange(): PostgresqlOperateRecoveryStepResult {
  return {
    kind: PostgresqlOperateRecoveryStepKind.Complete,
    cause: null,
    apply: async () => undefined,
  };
}

function retryUnavailable(error: unknown): PostgresqlOperateRecoveryStepResult {
  return {
    kind: PostgresqlOperateRecoveryStepKind.Retry,
    reason: PostgresqlOperateRecoveryRetryReason.GatewayUnavailable,
    cause: { error },
  };
}

function failStored(error: unknown): PostgresqlOperateRecoveryStepResult {
  return {
    kind: PostgresqlOperateRecoveryStepKind.Fail,
    code: PostgresqlOperateRecoveryFailureCode.StoredCorruption,
    evidence: PostgresqlOperateRecoveryFailureEvidence.RegistrationAndProjection,
    cause: { error },
  };
}

function unanswered(
  { generation, populationOrdinal }: PreparedIncidentSnapshotItem,
  mark: typeof UnreadCause.Unanswered | typeof UnreadCause.Unknown,
  cause: RecoveryCause,
): PostgresqlOperateRecoveryStepResult {
  return undecided(cause, async (session) => {
    await recordUnansweredIncidentSnapshotItem(session, generation, populationOrdinal, mark);
  });
}

function requireCeiling(value: number): void {
  if (!Number.isSafeInteger(value) || value < 1) {
    throw new TypeError("incident snapshot per-Process ceiling must be a positive safe integer");
  }
}
