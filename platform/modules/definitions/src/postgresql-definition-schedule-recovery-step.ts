import { isDeepStrictEqual } from "node:util";

import { DefinitionArtifactIntegrityError } from "./contracts.js";
import { readRetainedDefinitionSource } from "./definition-artifacts.js";
import type { RetainedDefinitionSource } from "./definition-artifacts.js";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import type { ExactArtifactStore } from "./contracts.js";
import {
  DefinitionScheduleHostPhase,
  DefinitionScheduleNotInForceError,
  DefinitionScheduleState,
  definitionScheduleIdTaken,
  definitionScheduleUnconfirmed,
  definitionScheduleUnserved,
} from "./definition-schedule-contracts.js";
import type {
  DefinitionScheduleHost,
  DefinitionScheduleHostRequest,
  DefinitionScheduleHostResult,
  DefinitionScheduleRecord,
  DefinitionScheduleTransition,
} from "./definition-schedule-contracts.js";
import { isTerminalSchedule } from "./definition-schedule-values.js";
import { toPublicDefinition } from "./definition-public-values.js";
import {
  decodeDefinitionsRecoveryCandidateKey,
  DefinitionsRecoveryFamily,
} from "./postgresql-definitions-recovery-candidate-source.js";
import {
  completeWithoutDatabaseChange,
  failRecovery,
  PostgresqlDefinitionsRecoveryFailureCode,
  PostgresqlDefinitionsRecoveryFailureEvidence,
  PostgresqlDefinitionsRecoveryStepKind,
  PostgresqlDefinitionsRecoveryStoredValueError,
  undecided,
} from "./postgresql-definitions-recovery-step.js";
import type {
  PostgresqlDefinitionsRecoveryStepResult,
} from "./postgresql-definitions-recovery-step.js";
import {
  applyDefinitionScheduleRecovery,
  readDefinitionScheduleRecoveryRecord,
} from "./postgresql-definition-schedule-recovery-storage.js";

export type PostgresqlDefinitionScheduleRecoveryStepOptions = Readonly<{
  runtime: PostgresqlRuntime;
  artifacts: ExactArtifactStore;
  host: Pick<DefinitionScheduleHost, "createOrCompare" | "inspect" | "pause" | "hold" | "delete">;
}>;

/** How long before a planned start is due the engine is asked once more at the latest, so that one that is back by then still gets it. */
const beforeDateMs = 10_000;

/** Prepares one bounded Schedule lifecycle step and defers every write to its fence. */
export class PostgresqlDefinitionScheduleRecoveryStep {
  readonly #options: PostgresqlDefinitionScheduleRecoveryStepOptions;

  constructor(options: PostgresqlDefinitionScheduleRecoveryStepOptions) {
    this.#options = options;
  }

  /** `askAgainBy` is told the time after which no pause may end (`RecoveryHandlerContext`). */
  async prepare(itemKey: Uint8Array, { askAgainBy }: Readonly<{ askAgainBy?: (epochMs: number) => void }> = {}): Promise<PostgresqlDefinitionsRecoveryStepResult> {
    const candidate = decodeDefinitionsRecoveryCandidateKey(
      DefinitionsRecoveryFamily.Schedule,
      itemKey,
    );
    if (candidate.family !== DefinitionsRecoveryFamily.Schedule) {
      throw new TypeError("Schedule candidate family drifted");
    }
    let record;
    try {
      record = await readDefinitionScheduleRecoveryRecord(
        this.#options.runtime,
        candidate.reference,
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
    const dueAtMs = Date.parse(record.dueAt);
    if (Date.now() < dueAtMs && !isTerminalSchedule(record.state)) askAgainBy?.(dueAtMs - beforeDateMs);
    switch (record.state) {
      case DefinitionScheduleState.Creating:
        return apply(record, { state: DefinitionScheduleState.CreatingHost });
      case DefinitionScheduleState.CreatingHost:
        return await this.#observe(record, "createOrCompare", false);
      case DefinitionScheduleState.Scheduled:
        return await this.#observe(record, "inspect", false);
      case DefinitionScheduleState.Cancelling:
        return record.cancellationOrigin === null
          ? failRecovery(
              PostgresqlDefinitionsRecoveryFailureCode.StoredCorruption,
              PostgresqlDefinitionsRecoveryFailureEvidence.Lifecycle,
              null,
            )
          : await this.#observe(
              record,
              record.cancellationOrigin === DefinitionScheduleState.CreatingHost ? "hold" : "pause",
              true,
            );
      case DefinitionScheduleState.Started:
        return await this.#finish(record, true);
      case DefinitionScheduleState.Refused:
      case DefinitionScheduleState.Missed:
      case DefinitionScheduleState.Cancelled:
        return await this.#finish(record, false);
      default:
        return assertNever(record.state);
    }
  }

  async #observe(
    record: DefinitionScheduleRecord,
    operation: "createOrCompare" | "inspect" | "pause" | "hold",
    expectPaused: boolean,
  ): Promise<PostgresqlDefinitionsRecoveryStepResult> {
    const request = await this.#request(record);
    if (isFailure(request)) return request;
    const [answer] = await Promise.allSettled([this.#options.host[operation](request)]);
    const unanswered = answer.status === "rejected" ? { error: answer.reason } : null;
    const current = await readDefinitionScheduleRecoveryRecord(this.#options.runtime, record.reference, false);
    if (current === null || isTerminalSchedule(current.state)) {
      // The row was perhaps cleaned up or taken away before this call created a Schedule, answered or not, whether that is
      // recorded yet or not; nobody else would remove it, and Temporal keeps a paused one for good.
      try {
        await this.#options.host.delete(request);
      } catch (error: unknown) {
        return undecided({ error: unanswered === null ? error : new AggregateError([unanswered.error, error]) });
      }
    }
    // A failure is recorded for good, unlike a change, which its fence compares with the row: the row may be another since
    // the call, and the answer then says nothing against it.
    if (!isDeepStrictEqual(current, record)) {
      return { kind: PostgresqlDefinitionsRecoveryStepKind.Complete, apply: async () => undefined, cause: unanswered };
    }
    return answer.status === "rejected" ? undecided(unanswered) : applyHostResult(record, answer.value, expectPaused);
  }

  async #finish(
    record: DefinitionScheduleRecord,
    confirmStarted: boolean,
  ): Promise<PostgresqlDefinitionsRecoveryStepResult> {
    const confirmation = confirmStarted ? this.#confirmation(record) : null;
    if (record.cleanupComplete) {
      return confirmation === null
        ? completeWithoutDatabaseChange()
        : apply(record, null, confirmation);
    }
    const request = await this.#request(record);
    if (isFailure(request)) return request;
    try {
      // A stopped Schedule stays until no create still under way could make one that fires; a later step asks again.
      if (!await this.#options.host.delete(request)) return undecided();
    } catch (error: unknown) {
      return undecided({ error });
    }
    return apply(
      record,
      { state: record.state, cleanupComplete: true },
      confirmation,
    );
  }

  async #request(
    record: DefinitionScheduleRecord,
  ): Promise<DefinitionScheduleHostRequest | PostgresqlDefinitionsRecoveryStepResult> {
    let retained: RetainedDefinitionSource;
    try {
      retained = await readRetainedDefinitionSource(this.#options.artifacts, record.definition);
    } catch (error: unknown) {
      if (!(error instanceof DefinitionArtifactIntegrityError)) throw error;
      return failRecovery(PostgresqlDefinitionsRecoveryFailureCode.MissingArtifact, PostgresqlDefinitionsRecoveryFailureEvidence.Artifact, { error });
    }
    return {
      ...retained,
      definition: structuredClone(record.definition),
      timerStart: { ...record.timerStart },
      dueAt: record.dueAt,
      processInstanceId: record.identity.processInstanceId,
      hostScheduleId: record.identity.hostScheduleId,
    };
  }

  #confirmation(record: DefinitionScheduleRecord) {
    if (record.processLocator === null) {
      throw new TypeError("started Schedule has no opaque Process locator");
    }
    return {
      instance: {
        processInstanceId: record.identity.processInstanceId,
        definition: toPublicDefinition(record.definition),
      },
      locator: record.processLocator,
    };
  }
}

function applyHostResult(
  record: DefinitionScheduleRecord,
  result: DefinitionScheduleHostResult,
  expectPaused: boolean,
): PostgresqlDefinitionsRecoveryStepResult {
  switch (result.phase) {
    case DefinitionScheduleHostPhase.Unserved:
      return undecided({ error: new DefinitionScheduleNotInForceError(record, definitionScheduleUnserved) });
    case DefinitionScheduleHostPhase.IdTaken:
      return undecided({ error: new DefinitionScheduleNotInForceError(record, definitionScheduleIdTaken) });
    case DefinitionScheduleHostPhase.OutcomeUnknown: {
      const diagnosis = result.firingFailed ? FailureDiagnosis.PlannedStartFailed : FailureDiagnosis.PlannedStartForgotten;
      return failRecovery(
        PostgresqlDefinitionsRecoveryFailureCode.HostIntegrityFailure,
        PostgresqlDefinitionsRecoveryFailureEvidence.HostResult,
        { error: new DiagnosedFailure(diagnosis, { processInstanceId: record.identity.processInstanceId }) },
      );
    }
    case DefinitionScheduleHostPhase.IntegrityFailure:
      return unconfirmed(record);
    case DefinitionScheduleHostPhase.Pending:
      if (result.paused !== expectPaused) {
        return unconfirmed(record);
      }
      if (expectPaused) {
        return apply(record, { state: DefinitionScheduleState.Cancelled });
      }
      // It fires or is missed within minutes, so until then it is asked for at each poll.
      return record.state === DefinitionScheduleState.CreatingHost
        ? apply(record, { state: DefinitionScheduleState.Scheduled })
        : completeWithoutDatabaseChange();
    case DefinitionScheduleHostPhase.Firing:
      if (result.paused !== expectPaused) {
        return unconfirmed(record);
      }
      // The action won any cancellation; the row keeps its state until the engine answers the firing, which takes as long as no
      // Worker of the engine runs.
      return record.state === DefinitionScheduleState.CreatingHost
        ? apply(record, { state: DefinitionScheduleState.Scheduled })
        : undecided();
    case DefinitionScheduleHostPhase.Refused:
      if (!isIdentity(result.code)) {
        return unconfirmed(record);
      }
      return apply(record, { state: DefinitionScheduleState.Refused, refusalCode: result.code });
    case DefinitionScheduleHostPhase.Started:
      if (!isIdentity(result.processLocator) || result.processInstanceId !== record.identity.processInstanceId) {
        return unconfirmed(record);
      }
      return apply(record, {
        state: DefinitionScheduleState.Started,
        processLocator: result.processLocator,
      });
    case DefinitionScheduleHostPhase.Missed:
      return apply(record, { state: DefinitionScheduleState.Missed });
    default:
      return assertNever(result);
  }
}

function unconfirmed(record: DefinitionScheduleRecord): PostgresqlDefinitionsRecoveryStepResult {
  return failRecovery(
    PostgresqlDefinitionsRecoveryFailureCode.HostIntegrityFailure,
    PostgresqlDefinitionsRecoveryFailureEvidence.HostResult,
    { error: new DefinitionScheduleNotInForceError(record, definitionScheduleUnconfirmed) },
  );
}

function apply(
  record: DefinitionScheduleRecord,
  transition: DefinitionScheduleTransition | null,
  confirmation: Parameters<typeof applyDefinitionScheduleRecovery>[3] = null,
): PostgresqlDefinitionsRecoveryStepResult {
  const expected = structuredClone(record);
  const publication = confirmation === null ? null : structuredClone(confirmation);
  return {
    kind: PostgresqlDefinitionsRecoveryStepKind.Complete,
    cause: null,
    apply: async (session) => {
      await applyDefinitionScheduleRecovery(
        session,
        expected,
        transition,
        publication,
      );
    },
  };
}

function isFailure(
  value: DefinitionScheduleHostRequest | PostgresqlDefinitionsRecoveryStepResult,
): value is PostgresqlDefinitionsRecoveryStepResult {
  return "kind" in value;
}

function isIdentity(value: string): boolean {
  return value.length > 0 && value.isWellFormed();
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported Schedule recovery variant: ${String(value)}`);
}
