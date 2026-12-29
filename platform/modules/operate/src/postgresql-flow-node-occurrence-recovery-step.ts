import {
  decodeFlowNodeOccurrencePublicationResult,
  DiagnosedFailure,
  EnginePopulationLook,
  FailureDiagnosis,
  FlowNodeOccurrencePublicationResultKind,
} from "@bpmn-lean/platform-contracts";
import type {
  FlowNodeOccurrencePage,
} from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";

import { tellsWhatIsGone } from "./engine-population.js";
import type { EnginePopulationService } from "./engine-population.js";
import { isFinal } from "./execution-publication-projection.js";
import {
  applyFlowNodeOccurrencePage,
  createEmptyFlowNodeOccurrenceProjection,
  FlowNodeOccurrenceProjectionStatus,
  FlowNodeOccurrenceStoredValueError,
  isFinalWith,
  occurrenceIdentityFromRegistration,
} from "./flow-node-occurrence-projection.js";
import type {
  FlowNodeOccurrenceGateway,
  FlowNodeOccurrenceProjectionImage,
} from "./flow-node-occurrence-projection.js";
import {
  hasReadyExecutionAuthority,
  readPostgresqlOccurrenceSnapshot,
} from "./flow-node-occurrence-storage.js";
import type {
  PostgresqlOccurrenceSnapshot,
} from "./flow-node-occurrence-storage.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import { lockEnginePopulation } from "./postgresql-engine-population-repository.js";
import { decodeOperateRecoveryCandidateKey } from "./postgresql-operate-recovery-candidates.js";
import { applyPreparedFlowNodeOccurrencePage, markFlowNodeOccurrences } from "./postgresql-flow-node-occurrence-recovery-storage.js";
import {
  completeWithoutDatabaseChange,
  fail,
  PostgresqlOperateRecoveryFailureCode,
  PostgresqlOperateRecoveryFailureEvidence,
  PostgresqlOperateRecoveryRetryReason,
  PostgresqlOperateRecoveryStepKind,
  retry,
  undecided,
} from "./postgresql-operate-recovery-step.js";
import type { PostgresqlOperateRecoveryStepResult } from "./postgresql-operate-recovery-step.js";

/** Dependencies for preparing one lease-fenced flow-node occurrence recovery step. */
export type PostgresqlFlowNodeOccurrenceRecoveryStepOptions = Readonly<{
  /** Caller-owned runtime used only for the coherent E1/occurrence preparation read. */
  runtime: PostgresqlRuntime;
  /** Product 1 occurrence gateway invoked outside the PostgreSQL lease transaction. */
  gateway: FlowNodeOccurrenceGateway;
  /** Looks for the engine of the store where the steps of an ended instance are gone; without it nothing is given up. */
  population?: Pick<EnginePopulationService, "look">;
}>;

/**
 * Prepares one occurrence page only after reading its retained E1 authority coherently.
 *
 * E1 is the authority for which semantic revisions may exist. While retained E1 is not complete, or
 * the producer's occurrence page is ahead of it, the step retries until E1 recovery catches up instead
 * of accepting an occurrence the platform cannot yet corroborate. Neither is ever a failure: a failed
 * lease is not claimed again. Preparation performs no durable mutation or
 * gateway call inside a transaction. A Complete result carries the sole apply callback, which the
 * recovery loop invokes under the current lease token and which revalidates the exact retained image.
 */
export class PostgresqlFlowNodeOccurrenceRecoveryStep {
  readonly #options: PostgresqlFlowNodeOccurrenceRecoveryStepOptions;

  constructor(options: PostgresqlFlowNodeOccurrenceRecoveryStepOptions) {
    this.#options = options;
  }

  async prepare(
    candidateKey: Uint8Array,
  ): Promise<PostgresqlOperateRecoveryStepResult> {
    const processInstanceId = decodeOperateRecoveryCandidateKey(candidateKey);
    let snapshot: PostgresqlOccurrenceSnapshot | null;
    try {
      snapshot = await readPostgresqlOccurrenceSnapshot(
        this.#options.runtime,
        processInstanceId,
      );
    } catch (error: unknown) {
      if (isStoredValueFailure(error)) {
        return fail(
          PostgresqlOperateRecoveryFailureCode.StoredCorruption,
          PostgresqlOperateRecoveryFailureEvidence.RegistrationAndProjection,
          { error },
        );
      }
      throw error;
    }
    if (snapshot === null) {
      return completeWithoutDatabaseChange();
    }
    if (snapshot.occurrence?.status === FlowNodeOccurrenceProjectionStatus.Lost) return completeWithoutDatabaseChange();
    if (!hasReadyExecutionAuthority(snapshot)) {
      return retry(PostgresqlOperateRecoveryRetryReason.ExecutionAuthorityNotReady, null);
    }
    if (snapshot.occurrence?.status === FlowNodeOccurrenceProjectionStatus.Gap) {
      return fail(
        PostgresqlOperateRecoveryFailureCode.ProducerGap,
        PostgresqlOperateRecoveryFailureEvidence.RegistrationAndProjection,
        null,
      );
    }
    return await this.#preparePage(snapshot);
  }

  async #preparePage(
    snapshotValue: PostgresqlOccurrenceSnapshot & Readonly<{
      execution: NonNullable<PostgresqlOccurrenceSnapshot["execution"]>;
    }>,
  ): Promise<PostgresqlOperateRecoveryStepResult> {
    const snapshot = structuredClone(snapshotValue);
    const identity = occurrenceIdentityFromRegistration(snapshot.registration);
    const afterRevision = snapshot.occurrence?.headRevision ?? 0;
    let observed: unknown;
    try {
      observed = await this.#options.gateway.observe({
        locator: snapshot.registration.locator,
        definition: identity.definition,
        processInstanceId: identity.processInstanceId,
        afterRevision,
        limit: 100,
      });
    } catch (error: unknown) {
      return retry(PostgresqlOperateRecoveryRetryReason.GatewayUnavailable, { error });
    }
    let result;
    try {
      result = decodeFlowNodeOccurrencePublicationResult(observed, {
        ...identity,
        afterRevision,
        limit: 100,
      });
    } catch (error: unknown) {
      return fail(
        PostgresqlOperateRecoveryFailureCode.DecoderDivergence,
        PostgresqlOperateRecoveryFailureEvidence.ProducerResult,
        { error },
      );
    }
    // Nothing is left to learn of them: they are whole, or known to be readable no more, and Temporal deletes the instance later.
    const settled = snapshot.occurrence?.status === FlowNodeOccurrenceProjectionStatus.EndedOutside ||
      isFinalWith(snapshot.occurrence, snapshot.execution);
    switch (result.kind) {
      case FlowNodeOccurrencePublicationResultKind.Available:
        return prepareAvailable(
          snapshot.registration,
          snapshot.execution,
          snapshot.occurrence,
          structuredClone(result.page),
        );
      case FlowNodeOccurrencePublicationResultKind.Unavailable:
        if (result.paused !== undefined) return undecided(null);
        if (result.stopped === undefined) return retry(PostgresqlOperateRecoveryRetryReason.GatewayUnavailable, null);
        return settled
          ? undecided(null)
          : undecided(null, async (session) => {
              await markFlowNodeOccurrences(session, snapshot.registration, snapshot.occurrence, FlowNodeOccurrenceProjectionStatus.EndedOutside);
            });
      case FlowNodeOccurrencePublicationResultKind.Gap:
        // The execution was read further, or its own step enters the gap: here only the occurrences stop.
        return {
          kind: PostgresqlOperateRecoveryStepKind.Complete,
          cause: null,
          apply: async (session) => {
            await markFlowNodeOccurrences(session, snapshot.registration, snapshot.occurrence, FlowNodeOccurrenceProjectionStatus.Lost);
          },
        };
      case FlowNodeOccurrencePublicationResultKind.NotFound:
        // Of an instance that is not read to its end the step of the execution tells it.
        return settled || !isFinal(snapshot.execution) ? undecided(null) : await this.#gone(snapshot);
      case FlowNodeOccurrencePublicationResultKind.IntegrityFailure:
        return fail(
          PostgresqlOperateRecoveryFailureCode.ImpossibleAuthority,
          PostgresqlOperateRecoveryFailureEvidence.ProducerResult,
          null,
        );
    }
  }

  /**
   * The instance ended and Temporal does not know it, though its steps are not whole. Nobody can release one whose end is known, so its
   * steps are given up here. A Worker connected to another server gets the same answer: therefore this one looks for the engine, and the
   * steps are only lost if that engine has been found for long enough at the moment they are marked.
   */
  async #gone({ registration, occurrence }: PostgresqlOccurrenceSnapshot): Promise<PostgresqlOperateRecoveryStepResult> {
    const { processInstanceId } = registration.instance;
    const cause = (diagnosis: FailureDiagnosis) => ({ error: new DiagnosedFailure(diagnosis, { processInstanceId }) });
    const found = await this.#options.population?.look();
    if (found?.look !== EnginePopulationLook.Same || found.known === null) return undecided(cause(FailureDiagnosis.ExecutionHistoryUnknown));
    const { firstRunId } = found.known;
    // The cause is told before the store decides whether the steps are marked, so it fits both.
    return undecided(cause(FailureDiagnosis.StepHistoryUnknown), async (session) => {
      const { known, nowEpochMs } = await lockEnginePopulation(session);
      if (!tellsWhatIsGone(known, firstRunId, nowEpochMs)) return;
      await markFlowNodeOccurrences(session, registration, occurrence, FlowNodeOccurrenceProjectionStatus.Lost);
    });
  }
}

function isStoredValueFailure(error: unknown): boolean {
  return error instanceof FlowNodeOccurrenceStoredValueError;
}

function prepareAvailable(
  registration: OperateProcessRegistration,
  execution: NonNullable<PostgresqlOccurrenceSnapshot["execution"]>,
  image: FlowNodeOccurrenceProjectionImage | null,
  page: FlowNodeOccurrencePage,
): PostgresqlOperateRecoveryStepResult {
  if (page.headRevision > execution.headRevision) {
    // Producer occurrence publication may race ahead of retained E1. This is convergence lag, not a
    // producer gap: E1 recovery must establish the authority before this page can be applied.
    return retry(PostgresqlOperateRecoveryRetryReason.ExecutionAuthorityNotReady, null);
  }
  const prior = image ?? createEmptyFlowNodeOccurrenceProjection(
    occurrenceIdentityFromRegistration(registration),
  );
  try {
    // Retained E1 may legitimately be ahead of this occurrence page. The fold still requires exact
    // overlap and forbids the occurrence page itself from advancing beyond E1 authority.
    applyFlowNodeOccurrencePage(prior, page, execution, "mayBeAhead");
  } catch (error: unknown) {
    return fail(
      PostgresqlOperateRecoveryFailureCode.ChangedOverlap,
      PostgresqlOperateRecoveryFailureEvidence.PreparedPage,
      { error },
    );
  }
  return {
    kind: PostgresqlOperateRecoveryStepKind.Complete,
    cause: null,
    apply: async (session) => {
      await applyPreparedFlowNodeOccurrencePage(
        session,
        registration,
        image,
        page,
      );
    },
  };
}
