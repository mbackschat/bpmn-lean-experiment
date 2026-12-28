import {
  decodeExecutionPublicationResult,
  ExecutionPublicationResultKind,
} from "@bpmn-lean/platform-contracts";
import type {
  ExecutionPublicationPage,
} from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";

import type {
  ExecutionPublicationGateway,
  ExecutionPublicationProjectionImage,
} from "./execution-publication-contracts.js";
import {
  ExecutionPublicationProjectionStatus,
  ExecutionPublicationStoredValueError,
} from "./execution-publication-contracts.js";
import {
  applyExecutionPublicationPage,
  createEmptyExecutionPublicationProjection,
  isFinal,
  markedExecutionPublication,
  projectionIdentityFromRegistration,
} from "./execution-publication-projection.js";
import {
  readStoredExecutionPublication,
} from "./execution-publication-storage.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import { decodeOperateRecoveryCandidateKey } from "./postgresql-operate-recovery-candidates.js";
import {
  applyPreparedExecutionPublicationEnd,
  applyPreparedExecutionPublicationMark,
  applyPreparedExecutionPublicationPage,
} from "./postgresql-execution-recovery-storage.js";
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

/** Dependencies for preparing one lease-fenced committed-execution recovery step. */
export type PostgresqlExecutionRecoveryStepOptions = Readonly<{
  /** Caller-owned runtime used only for the coherent preparation read. */
  runtime: PostgresqlRuntime;
  /** Product 1 publication gateway invoked outside the PostgreSQL lease transaction. */
  gateway: ExecutionPublicationGateway;
}>;

/**
 * Prepares at most one committed-execution page without changing durable state.
 *
 * Preparation reads the exact retained image, observes Product 1 outside any database transaction,
 * and returns a closed Complete, Retry, or Fail result. A Complete result carries the only mutation;
 * the recovery loop must invoke that callback inside its current-token lease fence. The callback
 * revalidates the prepared image before applying the suffix, so a stale lease or competing writer
 * cannot commit an obsolete page. Stored gaps, changed overlap and an engine integrity failure are
 * permanent failures, while gateway availability and a head page whose committed state the engine could
 * not read at a moving head are retryable. Where the engine pauses before it tries to read an earlier part of the history
 * again, it is asked again at growing intervals too. An instance that was ended outside the engine and can be read no more is marked
 * so and asked for again at growing intervals.
 */
export class PostgresqlExecutionRecoveryStep {
  readonly #options: PostgresqlExecutionRecoveryStepOptions;

  constructor(options: PostgresqlExecutionRecoveryStepOptions) {
    this.#options = options;
  }

  async prepare(
    candidateKey: Uint8Array,
  ): Promise<PostgresqlOperateRecoveryStepResult> {
    const processInstanceId = decodeOperateRecoveryCandidateKey(candidateKey);
    let stored;
    try {
      stored = await readStoredExecutionPublication(
        this.#options.runtime,
        processInstanceId,
      );
    } catch (error: unknown) {
      if (error instanceof ExecutionPublicationStoredValueError) {
        return fail(
          PostgresqlOperateRecoveryFailureCode.StoredCorruption,
          PostgresqlOperateRecoveryFailureEvidence.RegistrationAndProjection,
          { error },
        );
      }
      throw error;
    }
    if (stored === null) {
      return completeWithoutDatabaseChange();
    }
    if (stored.image?.status === ExecutionPublicationProjectionStatus.Gap) {
      return fail(
        PostgresqlOperateRecoveryFailureCode.ProducerGap,
        PostgresqlOperateRecoveryFailureEvidence.RegistrationAndProjection,
        null,
      );
    }
    return await this.#preparePage(stored.registration, stored.image);
  }

  async #preparePage(
    registrationValue: OperateProcessRegistration,
    imageValue: ExecutionPublicationProjectionImage | null,
  ): Promise<PostgresqlOperateRecoveryStepResult> {
    const registration = structuredClone(registrationValue);
    const image = imageValue === null ? null : structuredClone(imageValue);
    const identity = projectionIdentityFromRegistration(registration);
    const afterRevision = image?.headRevision ?? 0;
    let observed: unknown;
    try {
      observed = await this.#options.gateway.observe({
        locator: registration.locator,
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
      result = decodeExecutionPublicationResult(observed, {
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
    switch (result.kind) {
      case ExecutionPublicationResultKind.Available:
        return prepareAvailable(registration, image, structuredClone(result.page));
      case ExecutionPublicationResultKind.Unavailable:
        if (result.stopped !== undefined) return prepareEndedOutside(registration, image);
        return result.paused === undefined ? retry(PostgresqlOperateRecoveryRetryReason.GatewayUnavailable, null) : undecided(null);
      case ExecutionPublicationResultKind.Gap:
        return fail(
          PostgresqlOperateRecoveryFailureCode.ProducerGap,
          PostgresqlOperateRecoveryFailureEvidence.ProducerResult,
          null,
        );
      case ExecutionPublicationResultKind.NotFound:
        // Temporal deletes an instance some time after its end, which is known of an ended one and of one retained to its end.
        if (image !== null && isFinal(image)) return finished(registration, image);
        if (image?.status === ExecutionPublicationProjectionStatus.EndedOutside) return undecided(null);
        return fail(
          PostgresqlOperateRecoveryFailureCode.ImpossibleAuthority,
          PostgresqlOperateRecoveryFailureEvidence.ProducerResult,
          null,
        );
      case ExecutionPublicationResultKind.IntegrityFailure:
        return fail(
          PostgresqlOperateRecoveryFailureCode.ImpossibleAuthority,
          PostgresqlOperateRecoveryFailureEvidence.ProducerResult,
          null,
        );
    }
  }
}

/**
 * The engine can tell no more of an instance retained to its end. Its registration may be open still, because the engine
 * tells of an end only while it knows the instance, so the retained end closes it and with that ends the asking.
 */
function finished(registration: OperateProcessRegistration, image: ExecutionPublicationProjectionImage): PostgresqlOperateRecoveryStepResult {
  return {
    kind: PostgresqlOperateRecoveryStepKind.Complete,
    cause: null,
    apply: async (session) => { await applyPreparedExecutionPublicationEnd(session, registration, image); },
  };
}

/** Marks, once, that the instance was ended outside the engine and can be read no more. */
function prepareEndedOutside(
  registration: OperateProcessRegistration,
  image: ExecutionPublicationProjectionImage | null,
): PostgresqlOperateRecoveryStepResult {
  if (image !== null && isFinal(image)) return finished(registration, image);
  const prior = image ?? createEmptyExecutionPublicationProjection(projectionIdentityFromRegistration(registration));
  const marked = markedExecutionPublication(prior, ExecutionPublicationProjectionStatus.EndedOutside);
  return marked.status === prior.status
    ? undecided(null)
    : undecided(null, async (session) => { await applyPreparedExecutionPublicationMark(session, registration, image, marked); });
}

function prepareAvailable(
  registration: OperateProcessRegistration,
  image: ExecutionPublicationProjectionImage | null,
  page: ExecutionPublicationPage,
): PostgresqlOperateRecoveryStepResult {
  if (
    page.batches.length === 0 &&
    page.current === null &&
    (image?.current ?? null) === null
  ) {
    // The head moved while the engine read its state and this page adds nothing to apply.
    return retry(PostgresqlOperateRecoveryRetryReason.ProducerNotReady, null);
  }
  const prior = image ?? createEmptyExecutionPublicationProjection(
    projectionIdentityFromRegistration(registration),
  );
  try {
    applyExecutionPublicationPage(prior, page);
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
      await applyPreparedExecutionPublicationPage(
        session,
        registration,
        image,
        page,
      );
    },
  };
}
