import {
  decodeExecutionPublicationResult,
  DiagnosedFailure,
  ExecutionPublicationResultKind,
  FailureDiagnosis,
} from "@bpmn-lean/platform-contracts";
import type {
  ExecutionPublicationPage,
  ExecutionPublicationResult,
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
import type { StoredExecutionPublication } from "./execution-publication-storage.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import { decodeOperateRecoveryCandidateKey } from "./postgresql-operate-recovery-candidates.js";
import {
  applyPreparedExecutionPublicationEnd,
  applyPreparedExecutionPublicationMark,
  applyPreparedExecutionPublicationPage,
  applyPreparedKnownToEngine,
  applyPreparedUnknownToEngine,
  pastPreparedGap,
} from "./postgresql-execution-recovery-storage.js";
import type { PreparedExecutionGap } from "./postgresql-execution-recovery-storage.js";
import { prepareSteps } from "./postgresql-step-statistics.js";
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
 * cannot commit an obsolete page. Where the engine can no longer reach what follows the retained head, the gap is stored with
 * the first page after it, or not at all. Changed overlap and an engine integrity failure are permanent failures, while
 * gateway availability and a head page whose committed state the engine could not read at a moving head are retryable.
 * Where the engine pauses before it tries to read an earlier part of the history again, it is asked again at growing
 * intervals too. An instance that was ended outside the engine and can be read no more is marked so and asked for again at
 * growing intervals. So is one that the engine does not know, which is noted without a mark: a server that lost its data and
 * a wrong address say the same, and after the address is put right the history goes on.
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
    if (stored === null || stored.image?.status === ExecutionPublicationProjectionStatus.Released) {
      return completeWithoutDatabaseChange();
    }
    if (stored.image?.status === ExecutionPublicationProjectionStatus.Gap) {
      return fail(
        PostgresqlOperateRecoveryFailureCode.ProducerGap,
        PostgresqlOperateRecoveryFailureEvidence.RegistrationAndProjection,
        null,
      );
    }
    return await this.#preparePage(stored);
  }

  async #preparePage(stored: StoredExecutionPublication): Promise<PostgresqlOperateRecoveryStepResult> {
    const { registration, image, unknownToEngine } = structuredClone(stored);
    const first = await this.#observe(registration, image?.headRevision ?? 0);
    if ("step" in first) return first.step;
    const { result } = first;
    switch (result.kind) {
      case ExecutionPublicationResultKind.Available:
        return await prepareAvailable(this.#options.runtime, registration, image, structuredClone(result.page), null);
      case ExecutionPublicationResultKind.Unavailable:
        if (result.stopped !== undefined) return await prepareEndedOutside(this.#options.runtime, registration, image);
        if (result.paused === undefined) return retry(PostgresqlOperateRecoveryRetryReason.GatewayUnavailable, null);
        // The engine answers so of an instance it knows alone.
        return undecided(null, unknownToEngine ? async (session) => { await applyPreparedKnownToEngine(session, registration, image); } : undefined);
      case ExecutionPublicationResultKind.Gap:
        return await this.#prepareGap(registration, image, { throughRevision: result.retainedAfterRevision, early: result.early });
      case ExecutionPublicationResultKind.NotFound:
        // Temporal deletes an instance some time after its end, which is known of an ended one and of one retained to its end.
        if (image !== null && isFinal(image)) return finished(registration, image);
        if (unknownToEngine || image?.status === ExecutionPublicationProjectionStatus.EndedOutside) return undecided(null);
        return undecided(
          { error: new DiagnosedFailure(FailureDiagnosis.ExecutionHistoryUnknown, { processInstanceId: registration.instance.processInstanceId }) },
          async (session) => { await applyPreparedUnknownToEngine(session, registration, image); },
        );
      case ExecutionPublicationResultKind.IntegrityFailure:
        return fail(
          PostgresqlOperateRecoveryFailureCode.ImpossibleAuthority,
          PostgresqlOperateRecoveryFailureEvidence.ProducerResult,
          null,
        );
    }
  }

  /**
   * Prepares `gap` together with the page after it. Without a page nothing is stored: the engine tells of the gap again, as
   * long as there is one, and by then it may be longer.
   */
  async #prepareGap(
    registration: OperateProcessRegistration,
    image: ExecutionPublicationProjectionImage | null,
    gap: PreparedExecutionGap,
  ): Promise<PostgresqlOperateRecoveryStepResult> {
    const after = await this.#observe(registration, gap.throughRevision);
    if ("step" in after) return after.step;
    const { result } = after;
    if (result.kind === ExecutionPublicationResultKind.Available) return await prepareAvailable(this.#options.runtime, registration, image, structuredClone(result.page), gap);
    return result.kind === ExecutionPublicationResultKind.Unavailable && result.stopped === undefined && result.paused === undefined
      ? retry(PostgresqlOperateRecoveryRetryReason.GatewayUnavailable, null) : undecided(null);
  }

  /** What the engine answers after `afterRevision`, or the step's end where that is no answer. */
  async #observe(
    registration: OperateProcessRegistration, afterRevision: number,
  ): Promise<Readonly<{ result: ExecutionPublicationResult }> | Readonly<{ step: PostgresqlOperateRecoveryStepResult }>> {
    const identity = projectionIdentityFromRegistration(registration);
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
      return { step: retry(PostgresqlOperateRecoveryRetryReason.GatewayUnavailable, { error }) };
    }
    try {
      return { result: decodeExecutionPublicationResult(observed, { ...identity, afterRevision, limit: 100 }) };
    } catch (error: unknown) {
      return {
        step: fail(
          PostgresqlOperateRecoveryFailureCode.DecoderDivergence,
          PostgresqlOperateRecoveryFailureEvidence.ProducerResult,
          { error },
        ),
      };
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
async function prepareEndedOutside(
  runtime: PostgresqlRuntime,
  registration: OperateProcessRegistration,
  image: ExecutionPublicationProjectionImage | null,
): Promise<PostgresqlOperateRecoveryStepResult> {
  if (image !== null && isFinal(image)) return finished(registration, image);
  const prior = image ?? createEmptyExecutionPublicationProjection(projectionIdentityFromRegistration(registration));
  const marked = markedExecutionPublication(prior, ExecutionPublicationProjectionStatus.EndedOutside);
  if (marked.status === prior.status) return undecided(null);
  const steps = await prepareSteps(runtime, registration, image, marked);
  return undecided(null, async (session) => { await applyPreparedExecutionPublicationMark(session, registration, image, marked, steps); });
}

async function prepareAvailable(
  runtime: PostgresqlRuntime,
  registration: OperateProcessRegistration,
  image: ExecutionPublicationProjectionImage | null,
  page: ExecutionPublicationPage,
  gap: PreparedExecutionGap | null,
): Promise<PostgresqlOperateRecoveryStepResult> {
  if (
    page.batches.length === 0 &&
    page.current === null &&
    (gap !== null || (image?.current ?? null) === null)
  ) {
    // The head moved while the engine read its state and this page adds nothing to apply.
    return retry(PostgresqlOperateRecoveryRetryReason.ProducerNotReady, null);
  }
  const prior = image ?? createEmptyExecutionPublicationProjection(
    projectionIdentityFromRegistration(registration),
  );
  let next: ExecutionPublicationProjectionImage;
  try {
    next = applyExecutionPublicationPage(pastPreparedGap(prior, gap, 0), page);
  } catch (error: unknown) {
    return fail(
      PostgresqlOperateRecoveryFailureCode.ChangedOverlap,
      PostgresqlOperateRecoveryFailureEvidence.PreparedPage,
      { error },
    );
  }
  // The steps of an instance with a gap are given up, so that none has to be read.
  const steps = gap === null ? await prepareSteps(runtime, registration, image, next) : null;
  return {
    kind: PostgresqlOperateRecoveryStepKind.Complete,
    cause: null,
    apply: async (session) => {
      await applyPreparedExecutionPublicationPage(
        session,
        registration,
        image,
        page,
        gap,
        steps,
      );
    },
  };
}
