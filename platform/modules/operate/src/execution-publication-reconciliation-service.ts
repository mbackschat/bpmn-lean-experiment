import {
  DiagnosedFailure,
  ExecutionPublicationResultKind,
  FailureDiagnosis,
  decodeExecutionPublicationResult,
} from "@bpmn-lean/platform-contracts";
import type {
  ExecutionHistoryGap,
  ExecutionPublicationPage,
  ProcessStop,
} from "@bpmn-lean/platform-contracts";

import type { ProcessInstanceRepository } from "./contracts.js";
import {
  ExecutionPublicationIntegrityError,
  ExecutionPublicationProjectionStatus,
  ExecutionPublicationStoredValueError,
} from "./execution-publication-contracts.js";
import type {
  ExecutionPublicationGateway,
  ExecutionPublicationProjectionImage,
  ExecutionPublicationRepository,
} from "./execution-publication-contracts.js";
import { isFinal, projectionIdentityFromRegistration } from "./execution-publication-projection.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";

export enum ExecutionPublicationReconciliationKind {
  Available = "available",
  NotFound = "notFound",
  Unavailable = "unavailable",
  Gap = "gap",
  EndedOutside = "endedOutside",
}

export type ExecutionPublicationReconciliationResult =
  | Readonly<{
      kind: ExecutionPublicationReconciliationKind.Available;
      projection: ExecutionPublicationProjectionImage;
    }>
  /** The instance was ended outside the engine and can be read no more; `projection` is what is retained of it. */
  | Readonly<{
      kind: ExecutionPublicationReconciliationKind.EndedOutside;
      projection: ExecutionPublicationProjectionImage;
    }>
  | Readonly<{ kind: ExecutionPublicationReconciliationKind.NotFound }>
  | IncompleteReconciliation;

/** `cause` is set only when nobody expects the result, not for an engine that has no answer yet. */
type IncompleteReconciliation = Readonly<{
  kind:
    | ExecutionPublicationReconciliationKind.Unavailable
    | ExecutionPublicationReconciliationKind.Gap;
  cause?: unknown;
}>;

export type ExecutionPublicationReconciliationServiceOptions = Readonly<{
  registrations: Pick<ProcessInstanceRepository, "getRegistration" | "recordObservation">;
  publications: ExecutionPublicationRepository;
  gateway: ExecutionPublicationGateway;
  /** How many head pages without a committed state are read before the projection is classified unavailable. */
  currentReadAttempts?: number;
  maxPagesPerReconciliation?: number;
  /** How long after its beginning a reconciliation still asks for a further page; without an end when absent. */
  reconciliationMs?: number;
  now?: () => number;
  beforeCurrentReread?: (attempt: number) => Promise<void>;
}>;

/**
 * Pulls only the authoritative cursor suffix and classifies every incomplete result.
 *
 * A head page whose `current` is null means the engine's head moved while it read the state, so the head is re-read
 * a bounded number of times. Exhausting the bound classifies the projection `unavailable`, not `gap`: every retained
 * batch is still a verified prefix and nothing was lost or contradicted, only the state at a moving head could not be
 * confirmed yet, which is the transient condition a later reconciliation resolves without a rebuild. An engine
 * `integrityFailure` (the instance's chain runs another definition or instance) is classified `gap`, like a local
 * integrity failure: the retained prefix cannot be continued from that producer.
 *
 * An instance ended outside the engine that can be read no more is `endedOutside`, with what is retained of it. It stays so
 * while the engine has no answer, as when Temporal has deleted the instance meanwhile, until the engine answers a page.
 *
 * Two calls may read one instance at once. A page is judged against what is retained when it is applied, so there a gap is
 * a contradiction. An answer without a page to compare counts only while the retained head is still the one it was asked
 * from and the instance is not retained to its end; otherwise the call goes on from what another call has retained, within
 * the same number of pages. A rebuild asks from revision 0 whatever is retained, so its marks name no head.
 *
 * Where the engine can no longer reach what follows the retained head, the gap is retained with the first page after it.
 *
 * A history longer than one call takes, by its pages or its time, is `unavailable` too, and the next call goes on from the
 * retained head. Every call reads one page at least.
 */
export class ExecutionPublicationReconciliationService {
  readonly #options: Required<
    Omit<ExecutionPublicationReconciliationServiceOptions, "beforeCurrentReread">
  > & Pick<ExecutionPublicationReconciliationServiceOptions, "beforeCurrentReread">;

  constructor(options: ExecutionPublicationReconciliationServiceOptions) {
    this.#options = {
      ...options,
      currentReadAttempts: options.currentReadAttempts ?? 3,
      maxPagesPerReconciliation: options.maxPagesPerReconciliation ?? 100,
      reconciliationMs: options.reconciliationMs ?? Infinity,
      now: options.now ?? Date.now,
    };
    requirePositive(this.#options.currentReadAttempts, "currentReadAttempts");
    requirePositive(
      this.#options.maxPagesPerReconciliation,
      "maxPagesPerReconciliation",
    );
  }

  /** `beganAtMs` is when the request began that this reconciliation is a part of. */
  async reconcile(
    processInstanceId: string,
    beganAtMs: number = this.#options.now(),
  ): Promise<ExecutionPublicationReconciliationResult> {
    const registration = await this.#options.registrations.getRegistration(processInstanceId);
    if (registration === null) {
      return { kind: ExecutionPublicationReconciliationKind.NotFound };
    }
    let currentReads = 0;
    let pageCount = 0;
    let retainedHead = 0;
    let missing: ExecutionHistoryGap | undefined;
    // A gap is entered with the page after it, so the two are one step of a call, however long the first took.
    while (pageCount === 0 || (pageCount === 1 && missing !== undefined) ||
        (pageCount < this.#options.maxPagesPerReconciliation && this.#options.now() - beganAtMs < this.#options.reconciliationMs)) {
      const prior = await this.#options.publications.get(processInstanceId);
      if (prior?.status === ExecutionPublicationProjectionStatus.Released) return { kind: ExecutionPublicationReconciliationKind.Available, projection: prior };
      // The engine forgets an instance some time after its end and then has no answer, though everything is retained here.
      if (prior !== null && isFinal(prior)) {
        // An end stored before it closed the registration, or read by another call since this one began.
        if (registration.observation !== "closed") await this.#options.registrations.recordObservation(processInstanceId, "closed");
        return { kind: ExecutionPublicationReconciliationKind.Available, projection: prior };
      }
      const afterRevision = prior?.headRevision ?? 0;
      retainedHead = afterRevision;
      if (missing?.afterRevision !== afterRevision) missing = undefined;
      const askedAfter = missing?.throughRevision ?? afterRevision;
      const observed = await this.#observe(registration, askedAfter);
      if (observed.kind === ExecutionPublicationReconciliationKind.Unavailable) {
        const answer = await this.#withoutPage(registration, afterRevision, { cause: observed.cause });
        if (answer !== null) return answer;
        pageCount += 1;
        continue;
      }
      let result;
      try {
        const identity = projectionIdentityFromRegistration(registration);
        result = decodeExecutionPublicationResult(observed.value, {
          ...identity,
          afterRevision: askedAfter,
          limit: 100,
        });
      } catch (error: unknown) {
        const answer = await this.#gap(registration, afterRevision, error);
        if (answer !== null) return answer;
        pageCount += 1;
        continue;
      }
      switch (result.kind) {
        case ExecutionPublicationResultKind.Available: {
          let projection: ExecutionPublicationProjectionImage;
          try {
            projection = await this.#options.publications.applyPage(
              registration,
              result.page,
              missing,
            );
          } catch (error: unknown) {
            if (
              error instanceof ExecutionPublicationIntegrityError ||
              error instanceof ExecutionPublicationStoredValueError ||
              error instanceof TypeError ||
              error instanceof RangeError
            ) {
              return await this.#gap(registration, undefined, error) ?? contradiction(error);
            }
            throw error;
          }
          retainedHead = projection.headRevision;
          // A late page takes no mark back, so the engine is asked again from the head that another call has reached.
          if (projection.status !== ExecutionPublicationProjectionStatus.Healthy ||
              projection.headRevision !== projection.producerHeadRevision) {
            pageCount += 1;
            break;
          }
          if (projection.current !== null) {
            return {
              kind: ExecutionPublicationReconciliationKind.Available,
              projection,
            };
          }
          currentReads += 1;
          if (currentReads >= this.#options.currentReadAttempts) {
            await this.#options.publications.mark(registration, ExecutionPublicationProjectionStatus.Unavailable, retainedHead);
            return { kind: ExecutionPublicationReconciliationKind.Unavailable };
          }
          await this.#options.beforeCurrentReread?.(currentReads);
          break;
        }
        case ExecutionPublicationResultKind.NotFound:
        case ExecutionPublicationResultKind.Unavailable: {
          const ending = result.kind === ExecutionPublicationResultKind.Unavailable ? result : {};
          const answer = await this.#withoutPage(registration, afterRevision, ending);
          if (answer?.kind === ExecutionPublicationReconciliationKind.Unavailable && result.kind === ExecutionPublicationResultKind.NotFound) {
            await this.#options.publications.noteUnknown(processInstanceId);
          }
          if (answer !== null) return answer;
          pageCount += 1;
          break;
        }
        case ExecutionPublicationResultKind.Gap:
          // The page is asked for as any other is: from here on the gap lies before it, or another call has entered it.
          missing = {
            afterRevision, throughRevision: result.retainedAfterRevision, noticedAtEpochMs: this.#options.now(),
            ...(result.early ? { early: true } : {}),
          };
          pageCount += 1;
          break;
        case ExecutionPublicationResultKind.IntegrityFailure: {
          const answer = await this.#gap(registration, afterRevision, historyRefused(registration));
          if (answer !== null) return answer;
          pageCount += 1;
          break;
        }
      }
    }
    await this.#options.publications.mark(registration, ExecutionPublicationProjectionStatus.Unavailable, retainedHead);
    return { kind: ExecutionPublicationReconciliationKind.Unavailable };
  }

  async rebuild(
    processInstanceId: string,
  ): Promise<ExecutionPublicationReconciliationResult> {
    const registration = await this.#options.registrations.getRegistration(processInstanceId);
    if (registration === null) {
      return { kind: ExecutionPublicationReconciliationKind.NotFound };
    }
    const retained = await this.#options.publications.get(processInstanceId);
    if (retained?.status === ExecutionPublicationProjectionStatus.Released) return { kind: ExecutionPublicationReconciliationKind.Available, projection: retained };
    const pages: ExecutionPublicationPage[] = [];
    let afterRevision = 0;
    let currentReads = 0;
    while (pages.length < this.#options.maxPagesPerReconciliation) {
      const observed = await this.#observe(registration, afterRevision);
      if (observed.kind === ExecutionPublicationReconciliationKind.Unavailable) {
        return await this.#withoutPage(registration, undefined, { cause: observed.cause }) ?? { kind: ExecutionPublicationReconciliationKind.Unavailable };
      }
      let result;
      try {
        const identity = projectionIdentityFromRegistration(registration);
        result = decodeExecutionPublicationResult(observed.value, {
          ...identity,
          afterRevision,
          limit: 100,
        });
      } catch (error: unknown) {
        return await this.#gap(registration, undefined, error) ?? contradiction(error);
      }
      switch (result.kind) {
        case ExecutionPublicationResultKind.Available:
          pages.push(result.page);
          afterRevision = result.page.pageThroughRevision;
          if (result.page.pageThroughRevision !== result.page.headRevision) break;
          if (result.page.current === null) {
            currentReads += 1;
            if (currentReads >= this.#options.currentReadAttempts) {
              await this.#options.publications.mark(registration, ExecutionPublicationProjectionStatus.Unavailable);
              return { kind: ExecutionPublicationReconciliationKind.Unavailable };
            }
            await this.#options.beforeCurrentReread?.(currentReads);
          } else {
            try {
              const projection = await this.#options.publications.replaceFromPages(
                registration,
                pages,
              );
              return {
                kind: ExecutionPublicationReconciliationKind.Available,
                projection,
              };
            } catch (error: unknown) {
              if (
                error instanceof ExecutionPublicationIntegrityError ||
                error instanceof TypeError ||
                error instanceof RangeError
              ) {
                return await this.#gap(registration, undefined, error) ?? contradiction(error);
              }
              throw error;
            }
          }
          break;
        case ExecutionPublicationResultKind.NotFound:
          return await this.#withoutPage(registration, undefined, {}) ?? { kind: ExecutionPublicationReconciliationKind.Unavailable };
        case ExecutionPublicationResultKind.Unavailable:
          return await this.#withoutPage(registration, undefined, result) ?? { kind: ExecutionPublicationReconciliationKind.Unavailable };
        case ExecutionPublicationResultKind.Gap:
        case ExecutionPublicationResultKind.IntegrityFailure:
          return await this.#gap(registration, undefined, historyRefused(registration)) ?? contradiction(historyRefused(registration));
      }
    }
    await this.#options.publications.mark(registration, ExecutionPublicationProjectionStatus.Unavailable);
    return { kind: ExecutionPublicationReconciliationKind.Unavailable };
  }

  async #observe(
    registration: OperateProcessRegistration,
    afterRevision: number,
  ): Promise<
    | Readonly<{ kind: "observed"; value: unknown }>
    | Readonly<{ kind: ExecutionPublicationReconciliationKind.Unavailable; cause: unknown }>
  > {
    const identity = projectionIdentityFromRegistration(registration);
    try {
      return {
        kind: "observed",
        value: await this.#options.gateway.observe({
          locator: registration.locator,
          definition: identity.definition,
          processInstanceId: identity.processInstanceId,
          afterRevision,
          limit: 100,
        }),
      };
    } catch (error: unknown) {
      return { kind: ExecutionPublicationReconciliationKind.Unavailable, cause: error };
    }
  }

  /**
   * Marks what is retained after an answer without a page, `stopped` where the engine can tell no more of the instance, and
   * answers null where such an answer no longer applies to it.
   */
  async #withoutPage(
    registration: OperateProcessRegistration,
    askedFrom: number | undefined,
    { stopped, cause }: Readonly<{ stopped?: ProcessStop; cause?: unknown }>,
  ): Promise<Exclude<ExecutionPublicationReconciliationResult, { kind: ExecutionPublicationReconciliationKind.Available }> | null> {
    const { EndedOutside, Unavailable } = ExecutionPublicationProjectionStatus;
    const status = stopped === undefined ? Unavailable : EndedOutside;
    if (!await this.#options.publications.mark(registration, status, askedFrom)) return null;
    const projection = await this.#options.publications.get(registration.instance.processInstanceId);
    return projection?.status === EndedOutside
      ? { kind: ExecutionPublicationReconciliationKind.EndedOutside, projection }
      : { kind: ExecutionPublicationReconciliationKind.Unavailable, ...(cause === undefined ? {} : { cause }) };
  }

  /** Marks a gap, or answers null where the failure no longer applies to what is retained. */
  async #gap(
    registration: OperateProcessRegistration,
    askedFrom: number | undefined,
    cause: unknown,
  ): Promise<IncompleteReconciliation | null> {
    const marked = await this.#options.publications.mark(registration, ExecutionPublicationProjectionStatus.Gap, askedFrom);
    return marked ? contradiction(cause) : null;
  }
}

function contradiction(cause: unknown): IncompleteReconciliation {
  return { kind: ExecutionPublicationReconciliationKind.Gap, cause };
}

function historyRefused(registration: OperateProcessRegistration): DiagnosedFailure {
  const { processInstanceId } = registration.instance;
  return new DiagnosedFailure(FailureDiagnosis.ExecutionHistoryRefused, { processInstanceId });
}

function requirePositive(value: number, name: string): void {
  if (!Number.isSafeInteger(value) || value <= 0) {
    throw new RangeError(`${name} must be a positive safe integer`);
  }
}
