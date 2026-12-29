import {
  decodeFlowNodeOccurrencePublicationResult,
  DiagnosedFailure,
  EnginePopulationLook,
  FailureDiagnosis,
  FlowNodeOccurrencePublicationResultKind,
} from "@bpmn-lean/platform-contracts";
import type { FlowNodeOccurrencePage, ProcessStop } from "@bpmn-lean/platform-contracts";

import type { EnginePopulationService } from "./engine-population.js";
import {
  areWholeAt,
  FlowNodeOccurrenceAuthorityNotReadyError,
  FlowNodeOccurrenceIntegrityError,
  FlowNodeOccurrenceProjectionStatus,
  FlowNodeOccurrenceStoredValueError,
  occurrenceIdentityFromRegistration,
} from "./flow-node-occurrence-projection.js";
import type {
  FlowNodeOccurrenceGateway,
  FlowNodeOccurrenceProjectionImage,
  FlowNodeOccurrenceRepository,
} from "./flow-node-occurrence-projection.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";

export enum FlowNodeOccurrenceReconciliationKind {
  Available = "available",
  Unavailable = "unavailable",
  Gap = "gap",
  EndedOutside = "endedOutside",
  Lost = "lost",
}

export type FlowNodeOccurrenceReconciliationResult =
  | Readonly<{
      kind: FlowNodeOccurrenceReconciliationKind.Available;
      projection: FlowNodeOccurrenceProjectionImage;
    }>
  /** The instance was ended outside the engine and can be read no more; `projection` is what is retained of its steps. */
  | Readonly<{
      kind: FlowNodeOccurrenceReconciliationKind.EndedOutside;
      projection: FlowNodeOccurrenceProjectionImage;
    }>
  /** The steps after `projection` can no longer be reached (`FlowNodeOccurrenceProjectionStatus.Lost`). */
  | Readonly<{ kind: FlowNodeOccurrenceReconciliationKind.Lost; projection: FlowNodeOccurrenceProjectionImage }>
  | IncompleteReconciliation;

/** `cause` is set only when nobody expects the result, not for an engine that has no answer yet. */
type IncompleteReconciliation = Readonly<{
  kind:
    | FlowNodeOccurrenceReconciliationKind.Unavailable
    | FlowNodeOccurrenceReconciliationKind.Gap;
  cause?: unknown;
}>;

export type FlowNodeOccurrenceReconciliationServiceOptions = Readonly<{
  publications: FlowNodeOccurrenceRepository;
  gateway: FlowNodeOccurrenceGateway;
  /** Looks for the engine of the store where the steps of an ended instance are gone; without it nothing is given up. */
  population?: Pick<EnginePopulationService, "look">;
  maxPagesPerReconciliation?: number;
  /** How long after its beginning a reconciliation still asks for a further page; without an end when absent. */
  reconciliationMs?: number;
  now?: () => number;
}>;

/**
 * Reconciles only strict public suffixes from the exact retained occurrence cursor; paging is complete when a page
 * reaches the producer head. An engine `integrityFailure` is classified `gap`, like a local integrity failure. While the
 * execution cannot admit the page yet the answer is `unavailable`, and nothing is marked, so that a later call goes on.
 * A retained `unavailable` is a passing failure or a history longer than one call takes, so the next call goes on from the
 * retained head. A retained `gap` may be a contradiction, which only a rebuild settles, so it is answered without asking.
 * So are steps that can no longer be reached, which the engine's `gap` tells of, or for an instance known to be over that it does not
 * know the instance any more.
 *
 * Two calls may read one instance at once. A page is judged against what is retained when it is applied, so there a gap is
 * a contradiction. An answer without a page to compare is a gap only while the retained head is still the one it was asked
 * from; otherwise the call goes on from the head that another call has reached, within the same number of pages. Where the
 * occurrences are all of an instance that is over, as another call may have learned meanwhile without a new revision, they
 * are the answer. A rebuild asks from revision 0 and judges its pages by one another, so no other call makes it late.
 */
export class FlowNodeOccurrenceReconciliationService {
  readonly #options: Required<Omit<FlowNodeOccurrenceReconciliationServiceOptions, "population">> & Pick<FlowNodeOccurrenceReconciliationServiceOptions, "population">;

  constructor(options: FlowNodeOccurrenceReconciliationServiceOptions) {
    this.#options = {
      ...options,
      maxPagesPerReconciliation: options.maxPagesPerReconciliation ?? 100,
      reconciliationMs: options.reconciliationMs ?? Infinity,
      now: options.now ?? Date.now,
    };
    requirePositive(
      this.#options.maxPagesPerReconciliation,
      "maxPagesPerReconciliation",
    );
  }

  /**
   * With the final revision of an instance that is over, occurrences that reach it are answered without asking, also where
   * the engine was away when they were last asked for: nothing can follow them, and the engine may have forgotten it.
   * `beganAtMs` is when the request began that this reconciliation is a part of.
   */
  async reconcile(
    registration: OperateProcessRegistration,
    finalRevision?: number,
    beganAtMs: number = this.#options.now(),
  ): Promise<FlowNodeOccurrenceReconciliationResult> {
    if (finalRevision !== undefined) {
      const retained = await this.#options.publications.get(registration.instance.processInstanceId);
      if (areWholeAt(retained, finalRevision)) {
        return { kind: FlowNodeOccurrenceReconciliationKind.Available, projection: retained };
      }
    }
    return await this.#reconcile(registration, false, beganAtMs + this.#options.reconciliationMs, finalRevision !== undefined);
  }

  rebuild(
    registration: OperateProcessRegistration,
  ): Promise<FlowNodeOccurrenceReconciliationResult> {
    return this.#reconcile(registration, true, Infinity);
  }

  async #reconcile(
    registration: OperateProcessRegistration,
    rebuild: boolean,
    untilMs: number,
    isOver = false,
  ): Promise<FlowNodeOccurrenceReconciliationResult> {
    const pages: FlowNodeOccurrencePage[] = [];
    let afterRevision = 0;
    if (!rebuild) {
      const retained = await this.#options.publications.get(registration.instance.processInstanceId);
      if (retained?.status === FlowNodeOccurrenceProjectionStatus.Gap) return gap(historyRefused(registration));
      if (retained?.status === FlowNodeOccurrenceProjectionStatus.Lost) return lost(retained);
      afterRevision = retained?.headRevision ?? 0;
    }
    let pageCount = 0;
    while (pageCount === 0 || (pageCount < this.#options.maxPagesPerReconciliation && this.#options.now() < untilMs)) {
      const askedFrom = rebuild ? undefined : afterRevision;
      const observed = await this.#observe(registration, afterRevision);
      if (observed.kind === FlowNodeOccurrenceReconciliationKind.Unavailable) {
        return await this.#withoutPage(registration, askedFrom, { cause: observed.cause });
      }
      let result;
      try {
        result = decodeFlowNodeOccurrencePublicationResult(observed.value, {
          ...occurrenceIdentityFromRegistration(registration),
          afterRevision,
          limit: 100,
        });
      } catch (error: unknown) {
        const reached = await this.#gapOrReachedHead(registration, askedFrom, error);
        if (typeof reached !== "number") return reached;
        afterRevision = reached;
        pageCount += 1;
        continue;
      }
      switch (result.kind) {
        case FlowNodeOccurrencePublicationResultKind.Available: {
          pages.push(result.page);
          if (rebuild && result.page.pageThroughRevision !== result.page.headRevision) {
            afterRevision = result.page.pageThroughRevision;
            pageCount += 1;
            break;
          }
          let projection: FlowNodeOccurrenceProjectionImage;
          try {
            projection = rebuild
              ? await this.#options.publications.replaceFromPages(registration, pages)
              : await this.#options.publications.applyPage(registration, result.page);
          } catch (error: unknown) {
            if (error instanceof FlowNodeOccurrenceAuthorityNotReadyError) {
              return { kind: FlowNodeOccurrenceReconciliationKind.Unavailable };
            }
            if (isIntegrityFailure(error)) {
              await this.#options.publications.mark(registration, FlowNodeOccurrenceProjectionStatus.Gap);
              return gap(error);
            }
            throw error;
          }
          if (projection.status === FlowNodeOccurrenceProjectionStatus.Lost) return lost(projection);
          // A late page takes no mark back, so the engine is asked again from the head that another call has reached.
          if (projection.status === FlowNodeOccurrenceProjectionStatus.Healthy &&
              projection.headRevision === projection.producerHeadRevision) {
            return {
              kind: FlowNodeOccurrenceReconciliationKind.Available,
              projection,
            };
          }
          afterRevision = projection.headRevision;
          pageCount += 1;
          break;
        }
        case FlowNodeOccurrencePublicationResultKind.NotFound:
          if (isOver && await this.#loseGone(registration, afterRevision)) {
            const retained = await this.#options.publications.get(registration.instance.processInstanceId);
            if (retained !== null) return lost(retained);
          }
          return await this.#withoutPage(registration, askedFrom, {});
        case FlowNodeOccurrencePublicationResultKind.Unavailable:
          return await this.#withoutPage(registration, askedFrom, result);
        case FlowNodeOccurrencePublicationResultKind.Gap:
        case FlowNodeOccurrencePublicationResultKind.IntegrityFailure: {
          const isGone = result.kind === FlowNodeOccurrencePublicationResultKind.Gap && !rebuild;
          const reached = await this.#gapOrReachedHead(registration, askedFrom, historyRefused(registration),
            isGone ? FlowNodeOccurrenceProjectionStatus.Lost : FlowNodeOccurrenceProjectionStatus.Gap);
          if (typeof reached !== "number") return reached;
          afterRevision = reached;
          pageCount += 1;
          break;
        }
      }
    }
    await this.#options.publications.mark(
      registration,
      FlowNodeOccurrenceProjectionStatus.Unavailable,
      rebuild ? undefined : afterRevision,
    );
    return { kind: FlowNodeOccurrenceReconciliationKind.Unavailable };
  }

  async #observe(
    registration: OperateProcessRegistration,
    afterRevision: number,
  ): Promise<
    | Readonly<{ kind: "observed"; value: unknown }>
    | Readonly<{ kind: FlowNodeOccurrenceReconciliationKind.Unavailable; cause: unknown }>
  > {
    const identity = occurrenceIdentityFromRegistration(registration);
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
      return { kind: FlowNodeOccurrenceReconciliationKind.Unavailable, cause: error };
    }
  }

  /** Gives the steps after `askedFrom` up where Temporal shows the engine of the store, which does not know the instance. */
  async #loseGone(registration: OperateProcessRegistration, askedFrom: number): Promise<boolean> {
    const found = await this.#options.population?.look();
    return found?.look === EnginePopulationLook.Same && found.known !== null &&
      await this.#options.publications.loseEnded(registration, askedFrom, found.known.firstRunId);
  }

  /** What is retained of the instance's steps, without asking the engine. */
  async retained(processInstanceId: string): Promise<FlowNodeOccurrenceProjectionImage | null> {
    return await this.#options.publications.get(processInstanceId);
  }

  /** Marks what is retained after an answer without a page: `stopped` where the engine can tell no more of the instance. */
  async #withoutPage(
    registration: OperateProcessRegistration,
    askedFrom: number | undefined,
    { stopped, cause }: Readonly<{ stopped?: ProcessStop; cause?: unknown }>,
  ): Promise<FlowNodeOccurrenceReconciliationResult> {
    const { EndedOutside, Unavailable } = FlowNodeOccurrenceProjectionStatus;
    const marked = await this.#options.publications.mark(registration, stopped === undefined ? Unavailable : EndedOutside, askedFrom);
    const projection = await this.#options.publications.get(registration.instance.processInstanceId);
    if (!marked && askedFrom !== undefined && areWholeAt(projection, askedFrom)) return { kind: FlowNodeOccurrenceReconciliationKind.Available, projection };
    if (projection?.status === FlowNodeOccurrenceProjectionStatus.Lost) return lost(projection);
    return projection?.status === EndedOutside
      ? { kind: FlowNodeOccurrenceReconciliationKind.EndedOutside, projection }
      : { kind: FlowNodeOccurrenceReconciliationKind.Unavailable, ...(cause === undefined ? {} : { cause }) };
  }

  /** Marks a gap, or steps that can no longer be reached, or answers the head to ask from where another call has moved it, or what is retained where that is all. */
  async #gapOrReachedHead(
    registration: OperateProcessRegistration,
    askedFrom: number | undefined,
    cause: unknown,
    status: FlowNodeOccurrenceProjectionStatus.Gap | FlowNodeOccurrenceProjectionStatus.Lost = FlowNodeOccurrenceProjectionStatus.Gap,
  ): Promise<number | FlowNodeOccurrenceReconciliationResult> {
    const marked = await this.#options.publications.mark(registration, status, askedFrom);
    const retained = await this.#options.publications.get(registration.instance.processInstanceId);
    if (retained?.status === FlowNodeOccurrenceProjectionStatus.Lost) return lost(retained);
    if (marked || askedFrom === undefined) return gap(cause);
    if (retained?.status === FlowNodeOccurrenceProjectionStatus.Gap) return gap(cause);
    const head = retained?.headRevision ?? 0;
    // A mark that did not apply to occurrences still at the head it was asked from met all there are of the instance.
    return areWholeAt(retained, askedFrom) ? { kind: FlowNodeOccurrenceReconciliationKind.Available, projection: retained } : head;
  }
}

function lost(projection: FlowNodeOccurrenceProjectionImage): FlowNodeOccurrenceReconciliationResult {
  return { kind: FlowNodeOccurrenceReconciliationKind.Lost, projection };
}

function gap(cause: unknown): IncompleteReconciliation {
  return { kind: FlowNodeOccurrenceReconciliationKind.Gap, cause };
}

function historyRefused(registration: OperateProcessRegistration): DiagnosedFailure {
  const { processInstanceId } = registration.instance;
  return new DiagnosedFailure(FailureDiagnosis.StepHistoryRefused, { processInstanceId });
}

function isIntegrityFailure(error: unknown): boolean {
  return error instanceof FlowNodeOccurrenceIntegrityError ||
    error instanceof FlowNodeOccurrenceStoredValueError ||
    error instanceof TypeError ||
    error instanceof RangeError;
}

function requirePositive(value: number, name: string): void {
  if (!Number.isSafeInteger(value) || value <= 0) {
    throw new RangeError(`${name} must be a positive safe integer`);
  }
}
