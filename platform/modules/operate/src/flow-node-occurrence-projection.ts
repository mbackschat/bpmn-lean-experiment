import {
  decodeFlowNodeOccurrencePublicationPage,
  flowNodeOccurrenceKeyText,
  publicationIdentityForPublicProcessInstance,
  samePublicationIdentity,
} from "@bpmn-lean/platform-contracts";
import type {
  CommittedTransitionBatch,
  FlowNodeOccurrenceBatch,
  FlowNodeOccurrenceKey,
  FlowNodeOccurrencePage,
  FlowNodeOccurrenceTerminalKind,
  ProcessInstanceRecord,
  PublicationIdentity,
} from "@bpmn-lean/platform-contracts";

import {
  ExecutionPublicationProjectionStatus,
} from "./execution-publication-contracts.js";
import type {
  ExecutionPublicationHead,
  ExecutionPublicationProjectionImage,
  PublicationObservationRequest,
} from "./execution-publication-contracts.js";
import { isFinal, retainedBatchFrom } from "./execution-publication-projection.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";

export enum FlowNodeOccurrenceProjectionStatus {
  Healthy = "healthy",
  Gap = "gap",
  Unavailable = "unavailable",
  /** As `ExecutionPublicationProjectionStatus.EndedOutside`. */
  EndedOutside = "endedOutside",
  /**
   * The steps after the head can no longer be reached, so the occurrences stop there for good, also where the execution went
   * on after the gap: an occurrence may have begun or ended in between. Nobody asks for them again or waits for them.
   */
  Lost = "lost",
}

/**
 * One projected occurrence, identified by the kernel's occurrence key. `startRevision` and `startIndex` (its index
 * among that transition's starts) are only its publication position, which orders and stores the occurrences.
 */
export type ProjectedFlowNodeOccurrence = Readonly<{
  occurrence: FlowNodeOccurrenceKey;
  startRevision: number;
  startIndex: number;
  sourceType: string;
  terminal: FlowNodeOccurrenceTerminalKind | null;
}>;

export type FlowNodeOccurrenceProjectionImage = Readonly<{
  identity: PublicationIdentity;
  status: FlowNodeOccurrenceProjectionStatus;
  headRevision: number;
  producerHeadRevision: number | null;
  batches: readonly FlowNodeOccurrenceBatch[];
  occurrences: readonly ProjectedFlowNodeOccurrence[];
}>;

/** As `ExecutionPublicationHead`: an occurrence ends only with a batch, so the head tells the occurrences too. */
export type FlowNodeOccurrenceHead = Omit<FlowNodeOccurrenceProjectionImage, "batches" | "occurrences">;

/** What stored occurrences go on from. It lacks those that ended, so it is never an image, which holds a whole history. */
export type OpenFlowNodeOccurrences = Readonly<{
  head: FlowNodeOccurrenceHead;
  open: readonly ProjectedFlowNodeOccurrence[];
}>;

/** An execution of which only the batches are known that `following` holds: those after the head of the occurrences, as many as a page can have. */
export type FollowingExecution = Readonly<{
  head: ExecutionPublicationHead;
  following: readonly CommittedTransitionBatch[];
}>;

/** What a page adds to stored occurrences. */
export type FlowNodeOccurrenceAddition = Readonly<{
  head: FlowNodeOccurrenceHead;
  batches: readonly FlowNodeOccurrenceBatch[];
  /** The occurrences that the page starts, those that it ends too among them. */
  started: readonly ProjectedFlowNodeOccurrence[];
  /** The occurrences that were open before and that the page ends. */
  ended: readonly Readonly<{ before: ProjectedFlowNodeOccurrence; after: ProjectedFlowNodeOccurrence }>[];
  anyOpen: boolean;
}>;

export interface FlowNodeOccurrenceRepository {
  get(processInstanceId: string): Promise<FlowNodeOccurrenceProjectionImage | null>;
  /**
   * Admits one page onto what is retained when it is written. A page that another call has overtaken must equal the
   * retained batches it covers, and the answer is then what is retained. A retained gap admits no page, and one onto
   * occurrences that are `Lost` changes nothing.
   */
  applyPage(
    registration: OperateProcessRegistration,
    page: FlowNodeOccurrencePage,
  ): Promise<FlowNodeOccurrenceProjectionImage>;
  replaceFromPages(
    registration: OperateProcessRegistration,
    pages: readonly FlowNodeOccurrencePage[],
  ): Promise<FlowNodeOccurrenceProjectionImage>;
  /**
   * Classifies the retained row, and answers whether it did. With `askedFrom` it classifies only a row still at that
   * head: an answer to a question from there says nothing about a row that another call has brought further. A retained
   * gap stays a gap, and an instance that ended outside the engine is not merely unavailable. It never classifies all the
   * occurrences of an instance that is over (`isFinalWith`).
   */
  mark(
    registration: OperateProcessRegistration,
    status: Exclude<FlowNodeOccurrenceProjectionStatus, FlowNodeOccurrenceProjectionStatus.Healthy>,
    askedFrom?: number,
  ): Promise<boolean>;
  /**
   * Marks the steps after `askedFrom` as `Lost`, and answers whether it did: only of an instance whose execution is stored to its end,
   * and only while the engine `firstRunId` tells what is gone (`tellsWhatIsGone`), all judged in the transaction of the mark.
   */
  loseEnded(registration: OperateProcessRegistration, askedFrom: number, firstRunId: string): Promise<boolean>;
}

export interface FlowNodeOccurrenceGateway {
  observe(request: PublicationObservationRequest): Promise<unknown>;
}

export class FlowNodeOccurrenceIntegrityError extends Error {
  constructor(message: string, options?: ErrorOptions) {
    super(message, options);
    this.name = "FlowNodeOccurrenceIntegrityError";
  }
}

/** The execution under which a page would be admitted is not whole, or not at that page's revisions, at this moment. */
export class FlowNodeOccurrenceAuthorityNotReadyError extends Error {
  constructor() {
    super("occurrence publication has no matching complete E1 authority yet");
    this.name = "FlowNodeOccurrenceAuthorityNotReadyError";
  }
}

export class FlowNodeOccurrenceStoredValueError extends Error {
  constructor(cause: unknown) {
    super("stored flow-node occurrence publication is invalid or inconsistent", {
      cause,
    });
    this.name = "FlowNodeOccurrenceStoredValueError";
  }
}

export function occurrenceIdentityFromRegistration(
  registration: Pick<OperateProcessRegistration, "instance">,
): PublicationIdentity {
  return publicationIdentityForPublicProcessInstance(registration.instance);
}

/** The stored text of a projection's identity, in one fixed key order. */
export function occurrenceIdentityText(identity: PublicationIdentity): string {
  const { ref, profile, sourceOverlay } = identity.definition;
  return JSON.stringify({
    definition: {
      ref: { definitionKey: ref.definitionKey, version: ref.version, sha256: ref.sha256 },
      profile,
      sourceOverlay: sourceOverlay === null ? null : { id: sourceOverlay.id, sha256: sourceOverlay.sha256 },
    },
    processInstanceId: identity.processInstanceId,
  });
}

export function createEmptyFlowNodeOccurrenceProjection(
  identity: PublicationIdentity,
): FlowNodeOccurrenceProjectionImage {
  return {
    identity: structuredClone(identity),
    status: FlowNodeOccurrenceProjectionStatus.Healthy,
    headRevision: 0,
    producerHeadRevision: null,
    batches: [],
    occurrences: [],
  };
}

/** Whether the retained execution can admit occurrences now: healthy, read up to its producer's head, with its state. */
export function isCompleteExecution<Execution extends ExecutionPublicationHead>(execution: Execution | null): execution is Execution {
  return execution !== null &&
    execution.status === ExecutionPublicationProjectionStatus.Healthy &&
    execution.current !== null &&
    execution.headRevision === execution.producerHeadRevision;
}

/**
 * Whether `occurrences` are whole up to `revision`, as far as their producer knew. The batches were judged when they were
 * stored, so that the engine did not answer since says nothing against them; only a gap does, or that they stop for good.
 */
export function areWholeAt<Occurrences extends FlowNodeOccurrenceHead>(
  occurrences: Occurrences | null, revision: number,
): occurrences is Occurrences {
  return occurrences !== null && occurrences.status !== FlowNodeOccurrenceProjectionStatus.Gap &&
    occurrences.status !== FlowNodeOccurrenceProjectionStatus.Lost &&
    occurrences.headRevision === revision && occurrences.producerHeadRevision === revision;
}

/**
 * Whether `occurrences` are all of the state `execution` retains, whatever else the engine may have to tell, so that the two
 * can be counted together.
 */
export function reachesRetainedState<Occurrences extends FlowNodeOccurrenceHead>(
  occurrences: Occurrences | null, execution: ExecutionPublicationHead,
): occurrences is Occurrences {
  const { headRevision, producerHeadRevision, current } = execution;
  return current !== null && headRevision === producerHeadRevision && areWholeAt(occurrences, headRevision);
}

/** `isFinal` for occurrences: whether they are all of an instance that is over, as `execution` retains it (`areWholeAt`). */
export function isFinalWith(
  occurrences: FlowNodeOccurrenceHead | null, execution: ExecutionPublicationHead,
): boolean {
  return isFinal(execution) && reachesRetainedState(occurrences, execution);
}

/**
 * Admits one strict page onto the retained occurrences, under a complete E1, and otherwise throws
 * `FlowNodeOccurrenceAuthorityNotReadyError`, as it does for a page with another head where the heads must be `exact`. Where
 * they `mayDiffer`, a page that is further than E1 is admitted up to it: an instance that takes an input between any two
 * readings would else never be read. What it leaves is whole as of the time at which E1 was read.
 */
export function applyFlowNodeOccurrencePage(
  prior: FlowNodeOccurrenceProjectionImage,
  page: FlowNodeOccurrencePage,
  execution: ExecutionPublicationProjectionImage,
  heads: "exact" | "mayDiffer" = "exact",
): FlowNodeOccurrenceProjectionImage {
  requireAuthority(page, execution, heads);
  const fold = foldOf(prior);
  return foldPage(fold, page.headRevision > execution.headRevision ? upTo(page, execution.headRevision) : page, execution) ? imageOf(fold) : prior;
}

/**
 * What `page` adds to stored occurrences, as `applyFlowNodeOccurrencePage` judges it over the whole history where the heads may differ.
 * One thing it cannot see: that an occurrence starts under the key of one that ended before. The store refuses that. The whole history
 * is needed too for what a page repeats, so one that does not begin at the head is refused.
 */
export function continueFlowNodeOccurrences(
  { head, open }: OpenFlowNodeOccurrences, page: FlowNodeOccurrencePage, execution: FollowingExecution,
): FlowNodeOccurrenceAddition {
  requireAuthority(page, execution.head, "mayDiffer");
  if (page.requestedAfterRevision !== head.headRevision) throw integrity("occurrence page does not begin at the stored head");
  const fold = foldOf({ ...head, batches: [], occurrences: open });
  const { identity, headRevision } = execution.head;
  foldPage(fold, page.headRevision > headRevision ? upTo(page, headRevision) : page, { identity, headRevision, batches: execution.following });
  const { batches, occurrences, ...next } = imageOf(fold);
  return {
    head: next,
    batches,
    started: occurrences.slice(open.length),
    ended: open.flatMap((before, index) => occurrences[index] === before ? [] : [{ before, after: occurrences[index]! }]),
    anyOpen: occurrences.some(({ terminal }) => terminal === null),
  };
}

/** What `applyFlowNodeOccurrencePage` makes of `pages`, one after the other, from nothing. */
export function applyFlowNodeOccurrencePages(
  identity: PublicationIdentity,
  pages: readonly FlowNodeOccurrencePage[],
  execution: ExecutionPublicationProjectionImage,
): FlowNodeOccurrenceProjectionImage {
  const fold = foldOf(createEmptyFlowNodeOccurrenceProjection(identity));
  for (const page of pages) {
    requireAuthority(page, execution, "exact");
    foldPage(fold, page, execution);
  }
  return imageOf(fold);
}

function requireAuthority(
  page: FlowNodeOccurrencePage, execution: ExecutionPublicationHead, heads: "exact" | "mayDiffer",
): void {
  if (!isCompleteExecution(execution) || (heads === "exact" && execution.headRevision !== page.headRevision)) {
    throw new FlowNodeOccurrenceAuthorityNotReadyError();
  }
}

/** The page as the engine would have answered it at `headRevision`. A batch that goes beyond it is left out whole, so that one which only straddles it leaves a page that does not reach its head. */
function upTo(page: FlowNodeOccurrencePage, headRevision: number): FlowNodeOccurrencePage {
  const batches = page.batches.filter(({ throughRevision }) => throughRevision <= headRevision);
  return { ...page, headRevision, batches, pageThroughRevision: batches.at(-1)?.throughRevision ?? page.requestedAfterRevision };
}

/**
 * The occurrences that stored batches amount to. The batches were admitted when they were written, so they are judged by
 * what they are, against the execution's batches: that E1 is not complete at the moment says nothing about them.
 */
export function replayStoredFlowNodeOccurrences(
  identity: PublicationIdentity,
  producerHeadRevision: number,
  batches: readonly FlowNodeOccurrenceBatch[],
  execution: ExecutionPublicationProjectionImage,
): FlowNodeOccurrenceProjectionImage {
  const fold = foldOf(createEmptyFlowNodeOccurrenceProjection(identity));
  for (let index = 0; index < batches.length; index += 100) {
    const page = batches.slice(index, index + 100);
    foldPage(fold, {
      ...identity,
      requestedAfterRevision: page[0]!.fromRevision,
      pageThroughRevision: page.at(-1)!.throughRevision,
      headRevision: producerHeadRevision,
      batches: page,
    }, execution);
  }
  return imageOf(fold);
}

/** What a page of occurrences is judged against. */
type AdmittingExecution = Pick<ExecutionPublicationProjectionImage, "identity" | "headRevision" | "batches">;

/** As an execution's fold (`execution-publication-projection.ts`), with the place of each occurrence among `occurrences` by its key. */
type OccurrenceFold = Omit<{ -readonly [Key in keyof FlowNodeOccurrenceProjectionImage]: FlowNodeOccurrenceProjectionImage[Key] }, "batches" | "occurrences"> & {
  batches: FlowNodeOccurrenceBatch[];
  occurrences: ProjectedFlowNodeOccurrence[];
  readonly places: Map<string, number>;
};

function foldOf(image: FlowNodeOccurrenceProjectionImage): OccurrenceFold {
  return {
    ...image, batches: [...image.batches], occurrences: [...image.occurrences],
    places: new Map(image.occurrences.map(({ occurrence }, index) => [flowNodeOccurrenceKeyText(occurrence), index])),
  };
}

function imageOf({ places: _, ...image }: OccurrenceFold): FlowNodeOccurrenceProjectionImage {
  return image;
}

/**
 * Brings `fold` further by one page and answers whether that added anything, against the batches that E1 retains, whole or not. A page that ends before the
 * retained head is a late answer, not a contradiction, as long as each of its batches equals the retained one. A late one
 * that adds nothing leaves the image as it is, its status too (`applyExecutionPublicationPage`).
 */
function foldPage(
  fold: OccurrenceFold,
  pageValue: FlowNodeOccurrencePage,
  execution: AdmittingExecution,
): boolean {
  const { identity, batches, occurrences, places } = fold;
  const prior = { headRevision: fold.headRevision, producerHeadRevision: fold.producerHeadRevision };
  const page = decodeFlowNodeOccurrencePublicationPage(
    structuredClone(pageValue),
    { ...identity, afterRevision: pageValue.requestedAfterRevision, limit: 100 },
  );
  if (!samePublicationIdentity(execution.identity, identity) || execution.headRevision < page.headRevision) {
    throw integrity("occurrence publication belongs to another or a shorter E1");
  }
  if (
    page.requestedAfterRevision > prior.headRevision ||
    (prior.producerHeadRevision !== null &&
      page.headRevision < prior.producerHeadRevision)
  ) {
    throw integrity("occurrence cursor or producer head is not monotonic");
  }

  let headRevision = prior.headRevision;
  for (const batch of page.batches) {
    requireAlignedBatch(batch, execution);
    if (batch.throughRevision <= prior.headRevision) {
      const retained = retainedBatchFrom(batches, batch.fromRevision);
      if (
        retained === undefined ||
        canonicalBatchText(retained) !== canonicalBatchText(batch)
      ) {
        throw integrity("overlapping occurrence batch changed");
      }
      continue;
    }
    if (batch.fromRevision !== headRevision) {
      throw integrity("occurrence suffix skipped a batch");
    }
    for (const transition of batch.transitions) {
      transition.started.forEach((started, startIndex) => {
        const key = flowNodeOccurrenceKeyText(started.occurrence);
        if (places.has(key)) throw integrity("occurrence key was started again");
        places.set(key, occurrences.length);
        occurrences.push({
          occurrence: started.occurrence,
          startRevision: transition.revision,
          startIndex,
          sourceType: started.sourceType,
          terminal: null,
        });
      });
      for (const ended of transition.ended) {
        const index = places.get(flowNodeOccurrenceKeyText(ended.occurrence));
        const existing = index === undefined ? undefined : occurrences[index];
        if (index === undefined || existing === undefined || existing.terminal !== null) {
          throw integrity("occurrence terminal does not resolve one retained open start");
        }
        occurrences[index] = { ...existing, terminal: ended.terminal };
      }
    }
    headRevision = batch.throughRevision;
    batches.push(batch);
  }
  if (headRevision !== Math.max(prior.headRevision, page.pageThroughRevision)) {
    throw integrity("occurrence page does not end at the projected head");
  }
  if (page.headRevision > page.pageThroughRevision && page.batches.length === 0) {
    throw integrity("occurrence producer omitted an available suffix");
  }
  if (page.requestedAfterRevision < prior.headRevision && headRevision === prior.headRevision &&
      page.headRevision === prior.producerHeadRevision) {
    return false;
  }
  Object.assign(fold, { status: FlowNodeOccurrenceProjectionStatus.Healthy, headRevision, producerHeadRevision: page.headRevision });
  return true;
}

/** Every committed input has one occurrence batch over the same command and revisions as its execution batch. */
function requireAlignedBatch(
  occurrence: FlowNodeOccurrenceBatch,
  execution: AdmittingExecution,
): void {
  const retained = retainedBatchFrom(execution.batches, occurrence.fromRevision);
  if (
    retained === undefined ||
    retained.commandId !== occurrence.commandId ||
    retained.throughRevision !== occurrence.throughRevision
  ) {
    throw integrity("occurrence batch is not aligned to retained E1");
  }
}

export function canonicalBatchText(batch: FlowNodeOccurrenceBatch): string {
  return JSON.stringify({
    commandId: batch.commandId,
    fromRevision: batch.fromRevision,
    throughRevision: batch.throughRevision,
    transitions: batch.transitions.map((transition) => ({
      revision: transition.revision,
      started: transition.started.map((started) => ({
        occurrence: keyValue(started.occurrence),
        parent: started.parent === null ? null : keyValue(started.parent),
        sourceType: started.sourceType,
      })),
      ended: transition.ended.map((ended) => ({
        occurrence: keyValue(ended.occurrence),
        terminal: ended.terminal,
      })),
      ...(transition.ready === undefined ? {} : { ready: transition.ready.map(keyValue) }),
      ...(transition.activated === undefined ? {} : { activated: transition.activated.map(keyValue) }),
      ...(transition.instances === undefined ? {} : { instances: transition.instances.map(instanceValue) }),
      ...(transition.dropped === undefined ? {} : {
        dropped: transition.dropped.map((fact) => ({ occurrence: keyValue(fact.occurrence), interruptedBy: keyValue(fact.interruptedBy) })),
      }),
    })),
  });
}

export function canonicalOccurrenceText(
  occurrence: ProjectedFlowNodeOccurrence,
): string {
  return JSON.stringify({
    occurrence: keyValue(occurrence.occurrence),
    startRevision: occurrence.startRevision,
    startIndex: occurrence.startIndex,
    sourceType: occurrence.sourceType,
    terminal: occurrence.terminal,
  });
}

function instanceValue(record: ProcessInstanceRecord): ProcessInstanceRecord {
  const { definition } = record;
  return {
    processInstanceId: record.processInstanceId,
    definition: definition === null ? null : {
      key: definition.key,
      namespace: definition.namespace,
      version: definition.version,
      versionTag: definition.versionTag,
      deployment: definition.deployment,
      tenant: definition.tenant,
      sourceSha256: definition.sourceSha256,
    },
    businessKey: record.businessKey,
    caller: record.caller === null ? null : keyValue(record.caller),
  };
}

function keyValue(key: FlowNodeOccurrenceKey): FlowNodeOccurrenceKey {
  return {
    processInstanceId: key.processInstanceId,
    elementId: key.elementId,
    activation: key.activation,
    role: key.role,
  };
}

function integrity(message: string): FlowNodeOccurrenceIntegrityError {
  return new FlowNodeOccurrenceIntegrityError(message);
}
