import type {
  CommittedTransitionBatch,
  CurrentCommittedExecution,
  ExecutionHistoryGap,
  ExecutionPublicationPage,
  PublicationIdentity,
  PublicCommittedExecution,
} from "@bpmn-lean/platform-contracts";
import {
  decodeExecutionPublicationPage,
  ProcessStatus,
  publicationIdentityForPublicProcessInstance,
  serializeCanonicalExecutionPublicationValue,
} from "@bpmn-lean/platform-contracts";

import {
  ExecutionPublicationIntegrityError,
  ExecutionPublicationProjectionStatus,
} from "./execution-publication-contracts.js";
import type {
  ExecutionPublicationHead,
  ExecutionPublicationMark,
  ExecutionPublicationProjectionImage,
} from "./execution-publication-contracts.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";

/**
 * An image that is read on in place: its `batches` and `gaps` are its own, and everything in them is shared. So a history costs
 * one pass over it, however long it is. Whoever holds one gives it up when a page is refused.
 */
type ExecutionFold = Omit<{ -readonly [Key in keyof ExecutionPublicationProjectionImage]: ExecutionPublicationProjectionImage[Key] }, "batches" | "gaps"> & {
  batches: CommittedTransitionBatch[];
  gaps: ExecutionHistoryGap[];
};

function foldOf(image: ExecutionPublicationProjectionImage): ExecutionFold {
  return { ...image, batches: [...image.batches], gaps: [...image.gaps] };
}

export function createEmptyExecutionPublicationProjection(
  identity: PublicationIdentity,
): ExecutionPublicationProjectionImage {
  return {
    identity: structuredClone(identity),
    status: ExecutionPublicationProjectionStatus.Healthy,
    headRevision: 0,
    producerHeadRevision: null,
    batches: [],
    gaps: [],
    current: null,
  };
}

/** Whether nothing more can come: the instance ended, or stopped without a BPMN end. */
export function isOver({ state, stopped }: CurrentCommittedExecution): boolean {
  return state.status !== ProcessStatus.Running || stopped !== undefined;
}

/** What is told of the last state that is retained of an instance. */
export function withRelease(current: CurrentCommittedExecution, isReleased: boolean): PublicCommittedExecution {
  return isReleased && !isOver(current) ? { ...current, released: true } : current;
}

/** Whether the instance goes on no more although its Process did not end, as far as the engine told it. One that an operator released is told as that. */
export function isStopped({ status, current }: Pick<ExecutionPublicationHead, "status" | "current">): boolean {
  const { EndedOutside, Released } = ExecutionPublicationProjectionStatus;
  return status === EndedOutside || (status !== Released && current?.stopped !== undefined);
}

/** Whether `image` holds all of an instance that is over, so that no later reading of the engine adds to it. */
export function isFinal(image: ExecutionPublicationHead): boolean {
  return image.status === ExecutionPublicationProjectionStatus.Healthy && image.current !== null &&
    image.headRevision === image.producerHeadRevision && isOver(image.current);
}

/**
 * `image` after a reading without a page. No such reading says anything against an instance that is retained to its end:
 * the engine forgets it some time later, and then nothing could take the mark away. That the engine has no answer at the
 * moment, or none any more, says nothing against an instance known to have ended outside it. That an instance can be read no
 * more settles no contradiction. A released instance stays released.
 */
export function markedExecutionPublication<Head extends ExecutionPublicationHead>(image: Head, status: ExecutionPublicationMark): Head {
  const { EndedOutside, Gap, Released, Unavailable } = ExecutionPublicationProjectionStatus;
  const stays = isFinal(image) || image.status === Released || (image.status === EndedOutside ? status === Unavailable
    : status === EndedOutside && image.status === Gap);
  return stays ? image : { ...image, status };
}

/** `image` past `gap`, which begins at its head: the page that follows the gap can then be applied. */
export function withExecutionHistoryGap(
  image: ExecutionPublicationProjectionImage, gap: ExecutionHistoryGap,
): ExecutionPublicationProjectionImage {
  const fold = foldOf(image);
  passExecutionHistoryGap(fold, gap);
  return fold;
}

function passExecutionHistoryGap(fold: ExecutionFold, gap: ExecutionHistoryGap): void {
  const { afterRevision, throughRevision } = gap;
  if (afterRevision !== fold.headRevision || throughRevision <= afterRevision) {
    throw integrity("execution history gap does not begin at the projected head");
  }
  fold.status = ExecutionPublicationProjectionStatus.Healthy;
  fold.headRevision = throughRevision;
  fold.producerHeadRevision = Math.max(fold.producerHeadRevision ?? 0, throughRevision);
  fold.gaps.push({ ...gap });
  fold.current = null;
}

/** The `gaps` before, between and after `batches` as read on from `afterRevision`, and where that ends. A break is refused. */
export function readOnWithGaps(
  afterRevision: number, batches: readonly CommittedTransitionBatch[], gaps: readonly ExecutionHistoryGap[],
): Readonly<{ throughRevision: number; passed: readonly ExecutionHistoryGap[] }> {
  let throughRevision = afterRevision;
  const passed: ExecutionHistoryGap[] = [];
  const gapAfter = new Map(gaps.map((gap) => [gap.afterRevision, gap]));
  const passGaps = (): void => {
    for (let gap; (gap = gapAfter.get(throughRevision)) !== undefined;) {
      passed.push(gap);
      ({ throughRevision } = gap);
    }
  };
  passGaps();
  for (const batch of batches) {
    if (batch.fromRevision !== throughRevision) throw new TypeError("a retained execution batch is missing");
    ({ throughRevision } = batch);
    passGaps();
  }
  return { throughRevision, passed };
}

/** The image that a stored header, its batches and its gaps amount to; each is judged as when it was first read. */
export function replayStoredExecutionPublication(
  identity: PublicationIdentity,
  { status, headRevision, producerHeadRevision, current }:
    Pick<ExecutionPublicationProjectionImage, "status" | "headRevision" | "producerHeadRevision" | "current">,
  batches: readonly CommittedTransitionBatch[],
  gaps: readonly ExecutionHistoryGap[],
): ExecutionPublicationProjectionImage {
  const fold = foldOf(createEmptyExecutionPublicationProjection(identity));
  if (headRevision === 0) {
    if (batches.length + gaps.length > 0 || producerHeadRevision !== null || current !== null) {
      throw new TypeError("revision-zero projection retained positive publication content");
    }
    return { ...fold, status };
  }
  if (producerHeadRevision === null) throw new TypeError("positive stored head has no producer head");
  const { throughRevision, passed } = readOnWithGaps(0, batches, gaps);
  if (throughRevision !== headRevision || passed.length !== gaps.length) {
    throw new TypeError("stored publication projection columns disagree");
  }
  const apply = (after: number, through: number, page: Pick<ExecutionPublicationPage, "batches" | "current">): void => {
    foldExecutionPublicationPage(fold, decodeExecutionPublicationPage({
      ...identity, requestedAfterRevision: after, pageThroughRevision: through, headRevision: producerHeadRevision, ...page,
    }, { ...identity, afterRevision: after, limit: 1 }));
  };
  let next = 0;
  for (const batch of batches) {
    for (; gaps[next]?.afterRevision === fold.headRevision; next += 1) passExecutionHistoryGap(fold, gaps[next]!);
    apply(batch.fromRevision, batch.throughRevision, { batches: [batch], current: null });
  }
  for (const gap of gaps.slice(next)) passExecutionHistoryGap(fold, gap);
  if (current !== null) apply(headRevision, headRevision, { batches: [], current });
  return { ...fold, producerHeadRevision, status };
}

/** The batch that begins at `fromRevision`. Retained batches lie in the order of their revisions. */
export function retainedBatchFrom<Batch extends Readonly<{ fromRevision: number }>>(batches: readonly Batch[], fromRevision: number): Batch | undefined {
  let low = 0;
  for (let high = batches.length; low < high;) {
    const middle = (low + high) >>> 1;
    if (batches[middle]!.fromRevision < fromRevision) low = middle + 1;
    else high = middle;
  }
  return batches[low]?.fromRevision === fromRevision ? batches[low] : undefined;
}

/**
 * Validates one complete authoritative page against the retained prefix before advancing. A page asked for before the
 * retained head was reached is a late answer: another call has brought the image further meanwhile. It is no contradiction
 * as long as each of its batches equals the retained one, and it takes neither the head nor the producer's head back. One
 * that adds nothing leaves the image as it is, its status too: it is older than whatever marked it. Batches that lie in a gap
 * are passed over: the occurrences have stopped there for good, so the history could not be made whole with them.
 */
export function applyExecutionPublicationPage(
  prior: ExecutionPublicationProjectionImage,
  page: ExecutionPublicationPage,
): ExecutionPublicationProjectionImage {
  const fold = foldOf(prior);
  return foldExecutionPublicationPage(fold, structuredClone(page)) ? fold : prior;
}

/** What is added to a stored execution. It lacks what came before, so it is never an image, which holds a whole history. */
export type ExecutionPublicationAddition = Readonly<{
  head: ExecutionPublicationHead;
  gaps: readonly ExecutionHistoryGap[];
  batches: readonly CommittedTransitionBatch[];
}>;

/**
 * What `gap`, `null` for none, and the `page` after it add to a stored execution, as `applyExecutionPublicationPage` judges them
 * over the whole history. That is needed only for what a page repeats, so one that does not begin where the stored part ends
 * is refused.
 */
export function continueExecutionPublication(
  prior: ExecutionPublicationHead, gap: ExecutionHistoryGap | null, page: ExecutionPublicationPage,
): ExecutionPublicationAddition {
  const fold: ExecutionFold = { ...prior, batches: [], gaps: [] };
  if (gap !== null) passExecutionHistoryGap(fold, gap);
  if (page.requestedAfterRevision !== fold.headRevision) throw integrity("publication page does not begin at the stored head");
  foldExecutionPublicationPage(fold, structuredClone(page));
  const { batches, gaps, ...head } = fold;
  return { head, gaps, batches };
}

/** What `applyExecutionPublicationPage` makes of `pages`, one after the other, from nothing. */
export function applyExecutionPublicationPages(
  identity: PublicationIdentity, pages: readonly ExecutionPublicationPage[],
): ExecutionPublicationProjectionImage {
  const fold = foldOf(createEmptyExecutionPublicationProjection(identity));
  for (const page of pages) foldExecutionPublicationPage(fold, structuredClone(page));
  return fold;
}

/** Brings `fold` further by `page`, which it keeps parts of, and answers whether the page added anything. */
function foldExecutionPublicationPage(fold: ExecutionFold, page: ExecutionPublicationPage): boolean {
  const prior = { ...fold };
  requireSameIdentity(prior.identity, page);
  const producerHeadRevision = Math.max(prior.producerHeadRevision ?? 0, page.headRevision);
  const late = page.requestedAfterRevision < prior.headRevision;
  if (
    page.requestedAfterRevision > prior.headRevision ||
    (!late && (page.pageThroughRevision < prior.headRevision || page.headRevision < producerHeadRevision))
  ) {
    throw integrity("publication cursor or producer head is not monotonic");
  }

  const { batches } = fold;
  let headRevision = prior.headRevision;
  for (const batch of page.batches) {
    if (batch.throughRevision <= prior.headRevision) {
      if (prior.gaps.some((gap) => gap.afterRevision <= batch.fromRevision && batch.throughRevision <= gap.throughRevision)) continue;
      const retained = retainedBatchFrom(batches, batch.fromRevision);
      if (retained === undefined || !sameJson(retained, batch)) {
        throw integrity("overlapping publication batch changed");
      }
      continue;
    }
    if (batch.fromRevision !== headRevision) {
      throw integrity("publication suffix skipped or split a committed batch");
    }
    for (const record of batch.transitions) {
      if (record.revision !== headRevision + 1) {
        throw integrity("publication record revision is not contiguous");
      }
      headRevision = record.revision;
    }
    if (headRevision !== batch.throughRevision) {
      throw integrity("publication batch range disagrees with its records");
    }
    batches.push(batch);
  }
  if (headRevision !== Math.max(prior.headRevision, page.pageThroughRevision)) {
    throw integrity("publication page does not end at the projected head");
  }
  if (page.headRevision > headRevision && page.batches.length === 0) {
    throw integrity("publication producer omitted an available suffix");
  }

  // A head page may carry no `current` when the engine's head moved while it read the state; the state already
  // retained at this same revision is still the state committed there, so it is kept rather than discarded. A page that
  // ends before its producer's head shows that the retained state is an earlier one.
  const retainedCurrent = headRevision === producerHeadRevision && prior.current?.revision === headRevision
    ? prior.current
    : null;
  const readCurrent = page.headRevision === producerHeadRevision ? page.current : null;
  const current = readCurrent === null || retainedCurrent === null
    ? readCurrent ?? retainedCurrent
    : withBothReadings(retainedCurrent, readCurrent);
  if (current !== null) {
    if (current.revision !== headRevision) {
      throw integrity("publication current is not the projected head");
    }
  }
  if (late && headRevision === prior.headRevision && producerHeadRevision === prior.producerHeadRevision &&
      sameJson(current, prior.current)) {
    return false;
  }
  Object.assign(fold, { status: ExecutionPublicationProjectionStatus.Healthy, headRevision, producerHeadRevision, current });
  return true;
}

/**
 * What two readings of the state at one revision amount to. Only one of them may name why the instance stopped, which can
 * be learned later, or the Signals its last input threw, which the engine does not carry into its next Run. Either stays
 * true at that revision, so a reading without it takes nothing back; anything else must be equal.
 */
function withBothReadings(retained: CurrentCommittedExecution, read: CurrentCommittedExecution): CurrentCommittedExecution {
  const { broadcasts: retainedBroadcasts, ...retainedState } = retained.state;
  const { broadcasts: readBroadcasts, ...readState } = read.state;
  if (!sameJson(retainedState, readState) || contradicts(retainedBroadcasts, readBroadcasts) ||
      contradicts(retained.stopped, read.stopped) || contradicts(retained.stopReason, read.stopReason)) {
    throw integrity("publication current state changed at an accepted revision");
  }
  const broadcasts = retainedBroadcasts ?? readBroadcasts;
  const stopped = retained.stopped ?? read.stopped;
  const stopReason = retained.stopReason ?? read.stopReason;
  return {
    ...retained,
    state: { ...retainedState, ...(broadcasts === undefined ? {} : { broadcasts }) },
    ...(stopped === undefined ? {} : { stopped }),
    ...(stopReason === undefined ? {} : { stopReason }),
  };
}

function contradicts(retained: unknown, read: unknown): boolean {
  return retained !== undefined && read !== undefined && !sameJson(retained, read);
}

export function projectionIdentityFromRegistration(
  registration: Pick<OperateProcessRegistration, "instance">,
): PublicationIdentity {
  return publicationIdentityForPublicProcessInstance(registration.instance);
}

function requireSameIdentity(
  expected: PublicationIdentity,
  page: ExecutionPublicationPage,
): void {
  const actual = {
    definition: page.definition,
    processInstanceId: page.processInstanceId,
  };
  if (!sameJson(expected, actual)) {
    throw integrity("publication public identity changed");
  }
}

function sameJson(left: unknown, right: unknown): boolean {
  const leftBytes = serializeCanonicalExecutionPublicationValue(left);
  const rightBytes = serializeCanonicalExecutionPublicationValue(right);
  return leftBytes.length === rightBytes.length &&
    leftBytes.every((byte, index) => byte === rightBytes[index]);
}

function integrity(message: string): ExecutionPublicationIntegrityError {
  return new ExecutionPublicationIntegrityError(message);
}
