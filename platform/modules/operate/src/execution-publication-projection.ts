import type {
  CurrentCommittedExecution,
  ExecutionPublicationPage,
  PublicationIdentity,
} from "@bpmn-lean/platform-contracts";
import {
  ProcessStatus,
  publicationIdentityForPublicProcessInstance,
  serializeCanonicalExecutionPublicationValue,
} from "@bpmn-lean/platform-contracts";

import {
  ExecutionPublicationIntegrityError,
  ExecutionPublicationProjectionStatus,
} from "./execution-publication-contracts.js";
import type {
  ExecutionPublicationMark,
  ExecutionPublicationProjectionImage,
} from "./execution-publication-contracts.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";

export function createEmptyExecutionPublicationProjection(
  identity: PublicationIdentity,
): ExecutionPublicationProjectionImage {
  return {
    identity: structuredClone(identity),
    status: ExecutionPublicationProjectionStatus.Healthy,
    headRevision: 0,
    producerHeadRevision: null,
    batches: [],
    current: null,
  };
}

/** Whether nothing more can come: the instance ended, or stopped without a BPMN end. */
export function isOver({ state, stopped }: CurrentCommittedExecution): boolean {
  return state.status !== ProcessStatus.Running || stopped !== undefined;
}

/** Whether `image` holds all of an instance that is over, so that no later reading of the engine adds to it. */
export function isFinal(image: ExecutionPublicationProjectionImage): boolean {
  return image.status === ExecutionPublicationProjectionStatus.Healthy && image.current !== null &&
    image.headRevision === image.producerHeadRevision && isOver(image.current);
}

/**
 * `image` after a reading without a page. That the engine has no answer at the moment, or none any more, says nothing
 * against an instance known to have ended outside it. That an instance can be read no more says nothing against one that is
 * retained to its end, and settles no contradiction.
 */
export function markedExecutionPublication(
  image: ExecutionPublicationProjectionImage, status: ExecutionPublicationMark,
): ExecutionPublicationProjectionImage {
  const { EndedOutside, Gap, Unavailable } = ExecutionPublicationProjectionStatus;
  const stays = image.status === EndedOutside ? status === Unavailable
    : status === EndedOutside && (image.status === Gap || isFinal(image));
  return stays ? image : { ...image, status };
}

/** Validates one complete authoritative page against the retained prefix before advancing. */
export function applyExecutionPublicationPage(
  priorValue: ExecutionPublicationProjectionImage,
  pageValue: ExecutionPublicationPage,
): ExecutionPublicationProjectionImage {
  const prior = structuredClone(priorValue);
  const page = structuredClone(pageValue);
  requireSameIdentity(prior.identity, page);
  if (
    page.requestedAfterRevision > prior.headRevision ||
    page.pageThroughRevision < prior.headRevision ||
    (prior.producerHeadRevision !== null &&
      page.headRevision < prior.producerHeadRevision)
  ) {
    throw integrity("publication cursor or producer head is not monotonic");
  }

  const batches = [...prior.batches];
  let headRevision = prior.headRevision;
  for (const batch of page.batches) {
    if (batch.throughRevision <= prior.headRevision) {
      const retained = batches.find(({ fromRevision }) =>
        fromRevision === batch.fromRevision
      );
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
  if (headRevision !== page.pageThroughRevision) {
    throw integrity("publication page does not end at the projected head");
  }
  if (page.headRevision > headRevision && page.batches.length === 0) {
    throw integrity("publication producer omitted an available suffix");
  }

  // A head page may carry no `current` when the engine's head moved while it read the state; the state already
  // retained at this same revision is still the state committed there, so it is kept rather than discarded. A page that
  // ends before its producer's head shows that the retained state is an earlier one.
  const retainedCurrent = headRevision === page.headRevision && prior.current?.revision === headRevision
    ? prior.current
    : null;
  const current = page.current === null || retainedCurrent === null
    ? page.current ?? retainedCurrent
    : withBothReadings(retainedCurrent, page.current);
  if (current !== null) {
    if (current.revision !== headRevision) {
      throw integrity("publication current is not the projected head");
    }
  }
  return {
    identity: prior.identity,
    status: ExecutionPublicationProjectionStatus.Healthy,
    headRevision,
    producerHeadRevision: page.headRevision,
    batches,
    current,
  };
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
      contradicts(retained.stopped, read.stopped)) {
    throw integrity("publication current state changed at an accepted revision");
  }
  const broadcasts = retainedBroadcasts ?? readBroadcasts;
  const stopped = retained.stopped ?? read.stopped;
  return {
    ...retained,
    state: { ...retainedState, ...(broadcasts === undefined ? {} : { broadcasts }) },
    ...(stopped === undefined ? {} : { stopped }),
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
