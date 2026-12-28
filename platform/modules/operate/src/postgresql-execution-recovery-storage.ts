import type {
  ExecutionPublicationPage,
} from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";

import { ExecutionPublicationProjectionStatus } from "./execution-publication-contracts.js";
import type {
  ExecutionPublicationProjectionImage,
} from "./execution-publication-contracts.js";
import {
  applyExecutionPublicationPage,
  createEmptyExecutionPublicationProjection,
  isFinal,
  projectionIdentityFromRegistration,
} from "./execution-publication-projection.js";
import {
  closeFinishedRegistration,
  lockProjectedInstance,
  readStoredExecutionPublication,
  sameCanonicalValue,
  sameRegistration,
  writeAppliedExecutionPublication,
  writeExecutionPublicationHeader,
} from "./execution-publication-storage.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import { PostgresqlOperateRecoveryFenceError } from "./postgresql-operate-recovery-step.js";
import { settleStoredStepContribution } from "./postgresql-step-statistics.js";

/** Applies one prepared suffix inside the caller's existing lease-fenced transaction. Nothing else but a mark writes executions. The end closes the registration. */
export async function applyPreparedExecutionPublicationPage(
  session: PostgresqlSession,
  expectedRegistration: OperateProcessRegistration,
  expectedImage: ExecutionPublicationProjectionImage | null,
  page: ExecutionPublicationPage,
): Promise<void> {
  await requirePreparedExecution(session, expectedRegistration, expectedImage);
  const prior = expectedImage ?? createEmptyExecutionPublicationProjection(
    projectionIdentityFromRegistration(expectedRegistration),
  );
  const next = applyExecutionPublicationPage(prior, page);
  await writeAppliedExecutionPublication(session, prior, next);
  if (isFinal(next)) await closeFinishedRegistration(session, next.identity.processInstanceId);
  // The reason of a stop, or an end without a new step, can arrive after the last occurrences, which nothing writes again then.
  if (isOverForGood(prior) || isOverForGood(next)) await settleStoredStepContribution(session, expectedRegistration);
}

/** Closes the registration of the retained image, which holds all of an instance that is over (`isFinal`). */
export async function applyPreparedExecutionPublicationEnd(
  session: PostgresqlSession,
  expectedRegistration: OperateProcessRegistration,
  finalImage: ExecutionPublicationProjectionImage,
): Promise<void> {
  await requirePreparedExecution(session, expectedRegistration, finalImage);
  await closeFinishedRegistration(session, finalImage.identity.processInstanceId);
}

/** Writes the prepared classification `marked` of the retained image, as `applyPreparedExecutionPublicationPage` writes a page. */
export async function applyPreparedExecutionPublicationMark(
  session: PostgresqlSession,
  expectedRegistration: OperateProcessRegistration,
  expectedImage: ExecutionPublicationProjectionImage | null,
  marked: ExecutionPublicationProjectionImage,
): Promise<void> {
  await requirePreparedExecution(session, expectedRegistration, expectedImage);
  await writeExecutionPublicationHeader(session, marked);
  await settleStoredStepContribution(session, expectedRegistration);
}

/** Whether the instance can have a final contribution. That of a running one follows its occurrences alone. */
function isOverForGood(image: ExecutionPublicationProjectionImage): boolean {
  return isFinal(image) || image.status === ExecutionPublicationProjectionStatus.EndedOutside;
}

/** Locks the instance's projections and requires them to be what was prepared from. */
async function requirePreparedExecution(
  session: PostgresqlSession,
  expectedRegistration: OperateProcessRegistration,
  expectedImage: ExecutionPublicationProjectionImage | null,
): Promise<void> {
  const { processInstanceId } = expectedRegistration.instance;
  await lockProjectedInstance(session, processInstanceId);
  const stored = await readStoredExecutionPublication(session, processInstanceId);
  if (
    stored === null ||
    !sameRegistration(stored.registration, expectedRegistration) ||
    !sameCanonicalValue(stored.image, expectedImage)
  ) {
    throw new PostgresqlOperateRecoveryFenceError();
  }
}
