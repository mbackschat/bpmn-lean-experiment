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
  withExecutionHistoryGap,
} from "./execution-publication-projection.js";
import {
  closeFinishedRegistration,
  lockProjectedInstance,
  noteHistoryRead,
  noteKnownToEngine,
  noteUnknownToEngine,
  readStoredExecutionHead,
  sameExecutionHead,
  sameRegistration,
  writeAppliedExecutionPublication,
  writeExecutionPublicationHeader,
} from "./execution-publication-storage.js";
import type { StoredExecutionHead } from "./execution-publication-storage.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import { loseFlowNodeOccurrences } from "./postgresql-flow-node-occurrence-recovery-storage.js";
import { PostgresqlOperateRecoveryFenceError } from "./postgresql-operate-recovery-step.js";
import { settleStoredStepContribution } from "./postgresql-step-statistics.js";

/** What the engine can no longer reach of an instance after the retained head, which `page` then follows. */
export type PreparedExecutionGap = Readonly<{ throughRevision: number; early: boolean }>;

/** `image` past `gap`, `null` for none, noticed at `noticedAtEpochMs`. */
export function pastPreparedGap(
  image: ExecutionPublicationProjectionImage, gap: PreparedExecutionGap | null, noticedAtEpochMs: number,
): ExecutionPublicationProjectionImage {
  if (gap === null) return image;
  const { throughRevision, early } = gap;
  return withExecutionHistoryGap(image, { afterRevision: image.headRevision, throughRevision, noticedAtEpochMs, ...(early ? { early } : {}) });
}

/**
 * Applies one prepared suffix inside the caller's existing lease-fenced transaction, with the gap before it, if any. Nothing
 * else but a mark writes executions. The end closes the registration.
 */
export async function applyPreparedExecutionPublicationPage(
  session: PostgresqlSession,
  expectedRegistration: OperateProcessRegistration,
  expectedImage: ExecutionPublicationProjectionImage | null,
  page: ExecutionPublicationPage,
  gap: PreparedExecutionGap | null = null,
): Promise<void> {
  const { unknownToEngine } = await requirePreparedExecution(session, expectedRegistration, expectedImage);
  const prior = expectedImage ?? createEmptyExecutionPublicationProjection(
    projectionIdentityFromRegistration(expectedRegistration),
  );
  const next = applyExecutionPublicationPage(pastPreparedGap(prior, gap, gap === null ? 0 : await databaseTime(session)), page);
  await writeAppliedExecutionPublication(session, prior, next);
  if (gap !== null) await loseFlowNodeOccurrences(session, expectedRegistration);
  if (isFinal(next)) await closeFinishedRegistration(session, next.identity.processInstanceId);
  else await noteHistoryRead(session, next);
  if (unknownToEngine) await noteKnownToEngine(session, next.identity.processInstanceId);
  // The reason of a stop, or an end without a new step, can arrive after the last occurrences, which nothing writes again then.
  if (gap !== null || isOverForGood(prior) || isOverForGood(next)) await settleStoredStepContribution(session, expectedRegistration);
}

async function databaseTime(session: PostgresqlSession): Promise<number> {
  const { rows: [row] } = await session.query({ text: "SELECT floor(extract(epoch FROM clock_timestamp()) * 1000)::text AS now_epoch_ms" });
  return Number(row?.now_epoch_ms);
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
  const { unknownToEngine } = await requirePreparedExecution(session, expectedRegistration, expectedImage);
  await writeExecutionPublicationHeader(session, marked);
  await noteHistoryRead(session, marked);
  if (unknownToEngine) await noteKnownToEngine(session, marked.identity.processInstanceId);
  await settleStoredStepContribution(session, expectedRegistration);
}

/** Notes that the engine did not know the instance when it was asked for what follows the retained image. */
export async function applyPreparedUnknownToEngine(
  session: PostgresqlSession,
  expectedRegistration: OperateProcessRegistration,
  expectedImage: ExecutionPublicationProjectionImage | null,
): Promise<void> {
  await requirePreparedExecution(session, expectedRegistration, expectedImage);
  await noteUnknownToEngine(session, expectedRegistration.instance.processInstanceId);
}

/** Notes that the engine knows the instance again although it has no page of it at the moment. */
export async function applyPreparedKnownToEngine(
  session: PostgresqlSession,
  expectedRegistration: OperateProcessRegistration,
  expectedImage: ExecutionPublicationProjectionImage | null,
): Promise<void> {
  await requirePreparedExecution(session, expectedRegistration, expectedImage);
  await noteKnownToEngine(session, expectedRegistration.instance.processInstanceId);
}

/** Whether the instance can have a final contribution. That of a running one follows its occurrences alone. */
function isOverForGood(image: ExecutionPublicationProjectionImage): boolean {
  return isFinal(image) || image.status === ExecutionPublicationProjectionStatus.EndedOutside;
}

/** Locks the instance's projections and requires them to be what was prepared from, without reading the history again. */
async function requirePreparedExecution(
  session: PostgresqlSession,
  expectedRegistration: OperateProcessRegistration,
  expectedImage: ExecutionPublicationProjectionImage | null,
): Promise<StoredExecutionHead> {
  const { processInstanceId } = expectedRegistration.instance;
  await lockProjectedInstance(session, processInstanceId);
  const stored = await readStoredExecutionHead(session, processInstanceId);
  if (
    stored === null ||
    !sameRegistration(stored.registration, expectedRegistration) ||
    !sameExecutionHead(stored.head, expectedImage)
  ) {
    throw new PostgresqlOperateRecoveryFenceError();
  }
  return stored;
}
