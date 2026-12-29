import type {
  ExecutionHistoryGap,
  ExecutionPublicationPage,
} from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";

import type {
  ExecutionPublicationHead,
} from "./execution-publication-contracts.js";
import {
  continueExecutionPublication,
  createEmptyExecutionPublicationProjection,
  isFinal,
  projectionIdentityFromRegistration,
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
import { isOverForGood, settleExecutionContribution } from "./postgresql-step-statistics.js";
import type { PreparedSteps } from "./postgresql-step-statistics.js";

/** What the engine can no longer reach of an instance after the retained head, which `page` then follows. */
export type PreparedExecutionGap = Readonly<{ throughRevision: number; early: boolean }>;

/** `gap` as it is stored after `head`, noticed at `noticedAtEpochMs`. */
export function gapAfterHead(head: ExecutionPublicationHead, { throughRevision, early }: PreparedExecutionGap, noticedAtEpochMs: number): ExecutionHistoryGap {
  return { afterRevision: head.headRevision, throughRevision, noticedAtEpochMs, ...(early ? { early } : {}) };
}

/**
 * Applies one prepared suffix inside the caller's existing lease-fenced transaction, with the gap before it, if any. Nothing
 * else but a mark writes executions. The end closes the registration.
 */
export async function applyPreparedExecutionPublicationPage(
  session: PostgresqlSession,
  expectedRegistration: OperateProcessRegistration,
  expectedHead: ExecutionPublicationHead | null,
  page: ExecutionPublicationPage,
  gap: PreparedExecutionGap | null,
  steps: PreparedSteps,
): Promise<void> {
  const { unknownToEngine } = await requirePreparedExecution(session, expectedRegistration, expectedHead);
  const prior = expectedHead ?? createEmptyExecutionPublicationProjection(
    projectionIdentityFromRegistration(expectedRegistration),
  );
  const added = continueExecutionPublication(prior, gap === null ? null : gapAfterHead(prior, gap, await databaseTime(session)), page);
  const next = added.head;
  await writeAppliedExecutionPublication(session, prior, added);
  if (gap !== null) await loseFlowNodeOccurrences(session, expectedRegistration);
  if (isFinal(next)) await closeFinishedRegistration(session, next.identity.processInstanceId);
  else await noteHistoryRead(session, next);
  if (unknownToEngine) await noteKnownToEngine(session, next.identity.processInstanceId);
  // The reason of a stop, or an end without a new step, can arrive after the last occurrences, which nothing writes again then.
  if (gap !== null || isOverForGood(prior) || isOverForGood(next)) {
    await settleExecutionContribution(session, expectedRegistration, prior, next, steps);
  }
}

async function databaseTime(session: PostgresqlSession): Promise<number> {
  const { rows: [row] } = await session.query({ text: "SELECT floor(extract(epoch FROM clock_timestamp()) * 1000)::text AS now_epoch_ms" });
  return Number(row?.now_epoch_ms);
}

/** Closes the registration of the retained execution, which holds all of an instance that is over (`isFinal`). */
export async function applyPreparedExecutionPublicationEnd(
  session: PostgresqlSession,
  expectedRegistration: OperateProcessRegistration,
  finalHead: ExecutionPublicationHead,
): Promise<void> {
  await requirePreparedExecution(session, expectedRegistration, finalHead);
  await closeFinishedRegistration(session, finalHead.identity.processInstanceId);
}

/** Writes the prepared classification `marked` of the retained execution, as `applyPreparedExecutionPublicationPage` writes a page. */
export async function applyPreparedExecutionPublicationMark(
  session: PostgresqlSession,
  expectedRegistration: OperateProcessRegistration,
  expectedHead: ExecutionPublicationHead | null,
  marked: ExecutionPublicationHead,
  steps: PreparedSteps,
): Promise<void> {
  const { unknownToEngine } = await requirePreparedExecution(session, expectedRegistration, expectedHead);
  await writeExecutionPublicationHeader(session, marked);
  await noteHistoryRead(session, marked);
  if (unknownToEngine) await noteKnownToEngine(session, marked.identity.processInstanceId);
  await settleExecutionContribution(session, expectedRegistration, expectedHead, marked, steps);
}

/** Notes that the engine did not know the instance when it was asked for what follows the retained head. */
export async function applyPreparedUnknownToEngine(
  session: PostgresqlSession,
  expectedRegistration: OperateProcessRegistration,
  expectedHead: ExecutionPublicationHead | null,
): Promise<void> {
  await requirePreparedExecution(session, expectedRegistration, expectedHead);
  await noteUnknownToEngine(session, expectedRegistration.instance.processInstanceId);
}

/** Notes that the engine knows the instance again although it has no page of it at the moment. */
export async function applyPreparedKnownToEngine(
  session: PostgresqlSession,
  expectedRegistration: OperateProcessRegistration,
  expectedHead: ExecutionPublicationHead | null,
): Promise<void> {
  await requirePreparedExecution(session, expectedRegistration, expectedHead);
  await noteKnownToEngine(session, expectedRegistration.instance.processInstanceId);
}

/** Locks the instance's projections and requires them to be what was prepared from, without reading the history again. */
async function requirePreparedExecution(
  session: PostgresqlSession,
  expectedRegistration: OperateProcessRegistration,
  expectedHead: ExecutionPublicationHead | null,
): Promise<StoredExecutionHead> {
  const { processInstanceId } = expectedRegistration.instance;
  await lockProjectedInstance(session, processInstanceId);
  const stored = await readStoredExecutionHead(session, processInstanceId);
  if (
    stored === null ||
    !sameRegistration(stored.registration, expectedRegistration) ||
    !sameExecutionHead(stored.head, expectedHead)
  ) {
    throw new PostgresqlOperateRecoveryFenceError();
  }
  return stored;
}
