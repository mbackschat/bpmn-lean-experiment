import assert from "node:assert/strict";

import type { ExecutionPublicationPage, FlowNodeOccurrencePage } from "@bpmn-lean/platform-contracts";
import {
  PostgresqlExecutionRecoveryStep,
  PostgresqlFlowNodeOccurrenceRecoveryStep,
} from "@bpmn-lean/platform-operate";
import type {
  ExecutionPublicationProjectionImage,
  FlowNodeOccurrenceProjectionImage,
  OperateProcessRegistration,
} from "@bpmn-lean/platform-operate";
import type { PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import { readStoredExecutionPublication } from "../../dist/execution-publication-storage.js";
import { readPostgresqlOccurrenceSnapshot } from "../../dist/flow-node-occurrence-storage.js";

/** Recovery is the only writer of the two PostgreSQL projections, so the tests seed them through its steps. */
export type PreparedApply = (session: PostgresqlSession) => Promise<void>;

export function candidateKey(exact: OperateProcessRegistration): Uint8Array {
  return new TextEncoder().encode(exact.instance.processInstanceId);
}

/** What recovery would apply for one execution page of the engine. */
export async function prepareExecution(
  runtime: PostgresqlRuntime,
  exact: OperateProcessRegistration,
  page: ExecutionPublicationPage,
): Promise<PreparedApply> {
  return completed(await new PostgresqlExecutionRecoveryStep({
    runtime,
    gateway: { observe: async () => ({ kind: "available", page }) },
  }).prepare(candidateKey(exact)));
}

/** What recovery would apply for one occurrence page of the engine. */
export async function prepareOccurrence(
  runtime: PostgresqlRuntime,
  exact: OperateProcessRegistration,
  page: FlowNodeOccurrencePage,
): Promise<PreparedApply> {
  return completed(await new PostgresqlFlowNodeOccurrenceRecoveryStep({
    runtime,
    gateway: { observe: async () => ({ kind: "available", page }) },
  }).prepare(candidateKey(exact)));
}

export async function observeExecution(
  runtime: PostgresqlRuntime,
  exact: OperateProcessRegistration,
  page: ExecutionPublicationPage,
): Promise<void> {
  await runtime.transaction(await prepareExecution(runtime, exact, page));
}

export async function observeOccurrence(
  runtime: PostgresqlRuntime,
  exact: OperateProcessRegistration,
  page: FlowNodeOccurrencePage,
): Promise<void> {
  await runtime.transaction(await prepareOccurrence(runtime, exact, page));
}

/** The stored execution, read and judged as recovery reads it. */
export async function readExecution(
  session: PostgresqlSession,
  processInstanceId: string,
): Promise<ExecutionPublicationProjectionImage | null> {
  return (await readStoredExecutionPublication(session, processInstanceId))?.image ?? null;
}

/** The stored occurrences, read and judged as recovery reads them. */
export async function readOccurrences(
  session: PostgresqlSession,
  processInstanceId: string,
): Promise<FlowNodeOccurrenceProjectionImage | null> {
  return (await readPostgresqlOccurrenceSnapshot(session, processInstanceId))?.occurrence ?? null;
}

function completed(result: Readonly<{ kind: string; apply?: PreparedApply }>): PreparedApply {
  assert.equal(result.kind, "complete");
  assert.ok(result.apply);
  return result.apply;
}
