import assert from "node:assert/strict";

import type { ExecutionPublicationPage, FlowNodeOccurrencePage } from "@bpmn-lean/platform-contracts";
import {
  PostgresqlExecutionRecoveryStep,
  PostgresqlFlowNodeOccurrenceRecoveryStep,
  PostgresqlOperateRecoveryCandidateSource,
  readHistoryState,
  readPostgresqlOccurrenceSnapshot,
} from "@bpmn-lean/platform-operate";
import type {
  ExecutionPublicationProjectionImage,
  FlowNodeOccurrenceProjectionImage,
  OperateProcessRegistration,
} from "@bpmn-lean/platform-operate";
import type { PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { foundInstance, recordHistory } from "@bpmn-lean/platform-recovery-runtime";

import { beginReading } from "../../../../foundation/recovery-runtime/test/support/stored-reading.ts";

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
  await noteReading(runtime, exact.instance.processInstanceId);
}

export async function observeOccurrence(
  runtime: PostgresqlRuntime,
  exact: OperateProcessRegistration,
  page: FlowNodeOccurrencePage,
): Promise<void> {
  await runtime.transaction(await prepareOccurrence(runtime, exact, page));
  await noteReading(runtime, exact.instance.processInstanceId);
}

/** Stores a reading of the instance as of now with how far its history came, as the reading does that brings a page. */
export async function noteReading(runtime: PostgresqlRuntime, processInstanceId: string): Promise<void> {
  const before = await foundInstance(runtime, processInstanceId);
  await (await beginReading(runtime, processInstanceId, async () => []))();
  const stored = await readHistoryState(runtime, processInstanceId);
  await recordHistory(runtime, processInstanceId, before, stored?.execution.isWhole === true && stored.steps.isWhole ? "whole" : "goesOn");
}

/** Lets every history count as confirmed long ago, or as one of which nobody knows when. */
export async function confirmedLongAgo(runtime: PostgresqlRuntime): Promise<void> {
  await runtime.query({ text: "UPDATE bpmn_platform.instance_readings SET history_whole_until_epoch_ms = 1" });
}

export async function forgetReadings(runtime: PostgresqlRuntime): Promise<void> {
  await runtime.query({ text: "DELETE FROM bpmn_platform.instance_readings" });
}

/** The stored execution, read and judged as a whole. */
export async function readExecution(
  session: PostgresqlSession,
  processInstanceId: string,
): Promise<ExecutionPublicationProjectionImage | null> {
  return (await readPostgresqlOccurrenceSnapshot(session, processInstanceId))?.execution ?? null;
}

/** The stored occurrences, read and judged as recovery reads them. */
export async function readOccurrences(
  session: PostgresqlSession,
  processInstanceId: string,
): Promise<FlowNodeOccurrenceProjectionImage | null> {
  return (await readPostgresqlOccurrenceSnapshot(session, processInstanceId))?.occurrence ?? null;
}

/** The ended instances of whose histories something would still be read if none of the readings were stored, as after an update. */
export async function unsettledHistories(runtime: PostgresqlRuntime): Promise<readonly string[]> {
  return (await listedHistories(runtime))[0]!;
}

/** That no instance the statistics hold for good is missing from recovery's list: it stays as it is when all instances are looked at. */
export async function assertListsAreWhole(runtime: PostgresqlRuntime): Promise<void> {
  const [listed, ofAll] = await listedHistories(runtime);
  assert.deepEqual(listed, ofAll);
}

async function listedHistories(runtime: PostgresqlRuntime): Promise<readonly (readonly string[])[]> {
  const undone = new Error("only looked");
  const lists: (readonly string[])[] = [];
  await runtime.transaction(async (session) => {
    const list = async () => {
      const keys = await new PostgresqlOperateRecoveryCandidateSource(session as PostgresqlRuntime).listHistories(1_000);
      lists.push(keys.map((key) => Buffer.from(key).toString("utf8")));
    };
    await session.query({ text: "DELETE FROM bpmn_platform.instance_readings" });
    await list();
    await session.query({ text: "UPDATE bpmn_platform.operate_process_instances SET counted = false WHERE counted" });
    await list();
    throw undone;
  }).catch((error: unknown) => { if (error !== undone) throw error; });
  return lists;
}

function completed(result: Readonly<{ kind: string; apply?: PreparedApply }>): PreparedApply {
  assert.equal(result.kind, "complete");
  assert.ok(result.apply);
  return result.apply;
}
