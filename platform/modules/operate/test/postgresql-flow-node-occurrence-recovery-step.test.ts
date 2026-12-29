/**
 * The occurrence recovery reads its own projection together with the execution's. An execution that is not whole at the
 * moment is an ordinary state of a running instance: the step waits for it and never calls it corruption, because a
 * failed lease is never claimed again.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  ExecutionPublicationProjectionStatus,
  FlowNodeOccurrenceProjectionStatus,
  PostgresqlFlowNodeOccurrenceRecoveryStep,
  PostgresqlOperateRecoveryFenceError,
} from "@bpmn-lean/platform-operate";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { ExecutionPublicationProjectionImage, FlowNodeOccurrenceProjectionImage } from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery } from "@bpmn-lean/platform-postgresql-runtime";

import { firstPage, headOnlyPage, headPageWithoutCurrent, registration, secondPage } from "./execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage } from "./flow-node-occurrence-fixture.ts";
import { longExecution, longPages } from "./long-history-fixture.ts";
import { storedEndRow, storedExecution, storedOccurrences } from "./stored-occurrence-pair-fixture.ts";

/** The stored row of an engine that was found. */
const storedEngine = {
  revision: "1", first_run_id: "run-1", recorded_at_epoch_ms: "1", same_since_epoch_ms: "1", seen_run_started_at_epoch_ms: "1", seen_history_length: "1", seen_at_epoch_ms: "1", older_since_epoch_ms: null,
};
const key = new TextEncoder().encode(registration.instance.processInstanceId);
const whole = storedExecution(firstPage());
const retained = storedOccurrences(occurrenceFirstPage(), whole);
const withoutState = storedExecution(firstPage(), headPageWithoutCurrent(secondPage()));

type Pair = Readonly<{ execution: ExecutionPublicationProjectionImage | null; occurrence: FlowNodeOccurrenceProjectionImage | null }>;

/** Prepares the step over one stored pair; the producer answers the page that follows the retained occurrences. */
async function prepare(pair: Pair) {
  let observed = 0;
  const result = await new PostgresqlFlowNodeOccurrenceRecoveryStep({
    runtime: { query: async () => ({ rows: [storedEndRow(pair.execution, pair.occurrence)] }) } as never,
    gateway: { observe: async () => (observed += 1, { kind: "available", page: occurrenceSecondPage() }) },
  }).prepare(key);
  return { result, observed };
}

test("the step waits for an execution that is not whole and completes once it is", async () => {
  for (const [label, execution] of Object.entries({
    "the head moved while the state was read": withoutState,
    "behind its producer": storedExecution(firstPage(3)),
    "a gap": { ...whole, status: ExecutionPublicationProjectionStatus.Gap },
    "unavailable": { ...whole, status: ExecutionPublicationProjectionStatus.Unavailable },
  })) {
    const { result, observed } = await prepare({ execution, occurrence: retained });
    assert.deepEqual(result, { kind: "retry", reason: "executionAuthorityNotReady", cause: null }, label);
    assert.equal(observed, 0, label);
  }
  const caughtUp = storedExecution(firstPage(), headPageWithoutCurrent(secondPage()), headOnlyPage(3, true));
  const { result, observed } = await prepare({ execution: caughtUp, occurrence: retained });
  assert.deepEqual([result.kind, observed], ["complete", 1]);
});

test("occurrences that do not meet the execution at their head are corruption, whether it is whole or not", async () => {
  const [batch] = retained.batches;
  const open = retained.occurrences.map((each) => each.terminal === null ? { ...each, startRevision: 3 } : each);
  for (const [label, pair] of Object.entries<Pair>({
    "the last batch is lost, whole execution": { execution: whole, occurrence: { ...retained, batches: [] } },
    "the last batch ends elsewhere, no state": { execution: withoutState, occurrence: { ...retained, batches: [{ ...batch!, throughRevision: 1 }] } },
    "a producer head beyond the execution": { execution: storedExecution(firstPage(3)), occurrence: { ...retained, producerHeadRevision: 3 } },
    "an open occurrence from after the head, no state": { execution: withoutState, occurrence: { ...retained, occurrences: open } },
    "an execution that does not follow the occurrences": { execution: { ...storedExecution(firstPage(), secondPage()), batches: whole.batches }, occurrence: retained },
    "no execution": { execution: null, occurrence: retained },
  })) {
    const { result, observed } = await prepare(pair);
    assert.deepEqual([result.kind, "code" in result ? result.code : null, observed], ["fail", "storedCorruption", 0], label);
  }
});

test("an instance that takes an input between any two readings is read all the same, up to its stored execution", async () => {
  const pages = longPages(6);
  const batches = pages.occurrences.flatMap((page) => page.batches);
  let occurrence: FlowNodeOccurrenceProjectionImage | null = null;
  const read = async (stored: number, engine: number, seenAtEpochMs: string | null = String(1_000 + stored)) => {
    const execution = longExecution(stored);
    const row = { ...storedEndRow(execution, occurrence), execution_observed_at_epoch_ms: seenAtEpochMs };
    const from = occurrence?.headRevision ?? 0;
    const page = { ...pages.occurrences[0]!, requestedAfterRevision: from, pageThroughRevision: engine, headRevision: engine, batches: batches.slice(from, engine) };
    const result = await new PostgresqlFlowNodeOccurrenceRecoveryStep({
      runtime: { query: async () => ({ rows: [row] }) } as never, gateway: { observe: async () => ({ kind: "available", page }) },
    }).prepare(key);
    const headers: unknown[] = [];
    if (result.kind === "complete") await result.apply({ query: async ({ text, values }: PostgresqlQuery) => {
      if (text.includes("INSERT INTO bpmn_platform.operate_flow_node_occurrence_publications")) headers.push(values?.slice(2));
      if (text.includes("operate_step_") || (occurrence === null && text.includes("FROM bpmn_platform.operate_flow_node_occurrence_publications"))) return { rows: [], rowCount: 0 };
      return { rows: [row], rowCount: 1 };
    } } as never);
    if (headers.length > 0) occurrence = storedOccurrences({ ...page, requestedAfterRevision: 0, pageThroughRevision: stored, headRevision: stored, batches: batches.slice(0, stored) }, execution);
    return [result.kind, headers];
  };
  // They are whole as the execution was seen, and not as of now, when the engine is further already.
  assert.deepEqual(await read(2, 3), ["complete", [["healthy", 2, 2, false, 1_002]]]);
  assert.deepEqual(await read(3, 5), ["complete", [["healthy", 3, 3, false, 1_003]]]);
  assert.deepEqual(await read(3, 5), ["retry", []], "the execution has to go on first");
  assert.deepEqual(await read(4, 6, null), ["complete", [["healthy", 4, 4, false, null]]]);
  assert.deepEqual(await read(6, 6), ["complete", [["healthy", 6, 6, true, null]]], "seen now");
});

test("a page whose batches do not end where the stored execution does is a contradiction, also beyond it", async () => {
  const [first, second] = longPages(2).occurrences.map((page) => page.batches[0]!);
  const joined = { ...first!, throughRevision: 2, transitions: [...first!.transitions, ...second!.transitions] };
  const page = { ...occurrenceFirstPage(), batches: [joined] };
  const result = await new PostgresqlFlowNodeOccurrenceRecoveryStep({
    runtime: { query: async () => ({ rows: [storedEndRow(longExecution(1), null)] }) } as never, gateway: { observe: async () => ({ kind: "available", page }) },
  }).prepare(key);
  assert.deepEqual([result.kind, "code" in result ? result.code : null], ["fail", "changedOverlap"]);
});

test("a prepared page is fenced off when the execution stopped being whole meanwhile", async () => {
  const caughtUp = storedExecution(firstPage(), secondPage());
  const { result } = await prepare({ execution: caughtUp, occurrence: retained });
  assert.equal(result.kind, "complete");
  const apply = async (execution: ExecutionPublicationProjectionImage, registered: object = {}) => {
    const written: string[] = [];
    await (result as Extract<typeof result, { kind: "complete" }>).apply({
      query: async ({ text }: PostgresqlQuery) => {
        if (!/^\s*(?:SELECT|WITH)/u.test(text)) written.push(text);
        if (text.includes("operate_step_")) return { rows: [], rowCount: 0 };
        return { rows: [{ ...storedEndRow(execution, retained), ...registered }], rowCount: 1 };
      },
    } as never).catch((error: unknown) => {
      assert.deepEqual(written, []);
      throw error;
    });
    return written.length;
  };
  await assert.rejects(apply({ ...caughtUp, current: null }), PostgresqlOperateRecoveryFenceError);
  await assert.rejects(apply(caughtUp, { registration_ordinal: "7" }), PostgresqlOperateRecoveryFenceError);
  assert.ok(await apply(caughtUp) > 0);
  assert.ok(await apply(caughtUp, { observation: "closed", registration_observation: "closed" }) > 0, "the end of the execution was stored meanwhile");
  assert.equal(retained.status, FlowNodeOccurrenceProjectionStatus.Healthy);
});

test("the steps of an ended instance that Temporal deleted are lost once the engine of the store was found for an hour", async () => {
  const now = 10 * 3_600_000;
  const over = storedExecution(firstPage(3), { ...secondPage(), current: { ...secondPage().current!, stopped: "endedOutsideEngine" } });
  const found = { firstRunId: "run-1" };
  const attempt = async ({ look = "same", execution = over, row = {} }: Readonly<{ look?: string; execution?: ExecutionPublicationProjectionImage; row?: object }>) => {
    const asked: string[] = [];
    const result = await new PostgresqlFlowNodeOccurrenceRecoveryStep({
      runtime: { query: async () => ({ rows: [storedEndRow(execution, retained)] }) } as never,
      gateway: { observe: async () => (asked.push("steps"), { kind: "notFound" }) },
      population: { look: async () => (asked.push("engine"), { look, bound: true, known: found, failure: null } as never) },
    }).prepare(key);
    const written: unknown[] = [];
    if ("apply" in result && result.apply !== undefined) await result.apply({ query: async ({ text, values }: PostgresqlQuery) => {
      if (text.includes("operate_engine_population")) {
        assert.match(text, /FOR SHARE$/u);
        return { rows: [{ ...storedEngine, same_since_epoch_ms: String(now - 3_600_000), now_epoch_ms: String(now), ...row }], rowCount: 1 };
      }
      if (text.includes("operate_step_")) return { rows: [], rowCount: 0 };
      if (text.includes("INSERT INTO")) written.push(values?.slice(2, 4));
      return { rows: [storedEndRow(execution, retained)], rowCount: 1 };
    } } as never);
    return [result.kind, "cause" in result && result.cause?.error instanceof DiagnosedFailure ? result.cause.error.diagnosis : null, asked, written.length];
  };
  const unknown = ["undecided", FailureDiagnosis.ExecutionHistoryUnknown, ["steps", "engine"]];
  // Where the engine is found, the log does not promise to ask without end.
  const stepsGone = ["undecided", FailureDiagnosis.StepHistoryUnknown, ["steps", "engine"]];
  assert.deepEqual(await attempt({}), [...stepsGone, 1]);
  for (const look of ["other", "absent", "ended", "unanswered"]) assert.deepEqual(await attempt({ look }), [...unknown, 0], look);
  for (const row of [
    { same_since_epoch_ms: String(now - 3_599_999) }, { same_since_epoch_ms: null }, { older_since_epoch_ms: "1" }, { first_run_id: "run-2" },
  ]) assert.deepEqual(await attempt({ row }), [...stepsGone, 0], JSON.stringify(row));
  assert.deepEqual(await attempt({ execution: whole }), ["undecided", null, ["steps"], 0], "of one that is not over the release decides");
});

test("the step marks, once, that the steps of an ended instance can be read no more, and goes on asking", async () => {
  const further = storedExecution(firstPage(3), { ...secondPage(), current: { ...secondPage().current!, stopped: "endedOutsideEngine" } });
  const attempt = async (occurrence: FlowNodeOccurrenceProjectionImage | null, answer: object, stopped = further, underLock: object = storedEndRow(stopped, occurrence)) => {
    const result = await new PostgresqlFlowNodeOccurrenceRecoveryStep({
      runtime: { query: async () => ({ rows: [storedEndRow(stopped, occurrence)] }) } as never,
      gateway: { observe: async () => answer },
    }).prepare(key);
    const written: unknown[] = [];
    if ("apply" in result && result.apply !== undefined) {
      await result.apply({ query: async ({ text, values }: PostgresqlQuery) => {
        if (text.includes("operate_step_")) return { rows: [], rowCount: 0 };
        if (text.includes("INSERT INTO")) written.push(values?.slice(2, 4));
        if (occurrence === null && text.includes("FROM bpmn_platform.operate_flow_node_occurrence_publications")) return { rows: [], rowCount: 0 };
        return { rows: [underLock], rowCount: 1 };
      } } as never);
    }
    return [result.kind, written];
  };
  const ended = { kind: "unavailable", stopped: "endedOutsideEngine" };
  const marked = { ...retained, status: FlowNodeOccurrenceProjectionStatus.EndedOutside };
  assert.deepEqual(await attempt(null, ended), ["undecided", [["endedOutside", 0]]]);
  assert.deepEqual(await attempt(retained, ended), ["undecided", [["endedOutside", 2]]]);
  assert.deepEqual(await attempt(marked, ended), ["undecided", []]);
  assert.deepEqual(await attempt(marked, { kind: "notFound" }), ["undecided", []], "Temporal deleted it since");
  assert.deepEqual(await attempt(marked, { kind: "unavailable" }), ["retry", []]);
  assert.deepEqual(await attempt(retained, { kind: "notFound" }), ["undecided", []], "the engine may know it again");
  assert.deepEqual(await attempt(retained, { kind: "integrityFailure" }), ["fail", []]);
  // All the steps of an instance that is over are no less whole for an engine that can tell them no more.
  const over = storedExecution({ ...firstPage(), current: { ...firstPage().current!, stopped: "endedOutsideEngine" } });
  assert.deepEqual(await attempt(retained, ended, over), ["undecided", []]);
  assert.deepEqual(await attempt(retained, { kind: "notFound" }, over), ["undecided", []], "Temporal deleted it since");
  for (const observation of ["active", "closed"]) {
    assert.deepEqual(await attempt(retained, ended, whole, { ...storedEndRow(over, retained), observation, registration_observation: observation }), ["undecided", []], "the stop was stored while the engine was asked");
  }
  assert.deepEqual(await attempt(retained, ended, whole), ["undecided", [["endedOutside", 2]]]);
});

test("an unknown instance is told where only its occurrences are missing, since its execution is read no more, and is not marked", async () => {
  const over = storedExecution(firstPage(3), { ...secondPage(), current: { ...secondPage().current!, stopped: "endedOutsideEngine" } });
  const asked = async (execution: ExecutionPublicationProjectionImage, occurrence: FlowNodeOccurrenceProjectionImage | null) => {
    const result = await new PostgresqlFlowNodeOccurrenceRecoveryStep({
      runtime: { query: async () => ({ rows: [storedEndRow(execution, occurrence)] }) } as never,
      gateway: { observe: async () => ({ kind: "notFound" }) },
    }).prepare(key);
    const error = result.cause?.error;
    return [result.kind, "apply" in result && result.apply !== undefined, error instanceof DiagnosedFailure ? error.diagnosis : null];
  };
  for (const occurrence of [null, retained]) assert.deepEqual(await asked(over, occurrence), ["undecided", false, FailureDiagnosis.ExecutionHistoryUnknown]);
  assert.deepEqual(await asked(over, { ...retained, status: FlowNodeOccurrenceProjectionStatus.EndedOutside }), ["undecided", false, null], "nothing is missing");
  assert.deepEqual(await asked(whole, retained), ["undecided", false, null], "the step of the execution tells of one that runs");
});
