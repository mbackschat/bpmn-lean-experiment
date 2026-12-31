import assert from "node:assert/strict";
import { mkdtemp, readdir, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import {
  encodeStepContribution,
  FlowNodeOccurrenceStoredValueError,
  PostgresqlExecutionProjectionReader,
  PostgresqlExecutionRecoveryStep,
  PostgresqlFlowNodeOccurrenceRecoveryStep,
  readPostgresqlOccurrenceSnapshot,
  SqliteExecutionPublicationRepository,
  SqliteFlowNodeOccurrenceRepository,
  SqliteProcessInstanceRepository,
  stepContribution,
  stepCounts,
} from "@bpmn-lean/platform-operate";
import type { ExecutionPublicationProjectionImage, FlowNodeOccurrenceProjectionImage } from "@bpmn-lean/platform-operate";

import { completedPage, firstPage, headOnlyPage, registration, secondPage } from "./execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage } from "./flow-node-occurrence-fixture.ts";
import { longExecution, longOccurrences, longPages, pagedExecution } from "./long-history-fixture.ts";
import { projectionRows } from "./projection-rows-fixture.ts";
import { counted, readingWork } from "./reading-work.ts";
import { executionRows, storedEndRow, storedExecution, storedOccurrences, storedPairRow } from "./stored-occurrence-pair-fixture.ts";

const id = registration.instance.processInstanceId;

/** A session that answers each statement with `rows`, each look at whose positions is counted by `look`. */
const session = (rows: readonly unknown[], look: () => void) => ({ query: async () => ({ rows: counted(rows, look) }) }) as never;

/** `image` whose every second step can no longer be reached. */
function withGaps(image: ExecutionPublicationProjectionImage): ExecutionPublicationProjectionImage {
  const lost = image.batches.filter((_, index) => index % 2 === 1);
  return {
    ...image, batches: image.batches.filter((_, index) => index % 2 === 0),
    gaps: lost.map(({ fromRevision, throughRevision }) => ({ afterRevision: fromRevision, throughRevision, noticedAtEpochMs: 5_000 })),
  };
}

test("a stored history is judged as its pages were when they were first read, whatever they left", async () => {
  let seed = 1;
  const choose = (below: number) => {
    seed = seed * 48_271 % 2_147_483_647;
    return seed % below;
  };
  const read = async (image: ExecutionPublicationProjectionImage) => (await readPostgresqlOccurrenceSnapshot(session([storedPairRow(image, null)], () => {}), id))?.execution;
  for (let history = 0; history < 200; history += 1) {
    const image = pagedExecution(2 + choose(12), choose);
    assert.deepEqual(await read(image), image);
    const without = choose(image.batches.length);
    const last = image.batches.at(-1)!;
    const damaged: Readonly<Record<string, Partial<ExecutionPublicationProjectionImage>>> = {
      "a step is lost": { batches: image.batches.filter((_, index) => index !== without), gaps: image.gaps },
      "a gap covers a step": { gaps: [...image.gaps, { afterRevision: last.fromRevision, throughRevision: last.throughRevision, noticedAtEpochMs: 5_000 }] },
      "the head lies past the steps": { headRevision: image.headRevision + 1 },
      "the engine's head lies before the last step": { producerHeadRevision: last.throughRevision - 1 },
      "the state is of an earlier revision": { current: { ...(image.current ?? longExecution(1).current!), revision: image.headRevision - 1 } },
    };
    for (const [name, change] of Object.entries(damaged)) {
      if (image.batches.length > 1 || change.batches === undefined) await assert.rejects(read({ ...image, ...change }), FlowNodeOccurrenceStoredValueError, `${name}: ${JSON.stringify(image)}`);
    }
  }
});

/** The tables that a history grows in, and the statements that read only where one ends or what is open. */
const readsAnEnd = (text: string) => /last_batch_revision|AS last_occurrence_revision|SELECT 1 AS open/u.test(text);
const historyTables = /operate_(?:execution_publication_batches|execution_publication_records|flow_node_occurrence_batches|flow_node_occurrences)\b/u;

/** What recovery stores of the count while an instance runs: that of the steps up to their head. */
function carried(execution: ExecutionPublicationProjectionImage, occurrences: FlowNodeOccurrenceProjectionImage | null): string | null {
  if (occurrences === null) return null;
  return encodeStepContribution(stepContribution(id, execution, occurrences) ??
    { headRevision: occurrences.headRevision, final: false, stopped: null, steps: stepCounts(id, occurrences.occurrences) });
}

test("no recovery step reads a history, also not where the instance ends, and what it counts comes from the stored count", async () => {
  type Case = Readonly<{
    execution: ExecutionPublicationProjectionImage; occurrences: FlowNodeOccurrenceProjectionImage | null; answers: readonly unknown[];
    /** What the step leaves of the execution, where it has to count the instance anew. */
    next?: ExecutionPublicationProjectionImage; steps?: true;
  }>;
  const first = storedExecution(firstPage());
  const second = storedExecution(firstPage(), secondPage());
  const ended = storedExecution(firstPage(), completedPage());
  const [toFirst, toSecond] = [storedOccurrences(occurrenceFirstPage(), first), storedOccurrences({ ...occurrenceSecondPage(), requestedAfterRevision: 0, batches: [...occurrenceFirstPage().batches, ...occurrenceSecondPage().batches] }, second)];
  const page = (value: unknown) => ({ kind: "available", page: value });
  const stoppedPage = { ...headOnlyPage(3, true), current: { ...secondPage().current!, stopped: "stoppedByEngine" as const } };
  const endedWithoutStep = { ...headOnlyPage(3, true), current: completedPage().current };
  const cases: Readonly<Record<string, Case>> = {
    "a running instance goes on": { execution: storedExecution(firstPage(3)), occurrences: null, answers: [page(secondPage())] },
    "its steps go on": { execution: second, occurrences: null, answers: [page(occurrenceFirstPage(3))], steps: true },
    "the page that completes it, before its last step": { execution: first, occurrences: toFirst, answers: [page(completedPage())] },
    "the page that completes it, before any step": { execution: first, occurrences: null, answers: [page(completedPage())], next: ended },
    "an end without a new step": { execution: { ...second, current: null }, occurrences: toSecond, answers: [page(endedWithoutStep)], next: { ...second, current: endedWithoutStep.current } },
    "the reason of a stop that arrives late": { execution: second, occurrences: toSecond, answers: [page(stoppedPage)], next: { ...second, current: stoppedPage.current } },
    "it goes on after a stop": {
      execution: { ...first, current: { ...first.current!, stopped: "stoppedByEngine" as never } }, occurrences: toFirst, answers: [page(secondPage())], next: second,
    },
    "a gap": {
      execution: first, occurrences: toFirst, answers: [{ kind: "gap", retainedAfterRevision: 3, early: false }, page(headOnlyPage(3, true))],
      next: { ...first, headRevision: 3, producerHeadRevision: 3, current: secondPage().current },
    },
    "ended outside, with every step": { execution: first, occurrences: toFirst, answers: [{ kind: "unavailable", stopped: "endedOutsideEngine" }], next: { ...first, status: "endedOutside" as never } },
    "ended outside, without every step": { execution: second, occurrences: toFirst, answers: [{ kind: "unavailable", stopped: "endedOutsideEngine" }], next: { ...second, status: "endedOutside" as never } },
  };
  for (const [name, { execution, occurrences, answers, next, steps }] of Object.entries(cases)) {
    let lost = false;
    const histories: string[] = [];
    const counted: unknown[] = [];
    const query = async ({ text, values }: Readonly<{ text: string; values?: readonly unknown[] }>) => {
      if (/^\s*(?:SELECT|WITH)/u.test(text) && historyTables.test(text) && !readsAnEnd(text)) histories.push(text);
      if (/INSERT INTO bpmn_platform\.operate_step_contributions/u.test(text)) counted.push(JSON.parse(String(values?.[1])));
      if (/INSERT INTO bpmn_platform\.operate_flow_node_occurrence_publications/u.test(text) && values?.[2] === "lost") lost = true;
      const pair = storedEndRow(execution, occurrences, carried(execution, occurrences));
      if (/SELECT contribution_json/u.test(text)) return { rows: occurrences === null ? [] : [pair], rowCount: 1 };
      if (/SELECT 1 AS open/u.test(text)) return { rows: occurrences?.occurrences.filter(({ terminal }) => terminal === null) ?? [], rowCount: 1 };
      if (/^\s*WITH registration/u.test(text)) return { rows: executionRows(execution), rowCount: 1 };
      if (/SELECT\s+p\.ordinal/u.test(text)) return { rows: [lost ? { ...pair, occurrence_status: "lost" } : pair], rowCount: 1 };
      if (/FROM bpmn_platform\.operate_flow_node_occurrence_publications/u.test(text)) return { rows: occurrences === null ? [] : [lost ? { ...pair, occurrence_status: "lost" } : pair], rowCount: 1 };
      if (/AS now_epoch_ms/u.test(text)) return { rows: [{ now_epoch_ms: "5000" }], rowCount: 1 };
      return { rows: [], rowCount: 1 };
    };
    const waiting = [...answers];
    const Step = steps === true ? PostgresqlFlowNodeOccurrenceRecoveryStep : PostgresqlExecutionRecoveryStep;
    const prepared = await new Step({ runtime: { query } as never, gateway: { observe: async () => waiting.shift() } as never }).prepare(new TextEncoder().encode(id));
    if (!("apply" in prepared) || prepared.apply === undefined) return assert.fail(`${name}: ${JSON.stringify(prepared)}`);
    await prepared.apply({ query } as never);
    assert.deepEqual(histories, [], name);
    if (steps === true) continue;
    const kept = occurrences === null || !lost ? occurrences : { ...occurrences, status: "lost" as never };
    const contribution = next === undefined ? null : stepContribution(id, next, kept);
    assert.deepEqual(counted, contribution === null ? [] : [contribution], name);
  }
});

test("an execution that ends is counted from the stored count of its steps, and without one it is left to the family of the statistics", async () => {
  const second = storedExecution(firstPage(), secondPage());
  const batches = [...occurrenceFirstPage().batches, ...occurrenceSecondPage().batches];
  const steps = storedOccurrences({ ...occurrenceSecondPage(), requestedAfterRevision: 0, batches }, second);
  const stopped = { ...headOnlyPage(3, true), current: { ...secondPage().current!, stopped: "stoppedByEngine" } };
  const settled = async (contribution: string | null, change: Readonly<Record<string, unknown>> = {}) => {
    const written: string[] = [];
    const query = async ({ text, values }: Readonly<{ text: string; values?: readonly unknown[] }>) => {
      if (!/^\s*(?:SELECT|WITH)/u.test(text)) written.push(/(?:INSERT INTO|DELETE FROM) bpmn_platform\.operate_step_contributions/u.exec(text)?.[0] ?? "");
      if (/^\s*WITH registration/u.test(text)) return { rows: executionRows(second), rowCount: 1 };
      if (/SELECT contribution_json/u.test(text)) return { rows: contribution === null ? [] : [{ contribution_json: contribution }], rowCount: 1 };
      return { rows: /FOR UPDATE|SELECT 1 AS open/u.test(text) ? [] : [{ ...storedPairRow(second, steps), ...change }], rowCount: 1 };
    };
    const prepared = await new PostgresqlExecutionRecoveryStep({ runtime: { query } as never, gateway: { observe: async () => ({ kind: "available", page: stopped }) } as never })
      .prepare(new TextEncoder().encode(id));
    if (!("apply" in prepared) || prepared.apply === undefined) return assert.fail(JSON.stringify(prepared));
    await prepared.apply({ query } as never);
    return written.filter((text) => text !== "");
  };
  const [inserted, deleted] = ["INSERT INTO bpmn_platform.operate_step_contributions", "DELETE FROM bpmn_platform.operate_step_contributions"];
  const stored = carried(second, steps);
  assert.deepEqual(await settled(stored), [inserted]);
  assert.deepEqual(await settled(null), [], "nobody has counted it");
  assert.deepEqual(await settled(carried(storedExecution(firstPage()), storedOccurrences(occurrenceFirstPage(), storedExecution(firstPage())))), [deleted], "the count is of other steps");
  assert.deepEqual(await settled(stored, { occurrence_identity_json: "{}" }), [deleted], "the steps' own fault is none of the execution");
});

test("no statement changes or removes a step or a gap that is stored, so that a head tells its history", async () => {
  const sources = new URL("../src/", import.meta.url);
  const shared = (await readdir(sources)).filter((name) => !name.startsWith("sqlite-"));
  assert.ok(shared.includes("execution-publication-storage.ts"));
  for (const name of shared) {
    let text = await readFile(new URL(name, sources), "utf8");
    for (const [, constant, table] of text.matchAll(/const (\w+) = "(bpmn_platform\.\w+)"/gu)) text = text.replaceAll(`\${${constant!}}`, table!);
    assert.doesNotMatch(text, /(?:UPDATE|DELETE FROM|TRUNCATE)\s+bpmn_platform\.operate_(?:execution_publication_batches|execution_publication_records|execution_history_gaps|flow_node_occurrence_batches)\b/u, name);
  }
});

type Reading = (count: number, look: () => void) => Promise<() => Promise<unknown>>;
const shared: Readonly<Record<string, Reading>> = {
  "an execution with a gap at every second step": async (count, look) => {
    const row = storedPairRow(withGaps(longExecution(count)), null);
    return async () => assert.equal((await readPostgresqlOccurrenceSnapshot(session([row], look), id))?.execution?.gaps.length, count / 2);
  },
  "an execution and its occurrences": async (count, look) => {
    const row = storedPairRow(longExecution(count), longOccurrences(count));
    return async () => assert.equal((await readPostgresqlOccurrenceSnapshot(session([row], look), id))?.occurrence?.occurrences.length, count);
  },
  "an export": async (count, look) => {
    const rows = projectionRows(longExecution(count));
    const reader = new PostgresqlExecutionProjectionReader({ runtime: session(rows, look), maxAgeMs: 1_000 });
    return async () => {
      const head = await reader.export(id);
      assert.ok(head.kind === "available");
      assert.equal((await reader.exportPortion(head.read.value.envelope, 0)).kind, "available");
    };
  },
};

/** The work for `count` steps, and for twice as many. */
async function growth(reading: Reading, count: number): Promise<number> {
  const work = async (steps: number): Promise<number> => {
    let looks = 0;
    const run = await reading(steps, () => { looks += 1; });
    return await readingWork(run) + looks;
  };
  const once = await work(count);
  assert.ok(once >= count, "the reading's work is seen");
  return await work(2 * count) / once;
}

/**
 * Twice the history is twice the work, or a little more where a step is looked up: 2.00 to 2.10 times (2026-12-29). Work that
 * grows with the square is four times as much, but only what grows with the pages already read is seen as less.
 */
const linear = 2.2;

/** The steps of 16 pages of 100, and then of 32: work that grows with the pages already read is small beside the rest of a few pages. */
const manyPages = 1_600;

for (const [name, reading] of Object.entries(shared)) {
  test(`the work of reading ${name} grows with its length and no faster`, async () => {
    const grown = await growth(reading, manyPages);
    assert.ok(grown < linear, `twice the history took ${grown.toFixed(2)} times the work`);
  });
}

test("the work of rebuilding, reading and showing a history in local mode grows with its length and no faster", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-long-history-"));
  const stores: { close(): void }[] = [];
  const store = async (count: number) => {
    const file = join(root, `${String(count)}.sqlite`);
    const instances = new SqliteProcessInstanceRepository(file);
    const executions = new SqliteExecutionPublicationRepository(file);
    const occurrences = new SqliteFlowNodeOccurrenceRepository(file, executions);
    stores.push(instances, executions, occurrences);
    await instances.recordConfirmed({ instance: registration.instance, locator: registration.locator });
    return { executions, occurrences, registered: (await instances.getRegistration(id))!, pages: longPages(count) };
  };
  try {
    const stored = new Map([[100, await store(100)], [200, await store(200)]]);
    for (const [name, run] of Object.entries<(count: number) => Promise<unknown>>({
      "rebuilding the execution": async (count) => {
        const { executions, registered, pages } = stored.get(count)!;
        await executions.replaceFromPages(registered, pages.execution);
      },
      "rebuilding the occurrences": async (count) => {
        const { occurrences, registered, pages } = stored.get(count)!;
        await occurrences.replaceFromPages(registered, pages.occurrences);
      },
      "reading the execution": async (count) => { assert.equal((await stored.get(count)!.executions.get(id))?.batches.length, count); },
      "reading the occurrences": async (count) => { assert.equal((await stored.get(count)!.occurrences.get(id))?.batches.length, count); },
      "the last page": async (count) => { await stored.get(count)!.executions.page(id, { afterRevision: count - 1 }); },
      "the export": async (count) => { await stored.get(count)!.executions.export(id); },
    })) {
      const grown = await growth(async (count) => async () => await run(count), 100);
      assert.ok(grown < linear, `${name}: twice the history took ${grown.toFixed(2)} times the work`);
    }
  } finally {
    for (const each of stores) each.close();
    await rm(root, { recursive: true, force: true });
  }
});
