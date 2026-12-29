import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import {
  ExecutionPublicationStoredValueError,
  PostgresqlExecutionProjectionReader,
  readPostgresqlOccurrenceSnapshot,
  readStoredExecutionPublication,
  SqliteExecutionPublicationRepository,
  SqliteFlowNodeOccurrenceRepository,
  SqliteProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { ExecutionPublicationProjectionImage } from "@bpmn-lean/platform-operate";

import { registration } from "./execution-publication-fixture.ts";
import { longExecution, longOccurrences, longPages, pagedExecution } from "./long-history-fixture.ts";
import { projectionRows } from "./projection-rows-fixture.ts";
import { counted, readingWork } from "./reading-work.ts";
import { executionRows, storedPairRow } from "./stored-occurrence-pair-fixture.ts";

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
  const read = async (image: ExecutionPublicationProjectionImage) => (await readStoredExecutionPublication(session(executionRows(image), () => {}), id))?.image;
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
      if (image.batches.length > 1 || change.batches === undefined) await assert.rejects(read({ ...image, ...change }), ExecutionPublicationStoredValueError, `${name}: ${JSON.stringify(image)}`);
    }
  }
});

type Reading = (count: number, look: () => void) => Promise<() => Promise<unknown>>;
const shared: Readonly<Record<string, Reading>> = {
  "an execution, as each recovery step reads it": async (count, look) => {
    const rows = executionRows(longExecution(count));
    return async () => assert.equal((await readStoredExecutionPublication(session(rows, look), id))?.image?.headRevision, count);
  },
  "an execution with a gap at every second step": async (count, look) => {
    const rows = executionRows(withGaps(longExecution(count)));
    return async () => assert.equal((await readStoredExecutionPublication(session(rows, look), id))?.image?.gaps.length, count / 2);
  },
  "an execution and its occurrences": async (count, look) => {
    const row = storedPairRow(longExecution(count), longOccurrences(count));
    return async () => assert.equal((await readPostgresqlOccurrenceSnapshot(session([row], look), id))?.occurrence?.occurrences.length, count);
  },
  "an export": async (count, look) => {
    const rows = projectionRows(longExecution(count));
    const reader = new PostgresqlExecutionProjectionReader({ runtime: session(rows, look), maxAgeMs: 1_000 });
    return async () => assert.equal((await reader.export(id)).kind, "available");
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

/** Twice the history is twice the work, or a little more where a step is looked up. Work that grows with the square is four times as much. */
const linear = 2.5;

for (const [name, reading] of Object.entries(shared)) {
  test(`the work of reading ${name} grows with its length and no faster`, async () => {
    const grown = await growth(reading, 100);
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
