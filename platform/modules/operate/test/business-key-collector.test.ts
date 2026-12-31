/** Local mode's own reading of the business keys: whom it asks, how often, and what an engine that does not answer changes. */
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { BusinessKeyCollector, SqliteProcessInstanceRepository } from "@bpmn-lean/platform-operate";

import { pageOf, registration } from "./execution-publication-fixture.ts";
import { nestedOccurrenceFirstPage, occurrenceSecondPage } from "./flow-node-occurrence-fixture.ts";

type Asked = Readonly<{ processInstanceId: string; afterRevision: number }>;
type Answer = (asked: Asked) => unknown;

/** The first page tells of the called instance; behind it there is nothing new. */
const calling: Answer = ({ processInstanceId, afterRevision }) => {
  const page = pageOf(nestedOccurrenceFirstPage(), processInstanceId);
  return afterRevision === 0 ? { kind: "available", page } : { kind: "available", page: { ...page, requestedAfterRevision: afterRevision, batches: [] } };
};

async function withCollector(use: (given: Readonly<{
  engine: { answer: Answer; model: Uint8Array | null };
  repository: SqliteProcessInstanceRepository;
  collector: BusinessKeyCollector;
  start: (id: string) => Promise<number>;
  /** Whom one round asked, and from where on. */
  round: () => Promise<string[]>;
  foundBy: (businessKey: string) => Promise<string[]>;
  failures: unknown[];
}>) => Promise<void>): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "business-key-collector-"));
  const repository = new SqliteProcessInstanceRepository(join(root, "process-instances.sqlite"));
  const engine: { answer: Answer; model: Uint8Array | null } = { answer: calling, model: Buffer.from('<bpmn:callActivity id="Call"/>') };
  const failures: unknown[] = [];
  let asked: string[] = [];
  const start = async (id: string) => await repository.recordConfirmed({ instance: { ...registration.instance, processInstanceId: id }, locator: `locator:${id}` });
  const collector = new BusinessKeyCollector({
    repository,
    gateway: { observe: async (request) => {
      asked.push(`${request.processInstanceId} after ${request.afterRevision}`);
      return engine.answer(request);
    } },
    source: async () => {
      if (engine.model?.length === 0) throw new Error("the disk is away");
      return engine.model;
    },
    reportFailure: (error) => { failures.push(error); },
  });
  try {
    await use({
      engine, repository, collector, start, failures,
      round: async () => {
        asked = [];
        await collector.round(() => false);
        return asked;
      },
      foundBy: async (businessKey) => (await repository.search({ businessKey, limit: 100 })).map(({ instance }) => instance.processInstanceId),
    });
  } finally {
    repository.close();
    await rm(root, { recursive: true, force: true });
  }
}

test("the key of a called instance is found after a round, and a further round asks each open instance once from where the last one ended", async () => {
  await withCollector(async ({ start, round, foundBy, engine }) => {
    await start("order");
    assert.deepEqual(await foundBy("B-1"), []);
    assert.deepEqual(await round(), ["order after 0"]);
    assert.deepEqual(await foundBy("B-1"), ["order"]);
    assert.deepEqual(await round(), ["order after 2"]);
    engine.answer = ({ processInstanceId, afterRevision }) => afterRevision === 2
      ? { kind: "available", page: pageOf(occurrenceSecondPage(), processInstanceId) } : calling({ processInstanceId, afterRevision });
    assert.deepEqual([await round(), await round()], [["order after 2"], ["order after 3"]]);
  });
});

test("an instance that ended between two rounds is read once more and then never again", async () => {
  await withCollector(async ({ start, round, foundBy, repository }) => {
    await start("known");
    await round();
    await repository.recordObservation("known", "closed");
    await start("short");
    await repository.recordObservation("short", "closed");
    assert.deepEqual((await round()).toSorted(), ["known after 2", "short after 0"]);
    assert.deepEqual((await foundBy("B-1")).toSorted(), ["known", "short"]);
    assert.deepEqual(await round(), []);
  });
});

test("only an instance whose model calls another is asked for again, and one whose model cannot be read counts as such", async () => {
  for (const [model, isAskedAgain] of [
    [Buffer.from("<callActivity/>", "utf16le"), true], [null, true], [new Uint8Array(), true], [Buffer.from("<bpmn:userTask/>"), false],
  ] as const) {
    await withCollector(async ({ start, round, foundBy, engine }) => {
      engine.model = model;
      await start("order");
      assert.deepEqual(await round(), ["order after 0"]);
      assert.deepEqual(await round(), isAskedAgain ? ["order after 2"] : []);
      assert.deepEqual(await foundBy("B-1"), ["order"]);
    });
  }
});

test("a round asks 100 instances at most, and the next one those that had no turn", async () => {
  await withCollector(async ({ start, round, foundBy }) => {
    for (let index = 0; index < 101; index += 1) await start(`order-${index}`);
    assert.equal((await round()).length, 100);
    assert.equal((await foundBy("B-1")).includes("order-100"), false);
    const next = await round();
    assert.deepEqual([next.length, next.includes("order-100 after 0")], [100, true]);
  });
});

test("an engine that answers for none of ten ends the round, and the next one asks again", async () => {
  await withCollector(async ({ start, round, foundBy, engine }) => {
    for (let index = 0; index < 11; index += 1) await start(`order-${index}`);
    engine.answer = () => ({ kind: "unavailable" });
    assert.equal((await round()).length, 10);
    engine.answer = () => { throw new Error("away"); };
    assert.equal((await round()).length, 10);
    engine.answer = calling;
    assert.equal((await round()).length, 11);
    assert.equal((await foundBy("B-1")).length, 11);
  });
});

test("one instance that is not answered for, whose steps are refused or partly gone keeps no other from its keys", async () => {
  await withCollector(async ({ start, round, foundBy, engine, failures }) => {
    for (const id of ["silent", "refused", "gone", "order"]) await start(id);
    engine.answer = ({ processInstanceId, afterRevision }) => {
      if (processInstanceId === "silent") throw new Error("away");
      if (processInstanceId === "refused") return { kind: "available", page: "no page" };
      if (processInstanceId === "gone" && afterRevision === 0) return { kind: "gap", retainedAfterRevision: 2, early: false };
      return calling({ processInstanceId, afterRevision });
    };
    assert.deepEqual((await round()).toSorted(), ["gone after 0", "gone after 2", "order after 0", "refused after 0", "silent after 0"]);
    assert.deepEqual([await foundBy("B-1"), failures.length], [["order"], 1]);
    assert.deepEqual((await round()).toSorted(), ["gone after 2", "order after 2", "silent after 0"]);
    assert.equal(failures.length, 1);
  });
});

test("a closing server lets no further ten instances be asked", async () => {
  await withCollector(async ({ start, collector, foundBy }) => {
    for (let index = 0; index < 11; index += 1) await start(`order-${index}`);
    let turns = 0;
    await collector.round(() => (turns += 1) > 1);
    assert.equal((await foundBy("B-1")).length, 10);
  });
});
