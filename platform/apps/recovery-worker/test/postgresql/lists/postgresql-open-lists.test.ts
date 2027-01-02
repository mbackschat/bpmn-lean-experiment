/** Both lists as `open-lists-contract.ts` asks, over the real database, and what several processes do to them at once. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { after, before, beforeEach, test } from "node:test";
import { setTimeout as wait } from "node:timers/promises";

import { PostgresqlRecoveryLeaseStore, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";

import { migratedDatabase } from "../../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { openListsContract } from "../../support/open-lists-contract.ts";
import { completeReview, emptyTables, openLists, operateOn, readingFamily, retryOf } from "../../support/open-lists.ts";
import type { OpenLists } from "../../support/open-lists.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("the lists of open entries require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "open-lists");
  const { runtime } = database;
  before(async () => {
    await database.createMigrated();
  });
  after(async () => { await database.drop(); });
  beforeEach(async () => { await runtime.query({ text: emptyTables }); });
  for (const [name, exercise] of Object.entries(openListsContract)) test(name, async () => { await exercise(runtime); });

  /** One recovery Worker with leases of its own. */
  const worker = (p: OpenLists, failures: unknown[]) => new RecoveryLoop(new PostgresqlRecoveryLeaseStore(runtime), {
    family: readingFamily, workerId: new TextEncoder().encode(randomUUID()), batchSize: 5, leaseDurationMs: 30_000, itemDeadlineMs: 10_000, retryDelayMs: 0,
    concurrency: 4, pollingDelayMs: 1, createLeaseToken: randomUUID, listCandidateKeys: p.due, handle: async ({ itemKey }) => await p.prepare(itemKey),
    reportFailure: (failure) => { failures.push(failure); },
  });

  test("while Workers read, looks are stored and people act at once, no list fails and nobody waits for ever, and in the end both have what the engine has", { timeout: 60_000 }, async () => {
    const p = openLists(runtime);
    const ids = Array.from({ length: 30 }, (_, index) => `instance-${String(index).padStart(2, "0")}`);
    const done = ids.filter((_, index) => index % 2 === 0);
    await p.start(...ids);
    await p.turn();
    const [stop, errors] = [new AbortController(), [] as unknown[]];
    const untilStopped = async (work: () => Promise<unknown>) => {
      try { while (!stop.signal.aborted) await work(); } catch (error: unknown) { errors.push(error); }
    };
    const [incidents, work] = p.lists({ isWrittenMeanwhile: true });
    const background = [
      ...Array.from({ length: 3 }, async () => { await worker(p, errors).runUntilAborted(stop.signal, () => undefined); }),
      untilStopped(async () => {
        await runtime.query({ text: "UPDATE bpmn_platform.instance_look SET rests_until_epoch_ms = began_at_epoch_ms" });
        p.engine.step(...ids);
        assert.equal(await p.look(), null);
        await wait(5);
      }),
      ...[incidents, work].map(async (list) => {
        await untilStopped(async () => {
          // Whoever reads the lists while all of this goes on finds each instance, told or as one that something was done with.
          const { told } = await list.read();
          for (const id of ids) if (!done.includes(id)) assert.ok(told.includes(id), `${list.name}: ${id}`);
        });
      }),
    ];
    try {
      await Promise.all(done.flatMap((id) => {
        p.engine.states.set(id, "reviewed");
        return [completeReview(runtime, id, "committed"), operateOn(runtime, retryOf(id), "committed")];
      }));
      const expected = [ids, ids.filter((id) => !done.includes(id))];
      const settled = async () => await Promise.all([incidents, work].map(async (list) => {
        const { told, unread } = await list.read();
        return unread.length === 0 ? told.toSorted() : unread;
      }));
      for (const until = Date.now() + 20_000; JSON.stringify(await settled()) !== JSON.stringify(expected);) {
        assert.deepEqual(errors, []);
        assert.ok(Date.now() < until, JSON.stringify(await settled()));
        await wait(20);
      }
    } finally {
      stop.abort();
      await Promise.all(background);
    }
    assert.deepEqual(errors, []);
  });

  test("instances whose IDs name no lease are told as unreadable, keep no other from its turn and are asked for no more", async () => {
    const p = openLists(runtime);
    await p.start("first", "good", "second");
    for (const table of ["operate_process_instances", "work_processes"]) {
      await runtime.query({ text: `
        UPDATE bpmn_platform.${table} SET process_instance_id = CASE process_instance_id
          WHEN convert_to('first', 'UTF8') THEN decode('ff', 'hex') ELSE convert_to(repeat('a', 5000), 'UTF8') END
        WHERE process_instance_id <> convert_to('good', 'UTF8')
      ` });
    }
    const loop = worker(p, []);
    for (let turn = 0; turn < 4; turn += 1) await loop.runOnce();
    for (const list of p.lists()) {
      const { told, unread } = await list.read();
      assert.deepEqual([told, unread.map(({ cause, processInstances }) => [cause, processInstances])], [["good"], [["unreadable", 2]]], list.name);
    }
    assert.deepEqual(p.engine.asked, ["good"]);
    assert.equal((await loop.runOnce()).claimed, 0);
  });
}
