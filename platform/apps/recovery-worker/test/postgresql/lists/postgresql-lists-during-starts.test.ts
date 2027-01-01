/** What both shared lists tell while instances start: they stay readable and name what they lack. */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { after, before, beforeEach, test } from "node:test";

import {
  DefinitionsRecoveryFamily,
  PostgresqlConfirmedProcessInstanceRepository,
  PostgresqlConfirmedRegistrationRecoveryStep,
  PostgresqlDefinitionsRecoveryCandidateSource,
} from "@bpmn-lean/platform-definitions";
import { PostgresqlProcessInstanceRepository } from "@bpmn-lean/platform-operate";
import { PostgresqlWorkRepository } from "@bpmn-lean/platform-work";

import { migratedDatabase } from "../../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { processPublication } from "../../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { claimInput, releaseInput } from "../../../../../modules/work/test/support/work-repository-contract.ts";
import { emptyTables, openLists } from "../../support/open-lists.ts";
import type { OpenList as List } from "../../support/open-lists.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("the lists during starts require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const { runtime, createMigrated, drop } = migratedDatabase(baseUrl, "lists-during-starts");
  const { engine, start, lists, turn, look, pass, due, prepare, store } = openLists(runtime);

  before(async () => {
    await createMigrated();
  });
  after(drop);
  beforeEach(async () => {
    engine.states.clear();
    await runtime.query({ text: emptyTables });
  });

  /** The instances with an entry, and how many the list lacks, each of which must be one that was not read yet. */
  const read = async (list: List) => {
    const { told, unread, from } = await list.read();
    for (const { cause, sinceEpochMs } of unread) assert.deepEqual([cause, sinceEpochMs], ["notReadYet", from], list.name);
    return { told: told.toSorted(), missing: unread[0]?.processInstances ?? 0, from };
  };
  const names = async (list: List) => {
    const { told, missing } = await read(list);
    return [told, missing];
  };
  test("the statements of the backup guide bring lost instances back from their starts, and end the notice only once none of those is missing", async () => {
    const guide = await readFile(new URL("../../../../../../docs/BACKUP-AND-RESTORE-GUIDE.md", import.meta.url), "utf8");
    const [, statement, settlement] = /^## If records of instances are lost\n[^]*?```sql\n([^]*?)```[^]*?```sql\n([^]*?)```/mu.exec(guide)!;
    const [starts, operate, work] = [new PostgresqlConfirmedProcessInstanceRepository(runtime), new PostgresqlProcessInstanceRepository(runtime), new PostgresqlWorkRepository(runtime)];
    const delivery = new PostgresqlConfirmedRegistrationRecoveryStep({
      runtime, work, operate: { recordConfirmedProcessInstance: async (session, publication) => { await operate.recordConfirmed(session, publication); } },
    });
    const pending = new PostgresqlDefinitionsRecoveryCandidateSource(runtime);
    const deliver = async () => {
      for (const key of await pending.listCandidateKeys(DefinitionsRecoveryFamily.ConfirmedRegistration, 1_000)) {
        const step = await delivery.prepare(key);
        if ("apply" in step) await runtime.transaction(async (session) => { await step.apply(session); });
      }
    };
    /** The instances that the first statement names. */
    const askAgain = async () => (await runtime.query({ text: statement! })).rows.map((row) => row.convert_from).toSorted();
    /** What the second one returns. The driver gives several statements at once no rows of their own. */
    const settle = async () => await runtime.withDedicatedSession(async (session) => {
      const answers = [];
      for (const text of settlement!.split(";\n").filter((part) => part.trim() !== "")) answers.push(await session.query({ text }));
      return answers.at(-2)!.rows;
    });
    const settled = (operations: number, tasks: number) => [{ settled_for_operations: String(operations), settled_for_tasks: String(tasks) }];
    const losses = async () => {
      const [incidents, tasks] = lists();
      const { lost, lostTasks } = await incidents.read();
      return [lost, (await tasks.read()).lost, lostTasks];
    };
    /** What each list shows after a new reading. */
    const told = async () => {
      await turn();
      await look();
      const answers = [];
      for (const list of lists()) answers.push((await list.read()).told.toSorted());
      return answers;
    };

    const open = ["kept", "lostBoth", "lostHere", "lostThere"];
    for (const id of [...open, "past"]) await starts.confirm(processPublication(id));
    await deliver();
    for (const list of lists()) await list.end("past");
    await runtime.query({ text: `
      DELETE FROM bpmn_platform.operate_process_instances WHERE process_instance_id IN ('lostHere', 'lostBoth', 'past');
      DELETE FROM bpmn_platform.work_processes WHERE process_instance_id IN ('lostThere', 'lostBoth', 'past')` });
    assert.deepEqual([await told(), await losses()], [[["kept", "lostThere"], ["kept", "lostHere"]], [3, 3, 3]]);
    assert.deepEqual([await settle(), await losses()], [[], [3, 3, 3]], "nothing is settled while an instance can still be recorded again");

    assert.deepEqual(await askAgain(), ["lostBoth", "lostHere", "lostThere", "past"]);
    assert.deepEqual([await settle(), await losses()], [[], [3, 3, 3]], "nor before the Workers have done it");
    await deliver();
    assert.deepEqual(await askAgain(), []);
    assert.deepEqual([await told(), await losses()], [[open, open], [3, 3, 3]], "one that has ended leaves the lists again, and how many were lost stays known");
    assert.deepEqual([await settle(), await losses()], [settled(3, 3), [0, 0, 0]]);

    await start("later");
    const all = [...open, "later"].toSorted();
    assert.deepEqual([await told(), await losses()], [[all, all], [0, 0, 0]], "new instances change nothing in it");
    await runtime.query({ text: `
      CREATE TABLE bpmn_platform.put_aside AS SELECT * FROM bpmn_platform.work_processes WHERE process_instance_id = 'later';
      DELETE FROM bpmn_platform.work_processes WHERE process_instance_id IN ('kept', 'later')` });
    assert.deepEqual([await settle(), await losses()], [[], [0, 2, 2]], "the next loss is told again, and is not settled with the one before");
    assert.deepEqual(await askAgain(), ["kept"], "of the other one nothing is left but its number");
    await deliver();
    assert.deepEqual([await settle(), await losses()], [settled(3, 5), [0, 0, 0]], "the operator decides about one without a start");

    await runtime.query({ text: `
      INSERT INTO bpmn_platform.work_processes SELECT * FROM bpmn_platform.put_aside;
      DROP TABLE bpmn_platform.put_aside` });
    assert.deepEqual([await settle(), await losses()], [settled(3, 4), [0, 0, 0]], "a row put back by hand is counted anew");
    await runtime.query({ text: "DELETE FROM bpmn_platform.work_processes WHERE process_instance_id = 'lostHere'" });
    assert.deepEqual(await losses(), [0, 1, 1]);
  });

  test("a shared reading of the tasks has the claims of now, also those another server took", async () => {
    await start("first", "second");
    const [, tasks] = lists({ sharedForMs: 60_000 });
    await turn();
    const claims = async () => (await tasks.read()).claims;
    assert.deepEqual(await claims(), [[null, 0], [null, 0]]);
    const repository = new PostgresqlWorkRepository(runtime);
    const task = { hostingProcessInstanceId: "second", taskId: { processInstanceId: "second", elementId: "Review", activation: 1 } };
    const own = <Event extends object>(event: Event) => ({ ...event, ...task });
    const claim = claimInput("claim", "ada", 0, "claim");
    await repository.claimTask({ ...claim, task, audit: { claimed: own(claim.audit.claimed), idempotent: own(claim.audit.idempotent), conflict: own(claim.audit.conflict) } });
    assert.deepEqual(await claims(), [[null, 0], ["ada", 1]]);
    const release = releaseInput("release", "ada", 1, "release");
    await repository.releaseTask({ ...release, task, audit: { released: own(release.audit.released), idempotent: own(release.audit.idempotent), conflict: own(release.audit.conflict) } });
    assert.deepEqual(await claims(), [[null, 0], [null, 2]]);
  });

  for (const index of [0, 1] as const) {
    const list = lists()[index];

    test(`${list.name}: a shared reading keeps its entries, lacks an instance that ended since, and is replaced once the readings of ended ones are deleted`, async () => {
      const shared = lists({ sharedForMs: 60_000 })[index];
      await start("ends", "stays");
      await turn();
      assert.deepEqual(await names(shared), [["ends", "stays"], 0]);
      await start("later");
      assert.deepEqual(await names(shared), [["ends", "stays"], 0], "it is the reading from before");
      assert.deepEqual(await names(list), [["ends", "stays"], 1]);
      for (const each of lists()) await each.end("ends");
      assert.deepEqual(await names(shared), [["stays"], 0]);
      await turn();
      await look();
      assert.deepEqual(await names(shared), [["stays"], 0], "Temporal's list shows it still, so its reading stays");
      engine.states.set("ends", "closed");
      await look();
      assert.deepEqual(await names(shared), [["later", "stays"], 0]);
    });

    test(`${list.name}: whoever starts while the list is read or after it is counted until it is read, and one that ended by then is not`, async () => {
      await start("old");
      await turn();
      assert.deepEqual(await names(list), [["old"], 0]);
      await start("during");
      assert.deepEqual(await names(list), [["old"], 1]);
      const asked = await due();
      assert.equal(asked.length, 1);
      await start("after", "ended");
      await list.end("ended");
      assert.deepEqual(await names(list), [["old"], 2]);
      for (const key of asked) await store(await prepare(key));
      assert.deepEqual(await names(list), [["during", "old"], 1]);
      await turn();
      assert.deepEqual(await names(list), [["after", "during", "old"], 0]);
    });

    test(`${list.name}: where nothing was open for long, the first start leaves the list readable, and nobody calls it old`, async () => {
      await start("ended");
      for (const each of lists()) await each.end("ended");
      await look();
      await pass(3_600_000);
      assert.deepEqual(await names(list), [[], 0]);
      await start("first");
      assert.deepEqual([(await read(list)).missing, (await list.read()).aged], [1, undefined]);
      await turn();
      assert.deepEqual(await names(list), [["first"], 0]);
    });
  }
}
