/** What both shared lists tell while instances start: they stay readable, name what they lack, and grow old as before. */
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

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { claimInput, releaseInput } from "../../../../modules/work/test/support/work-repository-contract.ts";
import { snapshotLists } from "./support/snapshot-lists.ts";
import type { SnapshotList as List } from "./support/snapshot-lists.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("the lists during starts require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const { runtime, create, migrate, drop } = migratedDatabase(baseUrl, "lists-during-starts");
  const { start, lists, turn } = snapshotLists(runtime);

  before(async () => {
    await create();
    await migrate();
  });
  after(drop);
  beforeEach(async () => {
    await runtime.query({
      text: `
        TRUNCATE bpmn_platform.operate_process_instances, bpmn_platform.operate_incident_snapshot_control,
          bpmn_platform.operate_incident_snapshot_generations, bpmn_platform.work_processes, bpmn_platform.work_snapshot_control,
          bpmn_platform.work_snapshot_generations, bpmn_platform.recovery_leases CASCADE;
        INSERT INTO bpmn_platform.operate_incident_snapshot_control (singleton, population_head, next_generation) VALUES (true, 0, 1);
        INSERT INTO bpmn_platform.work_snapshot_control (singleton, population_head, next_generation) VALUES (true, 0, 1)
      `,
    });
  });

  const answer = async (list: List, keys: readonly Uint8Array[]) => {
    for (const key of keys) {
      const result = await list.prepare(key);
      assert.ok("apply" in result && result.apply !== undefined);
      await runtime.transaction(result.apply);
    }
  };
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
  /** Moves every stored time of the list back, which is what its statement sees when time passes. */
  const pass = async ({ tables }: List, milliseconds: number) => {
    await runtime.query({
      text: `UPDATE ${tables.generations} SET completed_at = completed_at - ($1::bigint * interval '1 millisecond'), observed_after_at = observed_after_at - ($1::bigint * interval '1 millisecond')`,
      values: [milliseconds],
    });
    await runtime.query({ text: `UPDATE ${tables.items} SET observed_at = observed_at - ($1::bigint * interval '1 millisecond')`, values: [milliseconds] });
  };

  test("the statement of the backup guide has lost instances recorded again from their starts, and their entries come back, and the next one ends the notice", async () => {
    const guide = await readFile(new URL("../../../../../docs/BACKUP-AND-RESTORE-GUIDE.md", import.meta.url), "utf8");
    const [, statement, settle] = /^## If records of instances are lost\n[^]*?```sql\n([^]*?)```[^]*?```sql\n([^]*?)```/mu.exec(guide)!;
    const [starts, operate, work] = [new PostgresqlConfirmedProcessInstanceRepository(runtime), new PostgresqlProcessInstanceRepository(runtime), new PostgresqlWorkRepository(runtime)];
    const delivery = new PostgresqlConfirmedRegistrationRecoveryStep({
      runtime, work, operate: { recordConfirmedProcessInstance: async (session, publication) => { await operate.recordConfirmed(session, publication); } },
    });
    const ids = ["kept", "lostHere", "lostThere"];
    const pending = new PostgresqlDefinitionsRecoveryCandidateSource(runtime);
    const deliver = async () => {
      for (const key of await pending.listCandidateKeys(DefinitionsRecoveryFamily.ConfirmedRegistration, 1_000)) {
        const step = await delivery.prepare(key);
        if ("apply" in step) await runtime.transaction(async (session) => { await step.apply(session); });
      }
    };
    for (const id of ids) await starts.confirm(processPublication(id));
    await deliver();
    await runtime.query({ text: `
      DELETE FROM bpmn_platform.operate_process_instances WHERE process_instance_id = 'lostHere';
      DELETE FROM bpmn_platform.work_processes WHERE process_instance_id = 'lostThere'` });
    const told = async () => {
      const answers = [];
      for (const list of lists()) {
        await turn(list, 1);
        const { told, lost } = await list.read();
        answers.push([told.toSorted(), lost]);
      }
      return answers;
    };
    assert.deepEqual(await told(), [[["kept", "lostThere"], 1], [["kept", "lostHere"], 1]]);
    const { rows } = await runtime.query({ text: statement! });
    assert.deepEqual(rows.map((row) => row.convert_from).toSorted(), ["lostHere", "lostThere"]);
    await deliver();
    await runtime.query({ text: "SELECT pg_sleep(0.003)" });
    assert.deepEqual(await told(), [[ids, 1], [ids, 1]], "how many were lost stays known");
    assert.deepEqual((await runtime.query({ text: statement! })).rows, []);
    const lostTasks = async () => (await lists()[0].read()).lostTasks;
    assert.equal(await lostTasks(), 1, "the incidents tell what the tasks lack");
    await runtime.query({ text: settle! });
    assert.deepEqual([await told(), await lostTasks()], [[[ids, 0], [ids, 0]], 0]);
    await start("later");
    await runtime.query({ text: "SELECT pg_sleep(0.003)" });
    const all = [...ids, "later"].toSorted();
    assert.deepEqual(await told(), [[all, 0], [all, 0]], "new instances change nothing in it");
    await runtime.query({ text: "DELETE FROM bpmn_platform.work_processes WHERE process_instance_id = 'kept'" });
    await runtime.query({ text: "SELECT pg_sleep(0.003)" });
    assert.deepEqual(await told(), [[all, 0], [all.filter((id) => id !== "kept"), 1]], "the next loss is told again");
    assert.equal(await lostTasks(), 1);
  });

  test("a shared reading of the tasks has the claims of now, also those another server took", async () => {
    await start("first", "second");
    const [, tasks] = lists({ sharedForMs: 60_000 });
    await turn(tasks);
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

    test(`${list.name}: a shared reading keeps its entries, lacks an instance that ended since, and ends with its generation`, async () => {
      const shared = lists({ sharedForMs: 60_000 })[index];
      await start("ends", "stays");
      await turn(shared);
      assert.deepEqual(await names(shared), [["ends", "stays"], 0]);
      await start("later");
      assert.deepEqual(await names(shared), [["ends", "stays"], 0], "it is the reading from before");
      assert.deepEqual(await names(list), [["ends", "stays"], 1]);
      await shared.end("ends");
      assert.deepEqual(await names(shared), [["stays"], 0]);
      await runtime.query({ text: "SELECT pg_sleep(0.003)" });
      await turn(shared, 1);
      assert.deepEqual(await names(shared), [["later", "stays"], 0]);
    });

    test(`${list.name}: whoever starts while the list is read or after it is counted until it is read, and one that ended by then is not`, async () => {
      await start("old");
      await turn(list);
      assert.deepEqual(await names(list), [["old"], 0]);
      await start("during");
      assert.deepEqual(await names(list), [["old"], 1]);
      const asked = await list.list();
      assert.equal(asked.length, 2);
      await start("after", "ended");
      await list.end("ended");
      assert.deepEqual(await names(list), [["old"], 2]);
      await answer(list, asked);
      assert.deepEqual(await names(list), [["during", "old"], 1]);
      await turn(list);
      assert.deepEqual(await names(list), [["after", "during", "old"], 0]);
    });

    test(`${list.name}: a reading that never ends leaves the list, which says from its age on how old it is, and further starts do not renew it`, async () => {
      await start("old");
      await turn(list);
      await start("new");
      assert.equal((await list.list()).length, 2);
      await pass(list, 30_000);
      assert.deepEqual(await names(list), [["old"], 1]);
      await pass(list, 31_000);
      const { from, aged } = await list.read();
      assert.deepEqual([aged?.processInstances, aged?.ofProcessInstances, aged?.oldestEpochMs], [1, 2, from]);
      await start("newer");
      assert.deepEqual(await names(list), [["old"], 2]);
      const later = await list.read();
      assert.deepEqual([later.aged?.oldestEpochMs, later.aged?.ofProcessInstances], [from, 3]);
    });

    test(`${list.name}: where nothing was open for long, the first start leaves the list readable, and its age counts from then`, async () => {
      await start("ended");
      await list.end("ended");
      await turn(list);
      await pass(list, 3_600_000);
      assert.deepEqual(await names(list), [[], 0]);
      await start("first");
      const { missing, from } = await read(list);
      assert.equal(missing, 1);
      await start("second");
      const again = await read(list);
      assert.deepEqual([again.missing, again.from], [2, from]);
      await pass(list, 61_000);
      assert.equal((await read(list)).from, from - 61_000);
      await turn(list);
      assert.deepEqual(await names(list), [["first", "second"], 0]);
    });

    test(`${list.name}: starts that come faster than they are read leave the list readable, and its age moves on`, async () => {
      await start("old");
      await turn(list);
      let { from } = await read(list);
      for (let round = 1; round <= 5; round += 1) {
        await runtime.query({ text: "SELECT pg_sleep(0.005)" });
        await start(`early-${String(round)}`);
        const asked = await list.list();
        await start(`late-${String(round)}`);
        for (const key of asked) {
          await read(list);
          await answer(list, [key]);
        }
        const now = await read(list);
        assert.equal(now.missing, 1);
        assert.equal(now.told.length, 2 * round);
        assert.ok(now.from > from, "a list that is read again is younger");
        from = now.from;
      }
    });
  }
}
