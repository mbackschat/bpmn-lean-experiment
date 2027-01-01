/** Migration 0059 over a database that holds the notice of a task with a form field and no group, which the lists now show as a task. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { openLists } from "../support/open-lists.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("the upgrade of the notices requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "tasks-without-group-upgrade");
  const { runtime } = database;
  before(async () => {
    await database.create();
    await database.migrate(58);
  });
  after(async () => { await database.drop(); });

  test("the notice goes without the other tasks and notices of its instance, one that had nothing else is told as not read yet, and all are due at once", async () => {
    const p = openLists(runtime);
    await p.start("both", "alone", "other", "damaged", "plain");
    for (const id of ["alone", "other"]) p.engine.states.set(id, "reviewed");
    assert.equal(await p.look(), null);
    await p.turn();
    const notice = (processInstanceId: string, elementId: string, reason: string) => ({ processInstanceId, elementId, reason });
    const calledProcess = { processId: "Called", version: 2, sourceSha256: "c".repeat(64) };
    // The identities hold what could be taken for the reason or for the end of a notice.
    const assignee = notice("called\u0000},{process", "\"reason\":\"formWithoutGroup\"", "assignee");
    const store = async (id: string, json: string) => {
      const { rowCount } = await runtime.query({ text: "UPDATE bpmn_platform.work_instance_readings SET unsupported_tasks_json = $2 WHERE process_instance_id = $1", values: [Buffer.from(id), json] });
      assert.equal(rowCount, 1, id);
    };
    await store("both", JSON.stringify([notice("both", "First", "formWithoutGroup"), assignee, { ...notice("called\u0000},{process", "Second", "formWithoutGroup"), calledProcess }]));
    await store("alone", JSON.stringify([notice("alone", "First", "formWithoutGroup"), notice("alone", "Second", "formWithoutGroup")]));
    await store("other", JSON.stringify([assignee]));
    await store("damaged", '[{"reason":"formWithoutGroup"');
    await runtime.query({ text: "UPDATE bpmn_platform.instance_readings SET schema_epoch = 58" });
    const beforeUpdate = async () => (await p.notices()).map(({ hostingInstance, beforeUpdate: marked }) => [hostingInstance.processInstanceId, marked]);
    const told = async () => {
      const [, work] = p.lists();
      const { told: tasks, unread } = await work.read();
      return [tasks, Object.fromEntries(unread.map(({ cause, processInstances }) => [cause, processInstances]))];
    };
    assert.deepEqual(await told(), [["plain"], { unreadable: 3 }], "before it, the task of a group vanishes with the notice beside it");

    await database.migrate();
    assert.deepEqual(await told(), [["both", "plain"], { notReadYet: 1, unreadable: 1 }]);
    const { rows } = await runtime.query({
      text: `SELECT convert_from(process_instance_id, 'UTF8') AS id, unsupported_tasks_json AS notices, has_part
        FROM bpmn_platform.work_processes LEFT JOIN bpmn_platform.work_instance_readings USING (process_instance_id) ORDER BY id`,
    });
    assert.deepEqual(rows.map((row) => Object.values(row)), [
      ["alone", null, false], ["both", JSON.stringify([assignee]), true], ["damaged", '[{"reason":"formWithoutGroup"', true], ["other", JSON.stringify([assignee]), true], ["plain", "[]", true],
    ]);

    assert.deepEqual(await beforeUpdate(), [["both", true], ["other", true]], "a name that the earlier release took for unsupported is not called so");

    p.engine.states.set("alone", "running");
    assert.deepEqual(await p.turn(), ["alone", "both", "damaged", "other", "plain"]);
    assert.deepEqual(await told(), [["both", "alone", "damaged", "plain"], {}]);
    assert.deepEqual([await p.turn(), p.reported, await beforeUpdate()], [[], [], []]);
  });
}
