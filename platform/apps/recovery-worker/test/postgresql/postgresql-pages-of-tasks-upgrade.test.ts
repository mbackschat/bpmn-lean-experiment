/** Migration 0067 over an installation that has open, claimed and ended instances: it fills nothing, and the first reading of each instance does. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { claimInput } from "../../../../modules/work/test/support/work-repository-contract.ts";
import { completeReview, openLists, reviewOf } from "../support/open-lists.ts";
import { copyStored, tablesOfOne } from "../support/statement-plans.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
if (baseUrl === undefined) {
  test("the upgrade to pages of open tasks requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const [now, earlier] = [migratedDatabase(baseUrl, "pages-now"), migratedDatabase(baseUrl, "pages-upgrade")];
  before(async () => {
    await now.createMigrated();
    await earlier.create();
    await earlier.migrate(66);
  });
  after(async () => { try { await now.drop(); } finally { await earlier.drop(); } });

  test("every open instance is told as not read yet and is due at once, and its reading stores who holds its tasks as before", async () => {
    const p = openLists(now.runtime);
    await p.start("claimed", "ended", "named-1", "parallel-1");
    await p.look();
    await p.turn();
    const task = reviewOf("claimed");
    const { audit, ...claim } = claimInput("claim", "ada", 0, "claim");
    await p.work.claimTask({ ...claim, task, audit: { claimed: { ...audit.claimed, ...task }, idempotent: { ...audit.idempotent, ...task }, conflict: { ...audit.conflict, ...task } } });
    await completeReview(now.runtime, "parallel-1", "committed");
    await p.work.recordObservation("ended", "closed");
    await p.operate.recordObservation("ended", "closed");
    const stored = async (runtime: typeof now.runtime) => (await runtime.query({
      text: "SELECT task.* FROM bpmn_platform.work_open_tasks AS task JOIN bpmn_platform.work_processes AS process USING (process_instance_id) WHERE process.observation <> 'closed' ORDER BY process_instance_id, element_id, activation",
    })).rows;
    const wanted = await stored(now.runtime);
    assert.deepEqual(wanted.map(({ holder }) => holder === null ? null : String(holder)), ["ada", "anna", null, null]);

    await copyStored(now.runtime, earlier.runtime, [
      ...tablesOfOne, "instance_look", "work_claims", "work_actions", "work_completions", "work_audit_outbox", "work_audit_source_head", "work_snapshot_control", "operate_incident_snapshot_control",
    ]);
    await earlier.runtime.query({ text: "UPDATE bpmn_platform.instance_readings SET schema_epoch = 66" });
    await earlier.migrate();
    const upgraded = openLists(earlier.runtime);
    const [, work] = upgraded.lists();
    const open = ["claimed", "named-1", "parallel-1"];
    const told = async () => { const { told: of, unread } = await work.read(); return [of.toSorted(), unread.map(({ cause, processInstances }) => [cause, processInstances])]; };
    assert.deepEqual(await told(), [[], [["notReadYet", 3]]]);
    upgraded.engine.states.set("parallel-1", "running");
    for (const id of open) upgraded.engine.step(id);
    assert.deepEqual(await upgraded.turn(), open);
    assert.deepEqual(await told(), [["claimed", "named-1", "parallel-1", "parallel-1", "parallel-1"], []]);
    // The engine of the test still has the completed task, as one does that was restored from a backup.
    assert.deepEqual((await stored(earlier.runtime)).filter(({ process_instance_id: id, activation }) => String(id) !== "parallel-1" || activation !== "1"), wanted);
  });
}
