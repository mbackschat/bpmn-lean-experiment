/** Migration 0031 over a database whose lists an earlier worker was still building, with rows for the closed instances too. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { snapshotLists } from "./support/snapshot-lists.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

/** What the step of the earlier worker wrote for the first two of the four instances. */
const earlierStep = {
  incidents: `
    INSERT INTO bpmn_platform.operate_incident_snapshot_generation_items (
      generation, population_ordinal, process_instance_id, expected_ordinal, expected_process_id, expected_definition_version,
      expected_source_sha256, expected_public_identity_json, expected_process_locator, expected_observation, state
    )
    SELECT 1, population_ordinal, process_instance_id, ordinal, process_id, definition_version,
      source_sha256, public_identity_json, process_locator, observation, CASE WHEN observation = 'closed' THEN 'succeeded' ELSE 'pending' END
    FROM bpmn_platform.operate_process_instances WHERE population_ordinal <= 2
  `,
  work: `
    INSERT INTO bpmn_platform.work_snapshot_generation_items (
      generation, population_ordinal, process_instance_id, expected_public_instance_json, expected_work_locator, expected_observation, state
    )
    SELECT 1, population_ordinal, process_instance_id, public_instance_json, work_locator, observation, CASE WHEN observation = 'closed' THEN 'succeeded' ELSE 'pending' END
    FROM bpmn_platform.work_processes WHERE population_ordinal <= 2
  `,
} as const;

if (baseUrl === undefined) {
  test("the upgrade of an unfinished round requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const { runtime, create, migrate, drop } = migratedDatabase(baseUrl, "closed-count-upgrade");
  const { start, lists, turn, round, rounds } = snapshotLists(runtime);
  before(create);
  after(drop);

  test("a round begun before the migration is finished after it, and covers its closed instances by rows and by number", async () => {
    await migrate(30);
    await start("open-1", "ended-1", "open-2", "ended-2");
    for (const list of lists()) {
      for (const id of ["ended-1", "ended-2"]) await list.end(id);
      await runtime.query({
        text: `
          INSERT INTO ${list.tables.generations} (generation, target_population_head, materialized_through, succeeded_count, state)
          VALUES (1, 4, 2, 1, 'building');
          UPDATE ${list.tables.control} SET next_generation = 2, building_generation = 1;
          ${earlierStep[list.name]}
        `,
      });
    }
    await migrate();
    for (const list of lists()) {
      assert.deepEqual(await rounds(list), [{ generation: 1, state: "building", closed: 0, items: 2, contents: 0 }], list.name);
      await turn(list);
      assert.deepEqual(await rounds(list), [{ generation: 1, state: "completed", closed: 1, items: 3, contents: 2 }], list.name);
      assert.deepEqual((await list.read()).told, ["open-1", "open-2"]);
      await round(list);
      assert.deepEqual((await rounds(list)).at(-1), { generation: 2, state: "completed", closed: 2, items: 2, contents: 2 }, list.name);
      assert.deepEqual((await list.read()).told, ["open-1", "open-2"]);
    }
  });
}
