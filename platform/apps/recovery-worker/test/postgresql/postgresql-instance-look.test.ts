/** The looks at the engine's list and the comparison with what was read, in the real database (`instance-readings-contract.ts`). */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";

import { PostgresqlProcessInstanceRepository } from "@bpmn-lean/platform-operate";
import { dueReadingsSql, instanceLookDueSql, PostgresqlInstanceLookRepository, recordLook, recordReading } from "@bpmn-lean/platform-recovery-runtime";
import type { PostgresqlQuery } from "@bpmn-lean/platform-postgresql-runtime";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { instanceReadingsContract } from "../../../../foundation/recovery-runtime/test/support/instance-readings-contract.ts";
import type { InstanceReadingsStore } from "../../../../foundation/recovery-runtime/test/support/instance-readings-contract.ts";
import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("the looks at the engine's list require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const { runtime, create, migrate, drop } = migratedDatabase(baseUrl, "instance-look");
  before(async () => {
    await create();
    await migrate();
    // The view decides which actions count; what the readings have to do with them is told by rows of its form alone.
    await runtime.query({
      text: `
        CREATE TABLE bpmn_platform.given_actions (source text, ordinal bigint, hosting_process_instance_id bytea, action_kind text, event_json text);
        CREATE OR REPLACE VIEW bpmn_platform.committed_instance_actions AS SELECT * FROM bpmn_platform.given_actions
      `,
    });
  });
  after(drop);
  beforeEach(async () => {
    await runtime.query({
      text: `
        TRUNCATE bpmn_platform.operate_process_instances, bpmn_platform.operate_incident_snapshot_control, bpmn_platform.operate_engine_population,
          bpmn_platform.instance_look, bpmn_platform.instance_readings, bpmn_platform.given_actions CASCADE;
        INSERT INTO bpmn_platform.operate_incident_snapshot_control (singleton, population_head, next_generation) VALUES (true, 0, 1)
      `,
    });
  });

  const due = async (now?: number) => (await runtime.query({ text: `${dueReadingsSql(now === undefined ? undefined : `${String(now)}::bigint`)} ORDER BY candidate_key` })).rows
    .map(({ candidate_key: key }) => Buffer.from(key as Uint8Array).toString());
  const register = async (id: string) => { await new PostgresqlProcessInstanceRepository(runtime).recordConfirmed(processPublication(id)); };
  const store: InstanceReadingsStore = {
    session: runtime,
    register,
    due,
    act: async (source, id, ordinal) => {
      await runtime.query({ text: "INSERT INTO bpmn_platform.given_actions VALUES ($1, $2, $3, 'completeTask', '{}')", values: [source, ordinal, Buffer.from(id)] });
    },
    putBack: async (since) => {
      await runtime.query({ text: "DELETE FROM bpmn_platform.operate_engine_population" });
      await runtime.query({
        text: `
          INSERT INTO bpmn_platform.operate_engine_population (
            revision, looked_at_epoch_ms, first_run_id, recorded_at_epoch_ms, seen_run_started_at_epoch_ms, seen_history_length, seen_at_epoch_ms, older_since_epoch_ms
          ) VALUES (1, 1, 'run', 1, 1, 1, 1, $1)
        `,
        values: [since],
      });
    },
  };
  for (const [name, exercise] of Object.entries(instanceReadingsContract)) test(name, async () => { await exercise(store); });

  test("a look is due before the first, after its rest, and when its beginning is still to come", async () => {
    const repository = new PostgresqlInstanceLookRepository(runtime);
    const isDue = async () => (await runtime.query({ text: instanceLookDueSql })).rows.length === 1;
    assert.deepEqual([(await repository.read()).beganAtEpochMs, await isDue()], [null, true]);
    let last: number | null = null;
    for (const [beganAgoMs, restMs, expected] of [[1_000, 60_000, false], [1_000, 1_000, true], [-60_000, 600_000, true]] as const) {
      const { beganAtEpochMs, nowEpochMs } = await repository.read();
      assert.equal(beganAtEpochMs, last);
      last = nowEpochMs - beganAgoMs;
      const look = { beganAtEpochMs: last, endedAtEpochMs: last, restsUntilEpochMs: last + restMs, listed: [] };
      assert.deepEqual([await repository.write(null, look), await repository.write(beganAtEpochMs, look)], [beganAtEpochMs === null, beganAtEpochMs !== null]);
      assert.equal(await isDue(), expected, String([beganAgoMs, restMs]));
    }
  });

  test("a look at five thousand instances takes two statements and writes the rows of those alone that moved", async () => {
    const ids = Array.from({ length: 5_000 }, (_, index) => `instance-${String(index)}`);
    await runtime.query({
      text: `
        INSERT INTO bpmn_platform.instance_readings (process_instance_id, read_at_epoch_ms, read_mark, listed_mark, readings_in_vain, work_action_head, operate_action_head, schema_epoch)
        SELECT id, 1000, 'run:1', 'run:1', 0, 0, 0, 1 FROM unnest($1::bytea[]) AS id
      `,
      values: [ids.map((id) => Buffer.from(id))],
    });
    const changed: (number | null)[] = [];
    const counting = { query: async (query: PostgresqlQuery) => {
      const result = await runtime.query(query);
      changed.push(result.rowCount);
      return result;
    } } as typeof runtime;
    const listed = ids.map((processInstanceId, index) => ({ processInstanceId, mark: index % 100 === 0 ? "run:2" : "run:1", listedAtEpochMs: 5_000 }));
    assert.equal(await recordLook(counting, null, { beganAtEpochMs: 5_000, endedAtEpochMs: 6_000, restsUntilEpochMs: 11_000, listed }), true);
    assert.deepEqual(changed, [1, 50]);
  });

  test("a look that waits for a reading under way judges by what that reading stored", async () => {
    await register("a");
    const read = { processInstanceId: "a", listedMark: null, lookAgainAtEpochMs: null, actionHeads: { work: 0, operate: 0 } };
    await recordReading(runtime, { ...read, readAtEpochMs: 1_000, mark: "run:1" });
    const stored = Promise.withResolvers<void>();
    const reading = runtime.transaction(async (session) => {
      await recordReading(session, { ...read, readAtEpochMs: 2_000, mark: "run:2" });
      stored.resolve();
      await new Promise((resolve) => { setTimeout(resolve, 200); });
    });
    await stored.promise;
    await recordLook(runtime, null, { beganAtEpochMs: 5_000, endedAtEpochMs: 6_000, restsUntilEpochMs: 11_000, listed: [{ processInstanceId: "a", mark: "run:2", listedAtEpochMs: 5_000 }] });
    await reading;
    assert.deepEqual((await runtime.query({ text: "SELECT listed_mark, behind_since_epoch_ms FROM bpmn_platform.instance_readings" })).rows, [{ listed_mark: "run:2", behind_since_epoch_ms: null }]);
  });
}
