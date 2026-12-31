/** The looks at the engine's list and the comparison with what was read, in the real database (`instance-readings-contract.ts`). */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";

import { PostgresqlProcessInstanceRepository } from "@bpmn-lean/platform-operate";
import { dueReadingsSql, endSilence, instanceLookDueSql, longestUnreadSql, PostgresqlInstanceLookRepository, recordLook, recordPage, recordReading } from "@bpmn-lean/platform-recovery-runtime";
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
    // The views decide which actions count; what the readings have to do with them is told by rows of their form alone.
    await runtime.query({
      text: `
        CREATE TABLE bpmn_platform.given_actions (source text, ordinal bigint, hosting_process_instance_id bytea, outcome text);
        CREATE OR REPLACE VIEW bpmn_platform.possible_instance_changes AS SELECT source, ordinal, hosting_process_instance_id FROM bpmn_platform.given_actions
      `,
    });
  });
  after(drop);
  beforeEach(async () => {
    await runtime.query({
      text: `
        TRUNCATE bpmn_platform.operate_process_instances, bpmn_platform.operate_incident_snapshot_control, bpmn_platform.operate_engine_population,
          bpmn_platform.instance_look, bpmn_platform.instance_readings, bpmn_platform.engine_silence, bpmn_platform.recovery_leases, bpmn_platform.given_actions CASCADE;
        INSERT INTO bpmn_platform.operate_incident_snapshot_control (singleton, population_head) VALUES (true, 0)
      `,
    });
  });

  const due = async (now?: number) => (await runtime.query({ text: `${dueReadingsSql(now === undefined ? undefined : `${String(now)}::bigint`)} ORDER BY candidate_key` })).rows
    .map(({ candidate_key: key }) => Buffer.from(key as Uint8Array).toString());
  const instances = new PostgresqlProcessInstanceRepository(runtime);
  const register = async (id: string) => { await instances.recordConfirmed(processPublication(id)); };
  const store: InstanceReadingsStore = {
    session: runtime,
    register,
    due,
    close: async (id) => { await instances.recordObservation(id, "closed"); },
    unread: async (now) => {
      const { rows: [row] } = await runtime.query({ text: longestUnreadSql("net", `${String(now)}::bigint`), values: [1] });
      return row === undefined ? null : Buffer.from(row.candidate_key as Uint8Array).toString();
    },
    putOff: async (id, forMs) => {
      await runtime.query({
        text: "INSERT INTO bpmn_platform.recovery_leases (family, item_key, state, attempt_count, next_attempt_at) VALUES ('net', $1, 'ready', 1, clock_timestamp() + $2 * interval '1 millisecond') ON CONFLICT (family, item_key) DO UPDATE SET next_attempt_at = excluded.next_attempt_at",
        values: [Buffer.from(id), forMs],
      });
    },
    act: async (source, id, ordinal, outcome = "committed") => {
      await runtime.query({ text: "INSERT INTO bpmn_platform.given_actions VALUES ($1, $2, $3, $4)", values: [source, ordinal, Buffer.from(id), outcome] });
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

  test("a look at five thousand instances takes three statements and writes the rows of those alone that moved", async () => {
    const ids = Array.from({ length: 5_000 }, (_, index) => `instance-${String(index)}`);
    await register(ids[0]!);
    await runtime.query({
      text: `
        INSERT INTO bpmn_platform.operate_process_instances (
          process_instance_id, process_id, definition_version, source_sha256, public_identity_json, process_locator, observation, population_ordinal
        ) SELECT given.id, process_id, definition_version, source_sha256, public_identity_json, process_locator, observation, population_ordinal + given.number
        FROM bpmn_platform.operate_process_instances CROSS JOIN unnest($1::bytea[]) WITH ORDINALITY AS given (id, number)
      `,
      values: [ids.slice(1).map((id) => Buffer.from(id))],
    });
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
    assert.deepEqual(changed, [1, 1, 50, 0]);

    // The first page of the next look: only what moved is written until the last whole one, of 5,000, is older than 17 seconds
    // (`confirmedAnewAfterMs`), and then every instance of the page, once.
    const page = (at: number) => ({ beganAtEpochMs: at, endedAtEpochMs: at, listed: listed.slice(0, 500).map((instance, index) => ({ ...instance, mark: index === 1 ? "run:3" : instance.mark, listedAtEpochMs: at })) });
    for (const [at, rows] of [[19_000, 1], [22_000, 0], [22_001, 494], [23_000, 0]] as const) {
      changed.length = 0;
      await recordPage(counting, 5_000, page(at));
      assert.deepEqual(changed, [1, 0, rows], String(at));
    }
  });

  test("pages and looks of several recovery Workers at once wait for each other and never for ever", async () => {
    const ids = Array.from({ length: 200 }, (_, index) => `instance-${String(index)}`);
    for (const id of ids) {
      await register(id);
      await recordReading(runtime, { processInstanceId: id, readAtEpochMs: 1_000, mark: "run:1", listedMark: null, lookAgainAtEpochMs: null, incomplete: false, actionHeads: { work: 0, operate: 0 } });
    }
    const listedAt = (at: number) => (at % 2 === 0 ? ids : ids.toReversed()).map((processInstanceId) => ({ processInstanceId, mark: `run:${String(at)}`, listedAtEpochMs: at }));
    await Promise.all(Array.from({ length: 24 }, async (_, index) => {
      const at = 2_000 + index;
      const told = { beganAtEpochMs: at, endedAtEpochMs: at, listed: listedAt(at) };
      await runtime.transaction(async (session) => {
        if (index % 3 === 0) await recordLook(session, null, { ...told, restsUntilEpochMs: at });
        else await recordPage(session, null, told);
      });
    }));
    const { rows } = await runtime.query({ text: "SELECT DISTINCT listed_mark, listed_at_epoch_ms::integer AS at FROM bpmn_platform.instance_readings" });
    assert.deepEqual(rows, [{ listed_mark: "run:2023", at: 2_023 }], "the newest page stands, whoever wrote last");
  });

  test("a look that waits for a reading under way judges by what that reading stored", async () => {
    await register("a");
    const read = { processInstanceId: "a", listedMark: null, lookAgainAtEpochMs: null, incomplete: false, actionHeads: { work: 0, operate: 0 } };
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

  test("the first answer after an outage makes the items due that it had put off, and one after a short silence leaves them", async () => {
    for (const [silentForMs, isDue] of [[60_000, true], [1_000, false]] as const) {
      await runtime.query({ text: "DELETE FROM bpmn_platform.recovery_leases" });
      await store.putOff("a", 3_600_000);
      await runtime.query({ text: "INSERT INTO bpmn_platform.engine_silence (since_epoch_ms) SELECT floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint - $1::bigint", values: [silentForMs] });
      await endSilence(runtime, "other");
      await runtime.query({ text: "INSERT INTO bpmn_platform.engine_silence (since_epoch_ms) SELECT floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint - $1::bigint", values: [silentForMs] });
      const due = async () => (await runtime.query({ text: "SELECT next_attempt_at <= clock_timestamp() AS due FROM bpmn_platform.recovery_leases" })).rows;
      assert.deepEqual(await due(), [{ due: false }], "another family's items are its own");
      await endSilence(runtime, "net");
      assert.deepEqual([await due(), (await runtime.query({ text: "SELECT 1 FROM bpmn_platform.engine_silence" })).rows], [[{ due: isDue }], []]);
    }
  });
}
