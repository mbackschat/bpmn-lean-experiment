/** The looks at the engine's list and the comparison with what was read, in the real database (`instance-readings-contract.ts`). */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";

import type { PostgresqlQuery, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { dueReadingsSql, endSilence, instanceLookDueSql, longestUnreadSql, PostgresqlInstanceLookRepository, recordPage, recordReading } from "@bpmn-lean/platform-recovery-runtime";

import { untilOneWaits } from "../../../postgresql-runtime/test/support/lock-waits.ts";
import { migratedDatabase } from "../../../postgresql-runtime/test/support/migrated-database.ts";
import { instanceReadingsContract } from "../support/instance-readings-contract.ts";
import type { InstanceReadingsStore } from "../support/instance-readings-contract.ts";
import { recordLook } from "../support/record-look.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("the looks at the engine's list require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const { runtime, createMigrated, drop } = migratedDatabase(baseUrl, "instance-look");
  before(async () => {
    await createMigrated();
  });
  after(drop);
  beforeEach(async () => {
    await runtime.query({
      text: `
        TRUNCATE bpmn_platform.operate_process_instances, bpmn_platform.operate_incident_snapshot_control, bpmn_platform.operate_engine_population,
          bpmn_platform.instance_look, bpmn_platform.instance_readings, bpmn_platform.engine_silence, bpmn_platform.recovery_leases,
          bpmn_platform.work_audit_outbox, bpmn_platform.operate_incident_action_audit_outbox CASCADE;
        INSERT INTO bpmn_platform.operate_incident_snapshot_control (singleton, population_head) VALUES (true, 0)
      `,
    });
  });

  const dueAt = (now?: string) => `${dueReadingsSql("news", now)} UNION ${dueReadingsSql("again", now)} ORDER BY candidate_key`;
  const due = async (now?: number) => (await runtime.query({ text: dueAt(now === undefined ? undefined : `${String(now)}::bigint`) })).rows
    .map(({ candidate_key: key }) => Buffer.from(key as Uint8Array).toString());
  /** Makes open registrations of the instances. Whose they are and what else they tell plays no part here. */
  const register = async (...ids: readonly string[]) => {
    await runtime.query({
      text: `
        INSERT INTO bpmn_platform.operate_process_instances (
          process_instance_id, process_id, definition_version, source_sha256, public_identity_json, process_locator, observation, population_ordinal
        ) SELECT id, 'process'::bytea, 1, repeat('a', 64), '{}', id, 'active', (SELECT count(*) FROM bpmn_platform.operate_process_instances) + number
        FROM unnest($1::bytea[]) WITH ORDINALITY AS given (id, number)
      `,
      values: [ids.map((id) => Buffer.from(id))],
    });
  };
  const store: InstanceReadingsStore = {
    session: runtime,
    register,
    due,
    close: async (id) => {
      await runtime.query({ text: "UPDATE bpmn_platform.operate_process_instances SET observation = 'closed' WHERE process_instance_id = $1", values: [Buffer.from(id)] });
    },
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
      // The event alone is of interest here, so nothing is stored of the action that it belongs to.
      await runtime.transaction(async (session) => {
        await session.query({ text: "SET LOCAL session_replication_role = replica" });
        await session.query({
          text: `
            INSERT INTO bpmn_platform.${{ work: "work_audit_outbox", operate: "operate_incident_action_audit_outbox" }[source]}
              (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id)
            VALUES ($1, $2, $2, $3, '{}', true, $4)
          `,
          values: [ordinal, Buffer.from(`event-${String(ordinal)}`), outcome, Buffer.from(id)],
        });
      });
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
      assert.deepEqual([await recordLook(runtime, null, look), await recordLook(runtime, beganAtEpochMs, look)], [beganAtEpochMs === null, beganAtEpochMs !== null]);
      assert.equal(await isDue(), expected, String([beganAgoMs, restMs]));
    }
  });

  test("a look at five thousand instances takes a few statements for all of them, and writes the rows of those alone that moved", async () => {
    const ids = Array.from({ length: 5_000 }, (_, index) => `instance-${String(index)}`);
    await register(...ids);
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
    } } as Parameters<typeof recordPage>[0];
    const over = { ...counting, transaction: async (run) => await run(counting as PostgresqlSession) } as typeof runtime;
    const listed = ids.map((processInstanceId, index) => ({ processInstanceId, mark: index % 100 === 0 ? "run:2" : "run:1", listedAtEpochMs: 5_000 }));
    assert.equal(await recordLook(over, null, { beganAtEpochMs: 5_000, endedAtEpochMs: 6_000, restsUntilEpochMs: 11_000, listed }), true);
    // Both slices of the readings, of which the second has none, with the row of the look and the news between them; then, from
    // where on pages note what they learn, the instances that are behind and their lacking steps; that there was this look; and what is owed
    // for ended ones, in either module.
    assert.deepEqual(changed, [5_000, 1, 50, 0, 1, 50, 1, 1, 1, 0, 0]);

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
    await register(...ids);
    for (const id of ids) {
      await recordReading(runtime, { processInstanceId: id, readAtEpochMs: 1_000, mark: "run:1", listedMark: null, lookAgainAtEpochMs: null, incomplete: false, actionHeads: { work: 0, operate: 0 } });
    }
    const listedAt = (at: number) => (at % 2 === 0 ? ids : ids.toReversed()).map((processInstanceId) => ({ processInstanceId, mark: `run:${String(at)}`, listedAtEpochMs: at }));
    await Promise.all(Array.from({ length: 24 }, async (_, index) => {
      const at = 2_000 + index;
      const told = { beganAtEpochMs: at, endedAtEpochMs: at, listed: listedAt(at) };
      if (index % 3 === 0) await recordLook(runtime, null, { ...told, restsUntilEpochMs: at });
      else await runtime.transaction(async (session) => { await recordPage(session, null, told); });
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
      await untilOneWaits(runtime);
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
