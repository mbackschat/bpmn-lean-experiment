/** How the notes of deleted instances go, the Messages that reached nobody and the Signals, by their own age over the real database. */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";

import { DefinitionsRecoveryFamily, PostgresqlConfirmedProcessInstanceRepository, PostgresqlDefinitionsRecoveryCandidateSource } from "@bpmn-lean/platform-definitions";
import type { PostgresqlQuery } from "@bpmn-lean/platform-postgresql-runtime";
import { LeaseMutationResult, RecoveryHandlerOutcomeKind } from "@bpmn-lean/platform-recovery-runtime";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { databaseNow, dayMs, deletionStore, letItBeTurnedOn } from "../support/deletion-store.ts";
import { copyInstance, explain, planSettings, rowsSeen } from "../support/statement-plans.ts";
import type { PlanNode } from "../support/statement-plans.ts";

const { removeMessagesToNobody, removeOldNotes, removeOldSignals } = await import(new URL("../../dist/deletion-leftovers.js", import.meta.url).href) as typeof import("../../src/deletion-leftovers.ts");
const { InstanceDeletion } = await import(new URL("../../dist/deletion-turn.js", import.meta.url).href) as typeof import("../../src/deletion-turn.ts");

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const hourMs = 3_600_000;
const all = { only: null, except: [], onPicked: () => undefined } as const;

if (baseUrl === undefined) {
  test("what is left of deleted instances requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "deletion-leftovers");
  const { runtime } = database;
  const { ask, unchecked, empty, set, ended } = deletionStore(runtime);
  before(async () => {
    await database.createMigrated();
    await ask(letItBeTurnedOn);
  });
  after(async () => { await database.drop(); });
  beforeEach(async () => {
    await empty();
    await unchecked("DELETE FROM bpmn_platform.definition_schedules");
  });

  /** Notes of instances that were deleted so many days and a minute ago. */
  const noted = async (days: number, ...ids: readonly string[]) => {
    await ask(`
      INSERT INTO bpmn_platform.confirmed_process_instances (process_instance_id, public_instance_json, work_locator, state, operate_pending, work_pending, deleted_at_epoch_ms, deleted_after_days)
      SELECT convert_to(id, 'UTF8'), '{}', convert_to(id, 'UTF8'), 'deleted', false, false, ${databaseNow} - $2::bigint, 90 FROM unnest($1::text[]) AS id
    `, ids, days * dayMs + 60_000);
  };
  const notes = async () => (await ask("SELECT convert_from(process_instance_id, 'UTF8') AS id FROM bpmn_platform.confirmed_process_instances ORDER BY process_instance_id")).map(({ id }) => id);
  const remove = async (retentionMs: number | null = dayMs) => await runtime.transaction(async (session) => await removeOldNotes(session, { ...all, retentionMs }));
  /** A Message that was answered so many milliseconds ago. */
  const answered = async (id: string, agoMs: number, named: string | null = null, kind = "message") => {
    await ask(`
      INSERT INTO bpmn_platform.operate_sent_commands (kind, command_id, actor_id, sent_at_epoch_ms, asks_at_epoch_ms, content_sha256, engine_sha256, name, receivers, value_names_json, result_json, answered_at_epoch_ms, named_process_instance_id)
      VALUES ($4, $1, 'shop'::bytea, 1, 1, repeat('ab', 32), repeat('12', 32), 'paid'::bytea, CASE WHEN $4 = 'message' THEN 'waiting' END, '[]', '{"kind":"noReceiver"}', ${databaseNow} - $2::bigint, $3)
    `, Buffer.from(id), agoMs, named === null ? null : Buffer.from(named), kind);
  };
  const messages = async () => (await ask("SELECT convert_from(command_id, 'UTF8') AS id FROM bpmn_platform.operate_sent_commands ORDER BY command_id")).map(({ id }) => id);
  const clean = async (retentionMs: number | null = dayMs) => await runtime.transaction(async (session) => await removeMessagesToNobody(session, { ...all, retentionMs }));
  const silence = async (retentionMs: number | null = dayMs) => await runtime.transaction(async (session) => await removeOldSignals(session, { ...all, retentionMs }));

  test("a note goes 400 days after the decision, later where Temporal keeps ended Runs for longer, and never while nobody knows for how long", async () => {
    await set(true);
    await noted(399, "young");
    await noted(400, "old");
    await remove(null);
    assert.deepEqual(await notes(), ["old", "young"]);
    await remove(500 * dayMs);
    assert.deepEqual(await notes(), ["old", "young"]);
    assert.deepEqual(await remove(), { isFull: false });
    assert.deepEqual(await notes(), ["young"]);
    await noted(529, "within");
    await noted(530, "beyond");
    await remove(500 * dayMs);
    assert.deepEqual(await notes(), ["within", "young"]);
  });

  test("no note, no Message and no Signal goes while the deletion is off or in its first 24 hours", async () => {
    await noted(1_000, "old");
    await answered("nobody", 1_000 * dayMs);
    await answered("signal", 1_000 * dayMs, null, "signal");
    const nothing = async (when: string) => {
      await remove();
      await clean();
      await silence();
      assert.deepEqual([await notes(), await messages()], [["old"], ["nobody", "signal"]], when);
    };
    await nothing("never turned on");
    await set(true, 90, -23);
    await nothing("its first 24 hours");
    await set(true, 90);
    await set(false, 90);
    await nothing("turned off");
    await set(true, 90);
    await remove();
    await clean();
    await silence();
    assert.deepEqual([await notes(), await messages()], [[], []]);
  });

  test("the note stays while a planned start names the instance or its data is not cleared, and then no recovery has anything to do with it", async () => {
    await ended(2, "not-cleared");
    await ask("DELETE FROM bpmn_platform.confirmed_process_instances");
    await noted(1_000, "cancelled", "not-cleared", "planned");
    for (const [id, state] of [["planned", "started"], ["cancelled", "cancelled"]] as const) await unchecked(`
      INSERT INTO bpmn_platform.definition_schedules (process_id, version, schedule_id, source_kind, source_id, source_sha256, source_byte_length, semantic_profile, start_capabilities_json,
        timer_start_event_id, due_at, process_instance_id, host_schedule_id, state, cleanup_complete, process_locator)
      VALUES ('process'::bytea, 1, $1, 'bpmnSource', 'source'::bytea, repeat('a', 64), 1, 'profile'::bytea, '{}', 'timer'::bytea, '2026-01-01T00:00:00.000Z', $1, $1, $2::text, true, CASE WHEN $2::text = 'started' THEN $1 END)
    `, Buffer.from(id), state);
    const planned = async () => (await new PostgresqlDefinitionsRecoveryCandidateSource(runtime).listCandidateKeys(DefinitionsRecoveryFamily.Schedule, 10)).length;
    await set(true);
    await remove();
    assert.deepEqual([await notes(), await planned()], [["not-cleared", "planned"], 0]);
    await ask("DELETE FROM bpmn_platform.confirmed_process_instances WHERE process_instance_id = 'planned'::bytea");
    assert.equal(await planned(), 1, "without its note the instance would be registered once more");
  });

  test("the identity of a deleted instance is refused while there is a note, and afterwards it is that of a new one", async () => {
    await set(true);
    const rows = new PostgresqlConfirmedProcessInstanceRepository(runtime);
    const { instance, locator } = processPublication("again");
    const publication = { instance: { processInstanceId: "again", definition: { ...instance.definition, sourceOverlay: null, startCapabilities: { messageStarts: [], timerStarts: [] } } }, locator };
    const start = async () => await rows.reserveDirect({ ...publication, intent: { protocol: "direct-start-v1", intentSha256: "2".repeat(64) }, startCommandBytes: new TextEncoder().encode('{"initialVariables":[]}') } as never);
    assert.equal((await start()).inserted, true);
    await ask(`UPDATE bpmn_platform.confirmed_process_instances SET state = 'deleted', deleted_at_epoch_ms = 1, deleted_after_days = 90, direct_intent_json = NULL, direct_start_command = NULL, starter_kind = NULL, started_by = NULL`);
    assert.equal((await start()).inserted, false);
    await remove();
    assert.equal(await rows.get("again"), null);
    assert.equal((await start()).inserted, true);
    await remove();
    assert.deepEqual(await notes(), ["again"], "and it is no note");
  });

  test("a Message that reached nobody goes after the default days, never before Temporal has forgotten it, and stays without a default", async () => {
    await answered("fresh", 89 * dayMs);
    await answered("old", 90 * dayMs + 60_000);
    await answered("told", 1_000 * dayMs, "somebody");
    await answered("signal", 1_000 * dayMs, null, "signal");
    await set(true);
    await clean();
    assert.equal((await messages()).length, 4, "no default");
    await set(true, 90);
    await clean(null);
    await clean(90 * dayMs);
    assert.equal((await messages()).length, 4, "Temporal may still have its answer");
    await clean();
    assert.deepEqual(await messages(), ["fresh", "signal", "told"]);
    await set(true, 0);
    await clean(89 * dayMs - hourMs - 60_000);
    assert.deepEqual(await messages(), ["signal", "told"]);
  });

  test("a Signal goes by the same days as such a Message, whoever it reached, and one that nobody answered for stays", async () => {
    await answered("fresh", 89 * dayMs, null, "signal");
    await answered("old", 90 * dayMs + 60_000, null, "signal");
    await answered("open", 1_000 * dayMs, null, "signal");
    await ask("UPDATE bpmn_platform.operate_sent_commands SET result_json = NULL, answered_at_epoch_ms = NULL WHERE command_id = 'open'::bytea");
    // The same identifier can belong to one of each kind.
    await answered("old", 1_000 * dayMs);
    await set(true);
    await silence();
    await set(true, 90);
    await silence(null);
    await silence(90 * dayMs);
    assert.equal((await messages()).length, 4, "no default, or Temporal may still have its answer");
    await silence();
    assert.deepEqual(await ask("SELECT kind, convert_from(command_id, 'UTF8') AS id FROM bpmn_platform.operate_sent_commands ORDER BY kind, command_id"), [
      { kind: "message", id: "old" }, { kind: "signal", id: "fresh" }, { kind: "signal", id: "open" },
    ]);
  });

  test("Signals whose answers name very many go in parts of sixteen megabytes, and the next part is asked for at once", async () => {
    await set(true, 90);
    for (let signal = 0; signal < 60; signal += 1) await answered(`signal-${String(signal).padStart(2, "0")}`, 1_000 * dayMs, null, "signal");
    // Digests cannot be compressed, so each answer takes the 384 KiB that it may have.
    await ask("UPDATE bpmn_platform.operate_sent_commands SET result_json = (SELECT string_agg(encode(sha256(convert_to(convert_from(command_id, 'UTF8') || number, 'UTF8')), 'hex'), '') FROM generate_series(1, 6144) AS number)");
    const left: number[] = [];
    for (let parts = 0; parts < 10; parts += 1) {
      const { isFull } = await silence();
      left.push((await messages()).length);
      if (!isFull) break;
    }
    assert.ok(left.length >= 2 && left[0]! > 0 && left[0]! < 60, JSON.stringify(left));
    assert.equal(left.at(-1), 0);
  });

  test("a Message whose answer came after its instance was cleared goes with the note, and the note waits for it", async () => {
    await set(true);
    await noted(1_000, "late", "none");
    await answered("just", 1_000, "late");
    await answered("long-ago", 100 * dayMs, "late");
    await remove();
    assert.deepEqual([await notes(), await messages()], [["late"], ["just"]]);
    await ask("UPDATE bpmn_platform.operate_sent_commands SET answered_at_epoch_ms = 1");
    await remove();
    assert.deepEqual([await notes(), await messages()], [[], []]);
  });

  test("one of a thousand notes that cannot be removed is named, and the others go in the same turn", async () => {
    await set(true);
    await noted(1_000, ...Array.from({ length: 1_000 }, (_, index) => `note-${String(index)}`));
    await ask("CREATE TABLE bpmn_platform.still_refers (process_instance_id bytea PRIMARY KEY REFERENCES bpmn_platform.confirmed_process_instances (process_instance_id))");
    try {
      await ask("INSERT INTO bpmn_platform.still_refers VALUES ('note-437'::bytea)");
      const reported: { key: string; step: string }[] = [];
      const deletion = new InstanceDeletion({ retention: { read: async () => ({ retentionMs: dayMs, failure: null }) }, reportFailure: (error) => { reported.push(error as never); } });
      const outcome = await deletion.turn({
        deadlineEpochMs: Date.now() + 10_000, signal: new AbortController().signal,
        applyWhileOwned: async (apply: (session: never) => Promise<void>) => { await runtime.transaction(async (session) => { await apply(session as never); }); return LeaseMutationResult.Applied; },
      } as never);
      assert.equal(outcome.kind, RecoveryHandlerOutcomeKind.Complete);
      assert.deepEqual([await notes(), reported.map(({ key, step }) => [Buffer.from(key, "hex").toString(), step])], [["note-437"], [["note-437", "note"]]]);
    } finally {
      await ask("DROP TABLE bpmn_platform.still_refers");
    }
  });

  const seen = (node: PlanNode): number => Math.max(rowsSeen(node), ...(node.Plans ?? []).map(seen));

  test("a question for old notes, Messages and Signals reads none that are not due, and no other instances, whatever PostgreSQL knows of the tables", async (context) => {
    await ended(2, "order-0");
    await ask("DELETE FROM bpmn_platform.confirmed_process_instances");
    await copyInstance(runtime, "order-0", 1, 30_000, 0, ["operate_process_instances"]);
    await set(true, 90);
    await noted(1_000, "due-1", "due-2", "due-3");
    for (const id of ["due-1", "due-2", "due-3"]) for (const kind of ["message", "signal"]) await answered(id, 1_000 * dayMs, null, kind);
    await ask(`
      INSERT INTO bpmn_platform.confirmed_process_instances (process_instance_id, public_instance_json, work_locator, state, operate_pending, work_pending, deleted_at_epoch_ms, deleted_after_days)
      SELECT convert_to('note-' || number, 'UTF8'), '{}', 'locator'::bytea, CASE WHEN number % 2 = 0 THEN 'deleted' ELSE 'confirmed' END, false, false,
        CASE WHEN number % 2 = 0 THEN ${databaseNow} - number END, CASE WHEN number % 2 = 0 THEN 90 END FROM generate_series(1, 30000) AS number
    `);
    await ask(`
      INSERT INTO bpmn_platform.operate_sent_commands (kind, command_id, actor_id, sent_at_epoch_ms, asks_at_epoch_ms, content_sha256, engine_sha256, name, receivers, value_names_json, result_json, answered_at_epoch_ms, named_process_instance_id)
      SELECT 'message', convert_to('message-' || number, 'UTF8'), 'shop'::bytea, 1, 1, repeat('ab', 32), repeat('12', 32), 'paid'::bytea, 'waiting', '[]', '{"kind":"noReceiver"}',
        CASE WHEN number % 2 = 0 THEN 1 ELSE ${databaseNow} END, CASE WHEN number % 2 = 0 THEN 'somebody'::bytea END FROM generate_series(1, 30000) AS number
      UNION ALL
      SELECT 'signal', convert_to('signal-' || number, 'UTF8'), 'shop'::bytea, 1, 1, repeat('ab', 32), repeat('12', 32), 'paid'::bytea, NULL, '[]', '{"kind":"broadcast"}',
        ${databaseNow}, NULL FROM generate_series(1, 30000) AS number
    `);
    for (const table of ["confirmed_process_instances", "operate_sent_commands", "operate_process_instances"]) await ask(`ANALYZE bpmn_platform.${table}`);
    const asked: PostgresqlQuery[] = [];
    await assert.rejects(runtime.transaction(async (session) => {
      const query = async (statement: PostgresqlQuery) => { asked.push(statement); return await session.query(statement); };
      for (const removeOld of [removeOldNotes, removeMessagesToNobody, removeOldSignals]) await removeOld({ query } as never, { ...all, retentionMs: dayMs });
      throw new Error("taken back, so that they are due again");
    }), /taken back/u);
    const picks = asked.filter(({ text }) => /FOR UPDATE/u.test(text));
    assert.equal(picks.length, 3);
    for (const [name, setting] of Object.entries(planSettings(["confirmed_process_instances", "operate_sent_commands"]))) {
      for (const pick of picks) {
        const { Plan: plan } = await explain(runtime, "ANALYZE", pick, [setting, "SET LOCAL enable_sort = off"]);
        context.diagnostic(`${name}: ${String(seen(plan))} rows`);
        assert.equal(plan["Actual Rows"], 3);
        assert.ok(seen(plan) <= 10, `${name}: ${JSON.stringify(plan)}`);
      }
    }
  });
}
