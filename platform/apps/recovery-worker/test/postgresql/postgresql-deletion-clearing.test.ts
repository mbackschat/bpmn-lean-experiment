/** How the data of ended instances goes after the decision, in turns of the Worker's own loop over the real database. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { readFile } from "node:fs/promises";
import { after, before, beforeEach, test } from "node:test";

import { PostgresqlConfirmedProcessInstanceRepository, PostgresqlDefinitionTimerStartRepository, PostgresqlMessageStartPublicationRepository } from "@bpmn-lean/platform-definitions";
import { askHeldBackAgain, OperatePostgresqlRecoveryFamily, pickInstancesToClear, PostgresqlFlowNodeMetricsReader, PostgresqlOperateRecoveryCandidateSource } from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlRecoveryLeaseStore, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { databaseNow, dayMs, deletionStore, letItBeTurnedOn } from "../support/deletion-store.ts";
import { reviewActions } from "../support/open-lists.ts";
import { copyInstance, planSettings, rowsSeen } from "../support/statement-plans.ts";
import type { Explained, PlanNode } from "../support/statement-plans.ts";

const { clearDeletions, clearedTables } = await import(new URL("../../dist/deletion-clearing.js", import.meta.url).href) as typeof import("../../src/deletion-clearing.ts");
const { decideDeletions } = await import(new URL("../../dist/deletion-decision.js", import.meta.url).href) as typeof import("../../src/deletion-decision.ts");
const { removeMessagesToNobody, removeOldNotes, removeOldSignals } = await import(new URL("../../dist/deletion-leftovers.js", import.meta.url).href) as typeof import("../../src/deletion-leftovers.ts");
const { InstanceDeletion } = await import(new URL("../../dist/deletion-turn.js", import.meta.url).href) as typeof import("../../src/deletion-turn.ts");

type Options = ConstructorParameters<typeof InstanceDeletion>[0];
type Listed = Awaited<ReturnType<PostgresqlOperateRecoveryCandidateSource["listCandidateKeys"]>>;
type Failed = Readonly<{ key: string; step: string; tries: number | null; cause: Readonly<{ code?: string }> }>;

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const hourMs = 3_600_000;
const [stays, gone] = ["closed closed confirmed", "deleted deleted deleted"];
const ownSteps = { decide: decideDeletions, clear: clearDeletions, removeNotes: removeOldNotes, removeMessages: removeMessagesToNobody, removeSignals: removeOldSignals };
const none = { claimed: 0, completed: 0, retried: 0, permanentlyFailed: 0, leaseLost: 0, errors: 0 };

if (baseUrl === undefined) {
  test("the clearing of deleted instances requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "deletion-clearing");
  const { runtime } = database;
  const { ask, unchecked, empty, set, keep, ended, endedFor, states, again } = deletionStore(runtime);
  before(async () => {
    await database.createMigrated();
    await ask(letItBeTurnedOn);
  });
  after(async () => { await database.drop(); });
  beforeEach(empty);

  /** The Worker's loop over the family, with its failures. */
  const worker = (options: Partial<Options> = {}, listed: Listed | null = null) => {
    const [reported, failures]: [Failed[], unknown[]] = [[], []];
    const deletion = new InstanceDeletion({
      retention: { read: async () => ({ retentionMs: dayMs, failure: null }) }, reportFailure: (error) => { reported.push(error as Failed); }, ...options,
    });
    const candidates = new PostgresqlOperateRecoveryCandidateSource(runtime);
    const loop = new RecoveryLoop(new PostgresqlRecoveryLeaseStore(runtime), {
      family: OperatePostgresqlRecoveryFamily.InstanceDeletion, workerId: Buffer.from(randomUUID()), batchSize: 1, leaseDurationMs: 30_000, itemDeadlineMs: 10_000,
      retryDelayMs: 0, concurrency: 1, pollingDelayMs: 1, createLeaseToken: randomUUID,
      listCandidateKeys: async () => listed ?? await candidates.listCandidateKeys(OperatePostgresqlRecoveryFamily.InstanceDeletion, 10),
      handle: async (_lease, context) => await deletion.turn(context), reportFailure: (error) => { failures.push(error); },
    });
    return { reported, failures, turn: async () => await loop.runOnce() };
  };
  const rested = async () => { await ask("DELETE FROM bpmn_platform.operate_history_deletion_rest"); };
  /** Lets the hour after the decision pass. */
  const hourLater = async () => {
    await ask("UPDATE bpmn_platform.operate_process_instances SET deleted_at_epoch_ms = deleted_at_epoch_ms - $1::bigint WHERE deleted_at_epoch_ms IS NOT NULL", hourMs + 1_000);
    await rested();
  };
  const lost = async () => (await ask("SELECT work_records::integer AS work, operate_records::integer AS operate FROM bpmn_platform.lost_instance_records"))[0];
  const left = async () => (await ask("SELECT convert_from(process_instance_id, 'UTF8') AS id FROM bpmn_platform.operate_process_instances ORDER BY ordinal")).map(({ id }) => String(id));
  const decide = async () => await runtime.transaction(async (session) => await decideDeletions(session));
  const clear = async (retentionMs: number | null = dayMs) => await runtime.transaction(async (session) => await clearDeletions(session, { only: null, onPicked: () => undefined, retentionMs }));

  test("an instance goes an hour after the decision, the metrics of its version go on counting it, and its start is known from then on", async () => {
    await ended(2, "gone", "kept");
    await ask(`UPDATE bpmn_platform.operate_process_instances SET ended_at_epoch_ms = ${databaseNow} WHERE process_instance_id = 'kept'::bytea`);
    await keep("days", 1);
    await set(true);
    const { definition } = processPublication("gone").instance;
    const metrics = async () => {
      const read = await new PostgresqlFlowNodeMetricsReader({ runtime, maxAgeMs: 600_000 }).read(definition);
      return read.kind === "available" ? read.read.value : read;
    };
    const earlier = await metrics();
    const { turn, reported, failures } = worker();
    assert.deepEqual(await turn(), { ...none, claimed: 1, completed: 1 });
    assert.deepEqual([await states("gone", "kept"), await metrics()], [[gone, stays], earlier]);
    assert.deepEqual(await turn(), none, "nobody looks again for a minute");
    await rested();
    await turn();
    assert.deepEqual(await states("gone"), [gone], "its hour is not over");
    await hourLater();
    await turn();
    assert.deepEqual([await left(), await metrics(), await lost()], [["kept"], earlier, { work: 0, operate: 0 }]);
    const starts = await new PostgresqlConfirmedProcessInstanceRepository(runtime).recordedInstances(["gone", "never"]);
    assert.deepEqual([...starts.recorded], ["gone"], "the search of Temporal does not take it up again");
    assert.deepEqual([reported, failures], [[], []]);
  });

  test("whoever turns the deletion off within the hour, or lets the version keep its instances longer, gets them back whole", async () => {
    await ended(2, "first", "second");
    await keep("days", 1);
    const { turn } = worker();
    const nextDoor = { ...none, claimed: 1, completed: 1 };
    for (const undo of [async () => { await set(false); }, async () => { await keep("days", 90); }]) {
      await keep("days", 1);
      await set(true);
      await rested();
      await turn();
      assert.deepEqual(await states("first", "second"), [gone, gone]);
      await undo();
      await hourLater();
      assert.deepEqual(await turn(), nextDoor);
      assert.deepEqual([await states("first", "second"), await lost()], [[stays, stays], { work: 0, operate: 0 }]);
      assert.deepEqual(await ask("SELECT 1 FROM bpmn_platform.confirmed_process_instances WHERE deleted_after_days IS NOT NULL OR deleted_at_epoch_ms IS NOT NULL"), []);
    }
    await set(false);
    await rested();
    assert.deepEqual(await turn(), none, "while it is off nobody has anything to do");
  });

  /** What is stored of an instance. The two others have a key of their own kind, and these instances have no row there. */
  const storedOfOne = [...clearedTables.filter((table) => !["recovery_leases", "action_history_damage"].includes(table)), "confirmed_process_instances"];
  /** So many ended instances that are due, all alike. */
  const many = async (count: number) => {
    await ended(2, "order-0");
    await keep("days", 1);
    await set(true);
    await copyInstance(runtime, "order-0", 1, count - 1, 0, storedOfOne);
    for (const control of ["operate_incident_snapshot_control", "work_snapshot_control"]) await ask(`UPDATE bpmn_platform.${control} SET population_head = $1`, count);
  };
  const refusals: Readonly<Record<string, readonly [step: string, code: string, arrange: readonly string[], cure: readonly string[], of20: string]>> = {
    "cannot be cleared": ["clearing", "23503", [
      "CREATE TABLE bpmn_platform.still_refers (process_instance_id bytea PRIMARY KEY REFERENCES bpmn_platform.operate_process_instances (process_instance_id))",
      "INSERT INTO bpmn_platform.still_refers VALUES ('order-19'::bytea)",
    ], ["DROP TABLE bpmn_platform.still_refers"], `${gone} failed`],
    "cannot be decided on": ["deciding", "23514", [
      "ALTER TABLE bpmn_platform.work_processes ADD CONSTRAINT stays_closed CHECK (process_instance_id <> 'order-19'::bytea OR observation <> 'deleted') NOT VALID",
    ], ["ALTER TABLE bpmn_platform.work_processes DROP CONSTRAINT stays_closed"], `${stays} failed`],
  };
  for (const [name, [step, code, arrange, cure, kept]] of Object.entries(refusals)) {
    test(`one of a hundred that ${name} is held back alone, the others go at once, and it goes once that is repaired`, async () => {
      await many(100);
      for (const statement of arrange) await ask(statement);
      try {
        const { turn, reported, failures } = worker({ pause: async () => undefined });
        await turn();
        await hourLater();
        await turn();
        assert.deepEqual([await left(), await states("order-19"), failures], [["order-19"], [kept], []]);
        assert.deepEqual(reported.map(({ key, step: at, tries, cause }) => [Buffer.from(key, "hex").toString(), at, tries, cause.code]), [["order-19", step, 1, code]]);
        assert.deepEqual(await ask("SELECT hosting_process_instance_id FROM bpmn_platform.operate_flow_node_occurrences WHERE hosting_process_instance_id <> 'order-19'::bytea"), []);
        const rows = Number((await ask("SELECT count(*)::integer AS rows FROM bpmn_platform.operate_execution_publication_records"))[0]!.rows);
        assert.ok(rows > 0, "what failed is taken back, so nothing of it is gone");
        await hourLater();
        await turn();
        assert.equal(reported.length, 1, "it waits before it is tried again");
        for (const statement of cure) await ask(statement);
        await again();
        for (let turns = 0; turns < 2; turns += 1) {
          await hourLater();
          await turn();
        }
        assert.deepEqual([await left(), reported.length, await lost()], [[], 1, { work: 0, operate: 0 }]);
      } finally {
        for (const statement of cure) await ask(statement.replace("DROP TABLE ", "DROP TABLE IF EXISTS ").replace("DROP CONSTRAINT ", "DROP CONSTRAINT IF EXISTS "));
      }
    });
  }

  test("one of a hundred whose registration cannot be changed, and so cannot be set aside either, holds up none of the others", async () => {
    await many(100);
    await ask("CREATE FUNCTION bpmn_platform.refuses_change() RETURNS trigger LANGUAGE plpgsql AS 'BEGIN RAISE EXCEPTION ''damaged'' USING ERRCODE = ''XX001''; END'");
    try {
      await ask("CREATE TRIGGER refuses_change BEFORE UPDATE OR DELETE ON bpmn_platform.operate_process_instances FOR EACH ROW WHEN (OLD.process_instance_id = 'order-19'::bytea) EXECUTE FUNCTION bpmn_platform.refuses_change()");
      const { turn, reported, failures } = worker({ pause: async () => undefined });
      await turn();
      await hourLater();
      await turn();
      assert.deepEqual([await left(), await states("order-19"), failures], [["order-19"], [stays], []]);
      assert.deepEqual(reported.map(({ key, step, tries, cause }) => [Buffer.from(key, "hex").toString(), step, tries, cause.code]), [["order-19", "deciding", null, "XX001"]]);
    } finally {
      await ask("DROP FUNCTION bpmn_platform.refuses_change() CASCADE");
    }
    // The last turn rests for a minute, so the first of these two decides and the second clears only once that is over.
    for (let turns = 0; turns < 2; turns += 1) {
      await hourLater();
      await worker().turn();
    }
    assert.deepEqual(await left(), []);
  });

  test("the guide's statement after a loss counts deleted instances as settled, and one that left them out keeps nobody from coming back", async () => {
    const guide = await readFile(new URL("../../../../../docs/BACKUP-AND-RESTORE-GUIDE.md", import.meta.url), "utf8");
    const [, settlement] = /^## If records of instances are lost\n[^]*?```sql\n[^]*?```[^]*?```sql\n([^]*?)```/mu.exec(guide)!;
    await ended(2, "first", "second", "lost");
    await endedFor(0, "lost");
    await keep("days", 1);
    await set(true);
    await decide();
    assert.deepEqual(await states("first", "second"), [gone, gone]);
    for (const table of ["operate_process_instances", "work_processes", "confirmed_process_instances"]) await unchecked(`DELETE FROM bpmn_platform.${table} WHERE process_instance_id = 'lost'::bytea`);
    assert.deepEqual(await lost(), { work: 1, operate: 1 });
    await runtime.query({ text: settlement! });
    assert.deepEqual(await lost(), { work: 0, operate: 0 });
    await hourLater();
    const { turn, reported, failures } = worker();
    await turn();
    assert.deepEqual([await left(), await lost()], [[], { work: 0, operate: 0 }], "nor is anybody told as lost once the data is cleared");

    await ended(2, "third", "fourth");
    await keep("days", 1);
    await decide();
    for (const control of ["operate_incident_snapshot_control", "work_snapshot_control"]) await ask(`UPDATE bpmn_platform.${control} SET settled_losses = 1`);
    await set(false);
    await hourLater();
    await turn();
    assert.deepEqual([await states("third", "fourth"), reported, failures], [[stays, stays], [], []]);
  });

  test("a connection that is cut in the middle sets nobody aside, and the next turn goes on", async () => {
    await many(20);
    await decide();
    await hourLater();
    let isCut = false;
    const { turn, reported, failures } = worker({ steps: { ...ownSteps, clear: async (session, options) => {
      const cleared = await clearDeletions(session, options);
      if (!isCut) {
        isCut = true;
        await session.query({ text: "SELECT pg_terminate_backend(pg_backend_pid())" });
      }
      return cleared;
    } } });
    assert.deepEqual(await turn(), { ...none, claimed: 1, retried: 1 });
    assert.deepEqual([reported.length, failures.length, (await left()).length, await ask("SELECT 1 FROM bpmn_platform.operate_history_deletion_held_back")], [0, 1, 20, []]);
    await rested();
    await turn();
    assert.deepEqual(await left(), []);
  });

  test("of two Workers only one clears at a time, and nothing goes twice", async () => {
    await many(120);
    for (let decisions = 0; decisions < 3; decisions += 1) await decide();
    await hourLater();
    let [inside, most, rows] = [0, 0, 0];
    const steps: Options["steps"] = { ...ownSteps, clear: async (session, options) => {
      inside += 1;
      most = Math.max(most, inside);
      try {
        const cleared = await clearDeletions(session, options);
        rows += cleared.cleared;
        await session.query({ text: "SELECT pg_sleep(0.1)" });
        return cleared;
      } finally {
        inside -= 1;
      }
    } };
    const two = [worker({ steps }), worker({ steps })];
    for (let rounds = 0; rounds < 20 && (await left()).length > 0; rounds += 1) {
      await Promise.all(two.map(async ({ turn }) => { await turn(); }));
      await rested();
    }
    assert.deepEqual([await left(), most, rows, two.flatMap(({ reported, failures }) => [...reported, ...failures])], [[], 1, 120, []]);
  });

  test("a Worker that looked for work before the turn of another ended keeps the pause which that one left", async () => {
    await many(20);
    await decide();
    await hourLater();
    const listed = await new PostgresqlOperateRecoveryCandidateSource(runtime).listCandidateKeys(OperatePostgresqlRecoveryFamily.InstanceDeletion, 10);
    assert.equal(listed.length, 1);
    await worker().turn();
    const rest = async () => await ask("SELECT rests_until_epoch_ms::text AS until FROM bpmn_platform.operate_history_deletion_rest");
    const before = await rest();
    let steps = 0;
    const count = async (): Promise<never> => { steps += 1; throw new Error("nobody is to delete anything now"); };
    const second = worker({ steps: { decide: count, clear: count, removeNotes: count, removeMessages: count, removeSignals: count } }, listed);
    assert.deepEqual(await second.turn(), { ...none, claimed: 1, completed: 1 });
    assert.deepEqual([steps, await rest(), second.failures], [0, before, []]);
  });

  test("of the instances that are partly cleared the one decided on first is the first, whatever PostgreSQL joins them with", async () => {
    await many(30);
    await decide();
    await hourLater();
    // The first ones of the order are those that were stored last, and ten each have the same time, as those of one decision have.
    await ask("UPDATE bpmn_platform.operate_process_instances SET clearing_began = true, deleted_at_epoch_ms = deleted_at_epoch_ms - ordinal / 10");
    const expected = (await ask("SELECT encode(process_instance_id, 'hex') AS key FROM bpmn_platform.operate_process_instances ORDER BY deleted_at_epoch_ms, process_instance_id")).map(({ key }) => key);
    for (const settings of ["", "SET LOCAL enable_nestloop = off; SET LOCAL enable_mergejoin = off", "SET LOCAL enable_hashjoin = off; SET LOCAL enable_mergejoin = off"]) {
      const picked = await runtime.transaction(async (session) => {
        if (settings !== "") await session.query({ text: settings });
        return await pickInstancesToClear(session, { inForce: { defaultDays: null }, limit: 50, only: null });
      });
      assert.deepEqual(picked.begun.map(({ key }) => key), expected, settings);
    }
  });

  test("an instance with very many rows goes in parts, holds up no other, and once begun goes on whatever the days say", async () => {
    await ended(2, "big", "order-0");
    await keep("days", 1);
    await set(true);
    await copyInstance(runtime, "order-0", 1, 10, 0, storedOfOne);
    for (const control of ["operate_incident_snapshot_control", "work_snapshot_control"]) await ask(`UPDATE bpmn_platform.${control} SET population_head = 12`);
    await unchecked("INSERT INTO bpmn_platform.operate_flow_node_occurrences (hosting_process_instance_id, start_revision, start_index, occurrence_json) SELECT 'big'::bytea, 1000000 + number, 1, '{\"step\":' || number || '}' FROM generate_series(1, 12000) AS number");
    assert.deepEqual(await decide(), { deleted: 12, heldBack: 0, disagreeing: [] });
    await hourLater();
    const first = await clear();
    assert.deepEqual([first.cleared, first.hasMore, first.rows <= 5_000, await left()], [11, true, true, ["big"]]);
    await set(false);
    assert.deepEqual([(await clear()).rows, await states("big")], [0, [gone]], "it waits and stays deleted while the deletion is off");
    await set(true);
    await keep("days", 90);
    let parts = 0;
    for (; parts < 20 && (await left()).length > 0; parts += 1) assert.ok((await clear()).rows <= 5_000);
    assert.ok(parts <= 14, String(parts));
    assert.deepEqual(await ask("SELECT 1 FROM bpmn_platform.operate_flow_node_occurrences LIMIT 1"), []);
  });

  test("a Message that reached the instance stays until Temporal has forgotten it, the instance waits for it, and one that reached nobody stays", async () => {
    await ended(2, "told");
    await keep("days", 1);
    await set(true);
    await decide();
    await hourLater();
    for (const [id, named] of [["reached", "told"], ["nobody", null]] as const) await ask(`
      INSERT INTO bpmn_platform.operate_sent_commands (kind, command_id, actor_id, sent_at_epoch_ms, asks_at_epoch_ms, content_sha256, engine_sha256, name, receivers, value_names_json, result_json, answered_at_epoch_ms, named_process_instance_id)
      VALUES ('message', $1, 'shop'::bytea, 1, 1, repeat('ab', 32), repeat('12', 32), 'paid'::bytea, 'waiting', '[]', '{"kind":"noReceiver"}', ${databaseNow}, $2)
    `, Buffer.from(id), named === null ? null : Buffer.from(named));
    const messages = async () => (await ask("SELECT convert_from(command_id, 'UTF8') AS id FROM bpmn_platform.operate_sent_commands ORDER BY command_id")).map(({ id }) => id);
    const asked = async () => Number((await ask(`SELECT (asks_at_epoch_ms - ${databaseNow})::text AS ms FROM bpmn_platform.operate_history_deletion_held_back`))[0]?.ms);
    const unheld = async () => {
      await again();
      await runtime.transaction(async (session) => { await askHeldBackAgain(session, 500); });
    };
    assert.deepEqual([(await clear(null)).heldBack, await states("told"), await messages()], [1, [`${gone} messageKept`], ["nobody", "reached"]]);
    assert.ok(await asked() <= 600_000, "nobody knows for how long");
    await unheld();
    assert.equal((await clear(hourMs)).heldBack, 1);
    assert.ok(Math.abs(await asked() - 2 * hourMs) < 60_000, "an hour after Temporal forgets it");
    await ask("UPDATE bpmn_platform.operate_sent_commands SET answered_at_epoch_ms = answered_at_epoch_ms - $1::bigint", 2 * hourMs + 60_000);
    await unheld();
    assert.equal((await clear(hourMs)).cleared, 1);
    assert.deepEqual([await left(), await messages()], [[], ["nobody"]]);
  });

  test("a server that hung until the data was cleared writes nothing of the instance when it goes on", async () => {
    const p = await ended(2, "late");
    await keep("days", 1);
    await set(true);
    await decide();
    await hourLater();
    assert.equal((await clear()).cleared, 1);
    const start = processPublication("late");
    assert.equal(await p.operate.recordConfirmed({ ...start, businessKey: "4711" }), 0);
    await p.operate.takeUp(start, true, true);
    await p.work.recordConfirmedProcessInstance(start);
    await new PostgresqlDefinitionTimerStartRepository(runtime).recordStartByHand({ reference: { processId: "Process", version: 1 }, processInstanceId: "late", actorId: "olga", atEpochMs: 1 });
    await assert.rejects(new PostgresqlMessageStartPublicationRepository(runtime).reserve({
      publicationId: "late", definition: { ...start.instance.definition, sourceOverlay: null, startCapabilities: { messageStarts: [], timerStarts: [] } },
      messageStart: { startEventId: "MessageStart", channel: { kind: "directMessage", messageId: "Ordered" } }, startedBy: "olga",
      identity: { processInstanceId: "late", commandId: "command", workflowId: "workflow" }, intent: { protocol: "message-start-v1", intentSha256: "1".repeat(64) },
    }));
    const { claim, release, completion } = reviewActions("late");
    assert.deepEqual([await p.work.claimTask(claim), await p.work.releaseTask(release), await p.work.reserveCompletion(completion)].map(({ kind }) => kind), ["notFound", "notFound", "notFound"]);
    for (const table of [
      "operate_process_instances", "operate_business_keys", "operate_taken_up_instances", "work_processes", "definition_starts_by_hand", "message_start_publications",
      "work_claims", "work_actions", "work_completions", "work_audit_outbox",
    ]) {
      assert.deepEqual(await ask(`SELECT 1 FROM bpmn_platform.${table}`), [], table);
    }
    assert.deepEqual(await lost(), { work: 0, operate: 0 });
  });

  test("an entry that came while it was decided keeps the data, and the instance stays deleted for everybody", async () => {
    await ended(2, "late", "other");
    await keep("days", 1);
    await set(true);
    await decide();
    await hourLater();
    await unchecked("INSERT INTO bpmn_platform.work_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id) VALUES (1, 'event'::bytea, 'act'::bytea, 'reserved', '{}', false, 'late'::bytea)");
    const first = await clear();
    assert.deepEqual([first.cleared, first.heldBack, await left(), await states("late")], [1, 1, ["late"], [`${gone} entryNotCopied`]]);
    await unchecked("UPDATE bpmn_platform.work_audit_outbox SET delivered = true");
    await again();
    await runtime.transaction(async (session) => { await askHeldBackAgain(session, 500); });
    assert.equal((await clear()).cleared, 1);
    assert.deepEqual(await ask("SELECT history, bit_count(deleted)::integer AS deleted FROM bpmn_platform.action_history_marks"), [{ history: "work", deleted: 1 }]);
  });

  test("an entry that is not copied yet stays with its instance, also where the clearing of that began", async () => {
    await ended(2, "late");
    await keep("days", 1);
    await set(true);
    await decide();
    await hourLater();
    for (const ordinal of [1, 2]) {
      await unchecked("INSERT INTO bpmn_platform.work_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id) VALUES ($1::bigint, $2, $2, 'reserved', '{}', $1::bigint = 1, 'late'::bytea)", ordinal, Buffer.from(`event-${String(ordinal)}`));
    }
    await ask("UPDATE bpmn_platform.operate_process_instances SET clearing_began = true");
    const entries = async () => (await ask("SELECT ordinal::integer AS ordinal FROM bpmn_platform.work_audit_outbox ORDER BY ordinal")).map(({ ordinal }) => ordinal);
    for (let rounds = 0; rounds < 2; rounds += 1) assert.deepEqual([(await clear()).cleared, await entries(), await left()], [0, [2], ["late"]], "the copy, which goes by the numbers, still finds it");
    await unchecked("UPDATE bpmn_platform.work_audit_outbox SET delivered = true");
    assert.deepEqual([(await clear()).cleared, await entries(), await left()], [1, [], []]);
    assert.deepEqual(await ask("SELECT history, bit_count(deleted)::integer AS deleted FROM bpmn_platform.action_history_marks"), [{ history: "work", deleted: 2 }]);
  });

  test("the Workers have something to do only while the deletion is in force or something is to come back, and a rest from before the clock was put back is none", async () => {
    const candidates = new PostgresqlOperateRecoveryCandidateSource(runtime);
    const isDue = async () => (await candidates.listCandidateKeys(OperatePostgresqlRecoveryFamily.InstanceDeletion, 10)).length === 1;
    const restFor = async (ms: number) => {
      await ask(`INSERT INTO bpmn_platform.operate_history_deletion_rest (rests_until_epoch_ms) VALUES (${databaseNow} + $1::bigint) ON CONFLICT (singleton) DO UPDATE SET rests_until_epoch_ms = excluded.rests_until_epoch_ms`, ms);
    };
    await ended(2, "one");
    await keep("days", 1);
    assert.equal(await isDue(), false, "never turned on");
    await set(true, null, -1);
    assert.equal(await isDue(), false, "its time has not come");
    await set(true);
    assert.equal(await isDue(), true);
    await restFor(30_000);
    assert.equal(await isDue(), false);
    await restFor(hourMs);
    assert.equal(await isDue(), true, "no rest is that long");
    await decide();
    await rested();
    await set(false);
    assert.equal(await isDue(), true, "one is to come back");
    await clear();
    assert.deepEqual([await states("one"), await isDue()], [[stays], false]);
  });

  /** The most rows that one step of a plan looked at in a table or an index of one. */
  const mostRows = (node: PlanNode): number => Math.max(node["Relation Name"] === undefined && node["Index Name"] === undefined ? 0 : rowsSeen(node), ...(node.Plans ?? []).map(mostRows));

  // So many that going through a table costs PostgreSQL more than looking fifty keys up. With 5,000 rows, on 108 pages, it does not, and a statement that
  // goes through them tells nothing of a large table.
  for (const [name, isOn] of [["cleared", true], ["brought back", false]] as const) test(`fifty instances are ${name} without going through the others, whatever PostgreSQL knows of the tables`, async (context) => {
    await many(30_000);
    await set(isOn);
    await ask(`UPDATE bpmn_platform.operate_process_instances SET observation = 'deleted', deleted_at_epoch_ms = CASE WHEN ordinal % 2 = 0 THEN 1 ELSE ${databaseNow} END WHERE process_instance_id <> 'order-0'::bytea`);
    await ask("UPDATE bpmn_platform.work_processes SET observation = 'deleted' WHERE process_instance_id <> 'order-0'::bytea");
    await ask("UPDATE bpmn_platform.confirmed_process_instances SET state = 'deleted', deleted_at_epoch_ms = 1, deleted_after_days = 1 WHERE process_instance_id <> 'order-0'::bytea");
    for (const control of ["operate_incident_snapshot_control", "work_snapshot_control"]) await ask(`UPDATE bpmn_platform.${control} SET settled_losses = 29999`);
    for (const table of storedOfOne) await ask(`VACUUM (ANALYZE) bpmn_platform.${table}`);
    for (const [setting, statement] of Object.entries(planSettings(storedOfOne))) {
      let [index, all] = [0, 0];
      await assert.rejects(runtime.transaction(async (session) => {
        await session.query({ text: statement });
        const explaining = { query: async (query: PostgresqlQuery) => {
          await session.query({ text: "SAVEPOINT explained" });
          const { rows: [row] } = await session.query({ text: `EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) ${query.text}`, values: query.values ?? [] });
          await session.query({ text: "ROLLBACK TO SAVEPOINT explained" });
          const [{ Plan: plan }] = (row as { "QUERY PLAN": [Explained] })["QUERY PLAN"];
          const rows = mostRows(plan);
          index += 1;
          all += rows;
          assert.ok(rows <= 1_500, `statement ${String(index)}, ${setting}: ${String(rows)} rows\n${query.text}\n${JSON.stringify(plan)}`);
          return await session.query(query);
        } } as unknown as PostgresqlSession;
        const { cleared, cameBack } = await clearDeletions(explaining, { only: null, onPicked: () => undefined, retentionMs: dayMs });
        assert.deepEqual([cleared, cameBack], isOn ? [50, 0] : [0, 50]);
        throw new Error("only looked at");
      }), /only looked at/u);
      context.diagnostic(`${setting}: ${String(index)} statements, ${String(all)} rows`);
    }
  });
}
