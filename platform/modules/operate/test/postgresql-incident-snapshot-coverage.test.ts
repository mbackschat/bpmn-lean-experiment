/** That a list tells every instance it lacks: an open one by its registration, and those without one by their number. */
import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import type { SQLInputValue } from "node:sqlite";
import { test } from "node:test";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import {
  PostgresqlIncidentSnapshotGeneration,
  PostgresqlIncidentSnapshotReader,
  PostgresqlIncidentSnapshotStoredValueError,
  IncidentSnapshotUnavailableError,
} from "@bpmn-lean/platform-operate";

const reported: unknown[] = [];

const { recordUnansweredIncidentSnapshotItem } = await import(new URL("../dist/postgresql-incident-snapshot-generation.js", import.meta.url).href) as
  typeof import("../src/postgresql-incident-snapshot-generation.ts");

/** One step of a generation over the ordinals 2 to 4, whose statement says that it reached `through`. */
async function step(answer: Readonly<{ through: string; inserted_count: string }>) {
  const written: (readonly unknown[] | undefined)[] = [];
  const answers = [
    { population_head: "4", next_generation: "3", building_generation: "2", completed_generation: "1" },
    {},
    { state: "building", target_population_head: "4", materialized_through: "1" },
    answer,
  ];
  const session = {
    query: async ({ text, values }: { text: string; values?: readonly unknown[] }) => {
      if (text.includes("closed_count = closed_count +")) {
        written.push(values);
        return { rows: [], rowCount: 1 };
      }
      const row = answers.shift();
      if (row !== undefined) return { rows: [row], rowCount: 1 };
      return text.includes("target_population_head, materialized_through, succeeded_count")
        ? { rows: [{ state: "building", target_population_head: "4", materialized_through: "4", succeeded_count: "3" }], rowCount: 1 }
        : { rows: [], rowCount: 0 };
    },
  };
  const runtime = { transaction: async (run: (over: typeof session) => Promise<unknown>) => await run(session) } as never;
  await new PostgresqlIncidentSnapshotGeneration(runtime).listCandidateKeys(10, 1_000);
  return written;
}

test("a step counts the ordinals it passed over, closed or lost, and fails when it wrote more than there are", async () => {
  assert.deepEqual(await step({ through: "4", inserted_count: "1" }), [[2, 4, 2, 1]]);
  assert.deepEqual(await step({ through: "3", inserted_count: "2" }), [[2, 3, 0, 1]]);
  assert.deepEqual(await step({ through: "4", inserted_count: "0" }), [[2, 4, 3, 1]]);
  for (const [through, inserted_count] of [["4", "4"], ["1", "0"]] as const) {
    await assert.rejects(step({ through, inserted_count }), PostgresqlIncidentSnapshotStoredValueError);
  }
});

test("a list says how many registrations are lost, and is told only when its own rows are there", async () => {
  // Three instances that ended.
  const row = {
    sound: true, audit_head: 0, now_epoch_ms: 1_000, population_head: 3, served_generation: 1, target_population_head: 3, completed_at: new Date(999), registration_count: 3, lost_records: 0, lost_task_records: 0,
    open_item_count: 0, not_read_yet_count: 0, not_read_yet: null, incident_count: 0, observed_after_at: new Date(999), last_reading_at: new Date(999),
    told_population_ordinal: null, incident_json: null,
  };
  const read = async (over: object) => (await new PostgresqlIncidentSnapshotReader({
    runtime: { query: async () => ({ rows: [{ ...row, ...over }] }) } as never,
    maxAgeMs: 1_000, shownEntries: 10, maxIncidentsPerProcess: 10, reportUnread: (failure) => { reported.push(failure); },
  }).read()).value;
  assert.deepEqual(await read({}), { incidents: [] });
  reported.length = 0;
  assert.deepEqual(await read({ registration_count: 1, lost_records: 2 }), { incidents: [], lostRecords: 2 });
  assert.deepEqual(reported.map((failure) => (failure as DiagnosedFailure).diagnosis), [FailureDiagnosis.RecordsLost]);
  reported.length = 0;
  assert.deepEqual(await read({ registration_count: 1 }), { incidents: [] }, "somebody has dealt with the loss");
  assert.deepEqual(await read({ lost_task_records: 1 }), { incidents: [], lostTaskRecords: 1 }, "the list of the tasks lacks one");
  assert.equal(reported.length, 0, "whoever reads that list reports it");
  for (const over of [
    { sound: false }, { sound: null }, { registration_count: 4 }, { open_item_count: 1 }, { incident_count: 1 },
  ]) await assert.rejects(read(over), IncidentSnapshotUnavailableError, JSON.stringify(over));
});

/** Registrations that came after the list, which covers the first `through`, as the statement delivers them. */
function newcomers(through: number, ...ordinals: readonly number[]) {
  return ordinals.map((ordinal) => ({
    sound: true, audit_head: 0, now_epoch_ms: 1_000, population_head: through + 2, served_generation: 1, completed_at: new Date(700), target_population_head: through, registration_count: through + 2, lost_records: 0, lost_task_records: 0,
    open_item_count: 0, not_read_yet_count: ordinals.length, incident_count: 0, incident_json: null,
    observed_after_at: null as Date | null, last_reading_at: null, told_population_ordinal: ordinal as number | null, item_state: null, not_read_yet: true as boolean | null,
    ordinal, process_instance_id: Buffer.from(`new-${String(ordinal)}`), process_id: Buffer.from("Order"), definition_version: 1, source_sha256: "a".repeat(64),
    public_identity_json: JSON.stringify(instance(`new-${String(ordinal)}`)), process_locator: Buffer.from("private"), observation: "active", current_population_ordinal: ordinal,
  }));
}

function instance(processInstanceId: string) {
  return { processInstanceId, definition: {
    processId: "Order", version: 1,
    source: { kind: "bpmnSource", id: "order.bpmn", sha256: "a".repeat(64), byteLength: 7, declaredEncoding: null, decodedAs: "UTF-8" },
    semanticProfile: "profile-1", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
  } };
}

test("an instance registered after the list was read is told as not read yet, and the list keeps the time it is from", async () => {
  const read = async (rows: readonly object[]) => await new PostgresqlIncidentSnapshotReader({
    runtime: { query: async () => ({ rows }) } as never, maxAgeMs: 1_000, shownEntries: 10, maxIncidentsPerProcess: 10, reportUnread: (failure) => { reported.push(failure); },
  }).read();
  for (const [observed, from] of [[new Date(900), 900], [null, 700]] as const) {
    const { value, freshness } = await read(newcomers(3, 4, 5).map((row) => ({ ...row, observed_after_at: observed })));
    assert.deepEqual(value.unread, { causes: [{ cause: "notReadYet", processInstances: 2, sinceEpochMs: from }] });
    assert.equal(freshness?.observedAfterEpochMs, from);
  }
  // Of the two that came one has ended by now, or both have.
  assert.equal((await read(newcomers(3, 5))).value.unread?.causes[0].processInstances, 1);
  const [row] = newcomers(3, 4);
  const ended = { ...row, not_read_yet_count: 0, not_read_yet: null, told_population_ordinal: null };
  assert.deepEqual((await read([ended])).value, { incidents: [] });

  for (const [damage, over] of [
    ["one too many is registered", { registration_count: 6 }], ["one is counted and not told", { not_read_yet_count: 2 }],
  ] as const) await assert.rejects(read([{ ...row, ...over }]), IncidentSnapshotUnavailableError, damage);
  for (const [damage, over] of [
    ["one that the list covers", { current_population_ordinal: 3 }], ["one with an item", { item_state: "succeeded" }], ["one that ended", { observation: "closed" }],
  ] as const) {
    const { value } = await read([{ ...row, ...over }, newcomers(3, 5)[0]!].map((each) => ({ ...each, not_read_yet_count: 2 })));
    assert.deepEqual(value.unread?.causes.map(({ cause, processInstances }) => [cause, processInstances]), [["notReadYet", 1], ["unreadable", 1]], damage);
  }
});

test("an instance's silence is noted in the generation being built, or else in the complete one, and in no other", async () => {
  for (const [building, complete, asked, noted] of [[null, 2, 2, [2]], [3, 2, 3, [3]], [3, 2, 2, []], [null, 3, 2, []]] as const) {
    const rows = await afterAnswer({ building, complete, asked, answer: "unanswered", before: [null, null], observed: null });
    assert.deepEqual(rows.filter(({ cause, since }) => cause === "unanswered" && since === 1).map(({ generation }) => generation), noted, JSON.stringify([building, complete, asked]));
  }
});

test("an instance's silence replaces the mark of a failed attempt and nothing that the engine told", async () => {
  for (const [name, before, observed, answer, told] of [
    ["a failed attempt of this round", [null, "unreadable"], null, "unanswered", "unanswered"],
    ["a failed attempt of the round before", ["unreadable", "unreadable"], null, "unanswered", "unanswered"],
    ["an unreadable answer of the round before", ["unreadable", "unreadable"], 1, "unanswered", "unreadable"],
    ["an engine that does not know it", [null, "unknown"], null, "unanswered", "unknown"],
    ["an earlier silence", [null, "unanswered"], null, "unknown", "unknown"],
  ] as const) {
    const rows = await afterAnswer({ building: 3, complete: 2, asked: 3, answer, before, observed });
    assert.equal(rows.find(({ generation }) => generation === 3)?.cause, told, name);
  }
});

/** The marks of one instance in the generations 2 and 3 after `answer`, where `before` are the earlier ones and `observed` is when 2 had its answer. */
async function afterAnswer({ building, complete, asked, answer, before, observed }: Readonly<{
  building: number | null; complete: number; asked: number; answer: "unanswered" | "unknown";
  before: readonly [string | null, string | null]; observed: number | null;
}>): Promise<readonly Readonly<{ generation: number; cause: string | null; since: number | null }>[]> {
  // SQLite runs the module's own statement, which needs a clock and no type names there.
  const database = new DatabaseSync(":memory:");
  try {
    database.function("clock_timestamp", () => 1);
    database.exec(`
      ATTACH ':memory:' AS bpmn_platform;
      CREATE TABLE bpmn_platform.operate_incident_snapshot_control (singleton INTEGER, building_generation INTEGER, completed_generation INTEGER);
      CREATE TABLE bpmn_platform.operate_incident_snapshot_generation_items (
        generation INTEGER, population_ordinal INTEGER, state TEXT, observed_at INTEGER, unread_cause TEXT, unread_since_at INTEGER
      );
      INSERT INTO bpmn_platform.operate_incident_snapshot_control VALUES (1, ${String(building)}, ${String(complete)});
    `);
    const insert = database.prepare("INSERT INTO bpmn_platform.operate_incident_snapshot_generation_items VALUES (?, 1, 'pending', ?, ?, ?)");
    for (const [index, cause] of before.entries()) insert.run(index + 2, index === 0 ? observed : null, cause, cause === null ? null : 0);
    const session = {
      query: async ({ text, values }: { text: string; values: readonly SQLInputValue[] }) => {
        database.prepare(text.replaceAll("::text", "")).run(Object.fromEntries(values.map((value, index) => [`$${String(index + 1)}`, value])));
      },
    };
    await recordUnansweredIncidentSnapshotItem(session as never, asked, 1, answer);
    return database.prepare("SELECT generation, unread_cause AS cause, unread_since_at AS since FROM bpmn_platform.operate_incident_snapshot_generation_items ORDER BY generation").all() as never;
  } finally {
    database.close();
  }
}
