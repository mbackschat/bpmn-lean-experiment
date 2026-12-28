/** That a list notices every instance it leaves out: the closed ones by their number, an open one by its registration. */
import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import type { SQLInputValue } from "node:sqlite";
import { test } from "node:test";

import {
  PostgresqlIncidentSnapshotGeneration,
  PostgresqlIncidentSnapshotReader,
  PostgresqlIncidentSnapshotStoredValueError,
  IncidentSnapshotUnavailableError,
} from "@bpmn-lean/platform-operate";

const { recordUnansweredIncidentSnapshotItem } = await import(new URL("../dist/postgresql-incident-snapshot-generation.js", import.meta.url).href) as
  typeof import("../src/postgresql-incident-snapshot-generation.ts");

/** One step of a generation over the ordinals 2 to 4, whose statement says that it reached `through`. */
async function step(answer: Readonly<{ through: string; inserted_count: string; closed_count: string }>) {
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

test("a step counts the closed instances it passed over, and fails when an ordinal is neither written nor passed over", async () => {
  assert.deepEqual(await step({ through: "4", inserted_count: "1", closed_count: "2" }), [[2, 4, 2, 1]]);
  assert.deepEqual(await step({ through: "3", inserted_count: "2", closed_count: "0" }), [[2, 3, 0, 1]]);
  for (const [through, inserted_count, closed_count] of [["4", "1", "1"], ["4", "2", "2"], ["1", "0", "0"]] as const) {
    await assert.rejects(step({ through, inserted_count, closed_count }), PostgresqlIncidentSnapshotStoredValueError);
  }
});

test("a list is told only when its rows and the closed instances cover every registration, and every open one has a row", async () => {
  // Three instances: one was closed when the generation came to it, the two others have rows and ended since.
  const row = {
    valid: true, now_epoch_ms: 1_000, population_head: 3, completed_generation: 1, generation_state: "completed", target_population_head: 3,
    materialized_through: 3, succeeded_count: 3, closed_count: 1, item_count: 2, actual_settled_count: 2, registration_count: 3,
    uncovered_count: 0, open_item_count: 0, not_read_yet_count: 0, not_read_yet: null, closed_content_count: 0, incident_count: 0, actual_observed_after_at: new Date(999),
    item_population_ordinal: null,
  };
  const read = async (over: object) => (await new PostgresqlIncidentSnapshotReader({
    runtime: { query: async () => ({ rows: [{ ...row, ...over }] }) } as never,
    maxAgeMs: 1_000, maxProcesses: 10, maxIncidents: 10, maxIncidentsPerProcess: 10,
  }).read()).value;
  assert.deepEqual(await read({}), { incidents: [] });
  for (const over of [
    { closed_count: 0 }, { closed_count: 2 }, { item_count: 1 }, { actual_settled_count: 1 }, { registration_count: 2 }, { uncovered_count: 1 },
  ]) await assert.rejects(read(over), IncidentSnapshotUnavailableError, JSON.stringify(over));
});

/** Registrations that came after the list, which covers the first `through`, as the statement delivers them. */
function newcomers(through: number, ...ordinals: readonly number[]) {
  return ordinals.map((ordinal) => ({
    valid: true, now_epoch_ms: 1_000, population_head: through + 2, completed_generation: 1, completed_at: new Date(700), generation_state: "completed", target_population_head: through,
    materialized_through: through, succeeded_count: through, closed_count: through, item_count: 0, actual_settled_count: 0, registration_count: through + 2,
    uncovered_count: 0, open_item_count: 0, not_read_yet_count: ordinals.length, closed_content_count: 0, incident_count: 0,
    actual_observed_after_at: null as Date | null, item_population_ordinal: null as number | null, item_state: null, not_read_yet: true as boolean | null,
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
    runtime: { query: async () => ({ rows }) } as never, maxAgeMs: 1_000, maxProcesses: 10, maxIncidents: 10, maxIncidentsPerProcess: 10,
  }).read();
  for (const [observed, from] of [[new Date(900), 900], [null, 700]] as const) {
    const { value, freshness } = await read(newcomers(3, 4, 5).map((row) => ({ ...row, actual_observed_after_at: observed })));
    assert.deepEqual(value.unread?.instances, [4, 5].map((ordinal) => ({ hostingInstance: instance(`new-${String(ordinal)}`), cause: "notReadYet", sinceEpochMs: from })));
    assert.equal(freshness?.observedAfterEpochMs, from);
  }
  // Of the two that came one has ended by now, or both have.
  assert.equal(((await read(newcomers(3, 5))).value.unread?.instances)?.length, 1);
  const [row] = newcomers(3, 4);
  const ended = { ...row, not_read_yet_count: 0, not_read_yet: null, current_population_ordinal: null };
  assert.deepEqual((await read([ended])).value, { incidents: [] });

  for (const [damage, over] of [
    ["the list covers more than was registered", { population_head: 2, registration_count: 2 }], ["a registration is missing", { registration_count: 4 }],
    ["one of the list has no item", { uncovered_count: 1 }], ["one is counted and not told", { not_read_yet_count: 2 }],
    ["one that the list covers", { current_population_ordinal: 3 }], ["one with an item", { item_state: "succeeded" }], ["one that ended", { observation: "closed" }],
  ] as const) await assert.rejects(read([{ ...row, ...over }]), IncidentSnapshotUnavailableError, damage);
});

test("an instance's silence is noted in the generation being built, or else in the complete one, and in no other", async () => {
  for (const [building, complete, asked, noted] of [[null, 2, 2, [2]], [3, 2, 3, [3]], [3, 2, 2, []], [null, 3, 2, []]] as const) {
    // SQLite runs the module's own statement, which needs a clock and no type names there.
    const database = new DatabaseSync(":memory:");
    database.function("clock_timestamp", () => 1);
    database.exec(`
      ATTACH ':memory:' AS bpmn_platform;
      CREATE TABLE bpmn_platform.operate_incident_snapshot_control (singleton INTEGER, building_generation INTEGER, completed_generation INTEGER);
      CREATE TABLE bpmn_platform.operate_incident_snapshot_generation_items (
        generation INTEGER, population_ordinal INTEGER, state TEXT, observed_at INTEGER, unread_cause TEXT, unread_since_at INTEGER
      );
      INSERT INTO bpmn_platform.operate_incident_snapshot_control VALUES (1, ${String(building)}, ${String(complete)});
      INSERT INTO bpmn_platform.operate_incident_snapshot_generation_items VALUES (2, 1, 'pending', NULL, NULL, NULL), (3, 1, 'pending', NULL, NULL, NULL);
    `);
    const session = {
      query: async ({ text, values }: { text: string; values: readonly SQLInputValue[] }) => {
        database.prepare(text.replaceAll("::text", "")).run(Object.fromEntries(values.map((value, index) => [`$${String(index + 1)}`, value])));
      },
    };
    await recordUnansweredIncidentSnapshotItem(session as never, asked, 1, "unanswered");
    const marked = database.prepare("SELECT generation FROM bpmn_platform.operate_incident_snapshot_generation_items WHERE unread_cause = 'unanswered' AND unread_since_at = 1").all();
    assert.deepEqual(marked.map(({ generation }) => generation), noted, JSON.stringify([building, complete, asked]));
    database.close();
  }
});
