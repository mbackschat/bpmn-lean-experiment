/** The steps no Worker has taken as a stored generation holds them, one that was stored before they were asked for included. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { PostgresqlIncidentSnapshotReader, PostgresqlIncidentSnapshotStoredValueError } from "@bpmn-lean/platform-operate";

import { processPublication } from "./support/process-instance-repository-contract.ts";

const { IncidentSnapshotObservationKind, applyPreparedIncidentSnapshot } = await import(new URL("../dist/postgresql-incident-snapshot-storage.js", import.meta.url).href) as
  typeof import("../src/postgresql-incident-snapshot-storage.ts");

const reported: unknown[] = [];
const { instance } = processPublication("order-1");
const columns = {
  ordinal: 1,
  process_instance_id: Buffer.from(instance.processInstanceId),
  process_id: Buffer.from(instance.definition.processId),
  definition_version: 1,
  source_sha256: instance.definition.source.sha256,
  public_identity_json: JSON.stringify(instance),
  process_locator: Buffer.from("locator"),
  observation: "active",
};
/** One open instance without an incident, read at 999 ms of the epoch. */
const row = {
  ...columns,
  ...Object.fromEntries(Object.entries(columns).map(([name, value]) => [`expected_${name}`, value])),
  sound: true, audit_head: 0, now_epoch_ms: 1_000, population_head: 1, served_generation: 1, incident_count: 0, completed_at: new Date(999),
  target_population_head: 1, registration_count: 1, lost_records: 0, lost_task_records: 0, open_item_count: 1, not_read_yet_count: 0, not_read_yet: false,
  observed_after_at: new Date(999), last_reading_at: new Date(999), item_state: "succeeded", told_population_ordinal: 1, current_population_ordinal: 1,
  item_observed_at: new Date(999), item_process_instance_id: columns.process_instance_id, unsupported_incidents_json: "[]", held_steps_json: "[]",
  unread_cause: null, unread_since_at: null, incident_json: null,
};
const read = async (over: object) => (await new PostgresqlIncidentSnapshotReader({
  runtime: { query: async () => ({ rows: [{ ...row, ...over }] }) } as never,
  maxAgeMs: 1_000, shownEntries: 10, maxIncidentsPerProcess: 10, reportUnread: (failure) => { reported.push(failure); },
}).read()).value;

const untaken = { handler: null, reason: "nextAttemptNotTaken", steps: 2, since: "2026-12-28T00:00:00.000Z", elements: [{ elementId: "Sum", calledProcessId: "Totals" }], among: false };

test("a stored reading is told, and none is told where every step was known to be taken", async () => {
  assert.deepEqual(await read({ untaken_steps_json: JSON.stringify({ known: true, untaken: [] }) }), { incidents: [] });
  const { untakenSteps } = await read({ untaken_steps_json: JSON.stringify({ known: false, untaken: [untaken] }) });
  assert.deepEqual([untakenSteps?.handlers.map(({ handler, steps, example }) => [handler, steps, example.processInstanceId]), untakenSteps?.unknownInstances],
    [[[null, 2, "order-1"]], 1]);
});

test("an instance stored before the migration has no reading, which is told as not known and not as none", async () => {
  assert.deepEqual(await read({ untaken_steps_json: null }), { incidents: [], untakenSteps: { handlers: [], moreHandlers: 0, unknownInstances: 1 } });
});

test("a stored reading that is not the canonical text of one leaves its instance unread and is reported, as is one of an unread instance", async () => {
  for (const over of [
    { untaken_steps_json: "{}" },
    { untaken_steps_json: '{ "known": true, "untaken": [] }' },
    { untaken_steps_json: '{"known":true,"untaken":[]}', item_state: "unread", unread_cause: "unanswered", unread_since_at: new Date(500), item_observed_at: null },
  ]) {
    reported.length = 0;
    const { incidents, unread } = await read(over);
    assert.deepEqual([incidents, unread?.causes.map(({ cause }) => cause), unread?.instances?.map(({ hostingInstance }) => hostingInstance.processInstanceId)], [[], ["unreadable"], ["order-1"]]);
    assert.equal(reported.length, 1);
  }
});

test("exactly an observed instance is stored with a reading, so that a forgotten one never passes for not known", async () => {
  const registration = { ordinal: 1, instance, locator: "locator", observation: "active" } as const;
  const { Observed, Closed, Unreadable } = IncidentSnapshotObservationKind;
  const reading = { known: true, untaken: [] } as const;
  for (const [kind, untakenSteps, fits] of [
    [Observed, reading, true], [Observed, null, false], [Closed, null, true], [Closed, reading, false], [Unreadable, null, true], [Unreadable, reading, false],
  ] as const) {
    const answers: object[] = [
      { present_generation: 1 },
      { state: "completed" },
      { ...Object.fromEntries(Object.entries(columns).map(([name, value]) => [`expected_${name}`, value])),
        item_process_instance_id: columns.process_instance_id, item_state: "unread", item_observed_at: null },
      { ...columns, population_ordinal: 1 },
    ];
    const session = { query: async () => ({ rows: [answers.shift() ?? {}], rowCount: 1 }) } as never;
    const stored = applyPreparedIncidentSnapshot(session,
      { generation: 1, populationOrdinal: 1, expectedRegistration: registration, currentRegistration: registration, actionHeads: { work: 0, operate: 0 } },
      kind, { incidents: [], unsupportedIncidents: [], heldSteps: [], untakenSteps }, 10, true);
    if (fits) await stored;
    else await assert.rejects(stored, PostgresqlIncidentSnapshotStoredValueError, kind);
  }
});
