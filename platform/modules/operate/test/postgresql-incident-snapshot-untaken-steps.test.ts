/** The steps no Worker has taken as a stored reading holds them. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { DiagnosedFailure } from "@bpmn-lean/platform-contracts";
import { PostgresqlIncidentSnapshotReader } from "@bpmn-lean/platform-operate";

import { processPublication } from "./support/process-instance-repository-contract.ts";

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
  ...columns, now_epoch_ms: 1_000, has_begun: true, last_answer_at_epoch_ms: 999, deleted_readings: 0, work_action_head: 0, operate_action_head: 0,
  population_head: 1, registration_count: 1, lost_records: 0, lost_task_records: 0, population_ordinal: 1, read_at_epoch_ms: 999, unanswered_since_epoch_ms: null, fresh_at_epoch_ms: 999,
  later_actions: null, unsupported_incidents_json: "[]", held_steps_json: "[]", waiting_steps_json: null, unread_cause: null, unread_since_epoch_ms: null, incident_json: null,
};
const read = async (over: object) => (await new PostgresqlIncidentSnapshotReader({
  runtime: { query: async () => ({ rows: [{ ...row, ...over }] }) } as never,
  maxAgeMs: 1_000, shownEntries: 10, maxIncidentsPerProcess: 10, reportUnread: (failure) => { reported.push(failure); },
}).read()).value;

const untaken = { handler: null, reason: "nextAttemptNotTaken", steps: 2, since: "2026-12-28T00:00:00.000Z", elements: [{ elementId: "Sum", calledProcessId: "Totals" }], among: false };

test("a stored reading is told, and none is told where every step was known to be taken", async () => {
  assert.deepEqual(await read({ untaken_steps_json: JSON.stringify({ known: true, untaken: [] }) }), { incidents: [], everyInstanceAskedSinceEpochMs: 999 });
  const { untakenSteps } = await read({ untaken_steps_json: JSON.stringify({ known: false, untaken: [untaken] }) });
  const unanswered = { ...untaken, handler: { protocol: "urn:p", operation: "ship" }, reason: "unanswered" };
  const silent = await read({ untaken_steps_json: JSON.stringify({ known: true, untaken: [unanswered] }) });
  assert.deepEqual(silent.untakenSteps?.handlers.map(({ handler, reason, since }) => ({ handler, reason, since })), [{ handler: unanswered.handler, reason: "unanswered", since: untaken.since }]);
  assert.deepEqual([untakenSteps?.handlers.map(({ handler, steps, example }) => [handler, steps, example.processInstanceId]), untakenSteps?.unknownInstances],
    [[[null, 2, "order-1"]], 1]);
});

test("a stored reading of untaken steps that is damaged or missing leaves them not known, and nothing else of its instance", async () => {
  for (const over of [
    { untaken_steps_json: "{}" },
    { untaken_steps_json: null },
    { untaken_steps_json: '{ "known": true, "untaken": [] }' },
  ]) {
    reported.length = 0;
    const { untakenSteps, unread } = await read(over);
    assert.deepEqual([untakenSteps?.unknownInstances, unread], [1, undefined]);
    assert.deepEqual(reported.map((failure) => (failure as DiagnosedFailure).diagnosis), [FailureDiagnosis.StepNoticesUnreadable]);
  }
});
