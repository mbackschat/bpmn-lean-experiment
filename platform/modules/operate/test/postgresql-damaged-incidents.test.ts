/** The stored incidents of an instance, damaged in every way: they leave that instance unread and nobody without a list. A mistake in the program does the same and is not told as damage. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { DiagnosedFailure } from "@bpmn-lean/platform-contracts";
import { PostgresqlIncidentSnapshotReader } from "@bpmn-lean/platform-operate";

import { damagedJson } from "../../../contracts/test/support/damaged-json.ts";
import { mistake } from "../../../contracts/test/support/mistaken-decoder.ts";
import { incidentBinding } from "./support/incident-action-repository-contract.ts";
import { processPublication } from "./support/process-instance-repository-contract.ts";

const { incident: { id: { effectId: otherEffect }, kind, effect: { descriptor } } } = incidentBinding("retry");
const effectId = { ...otherEffect, processInstanceId: "one" };
const incidentId = { effectId, generation: 1 };
const occurrence = { processInstanceId: "one", elementId: "Ship", activation: 1 };
const calledProcess = { processId: "Check", version: 3, sourceSha256: "c".repeat(64) };
const since = "2026-12-28T00:00:00.000Z";
const identity = (id: string) => {
  const { instance } = processPublication(id);
  return {
    process_instance_id: Buffer.from(id), process_id: Buffer.from(instance.definition.processId), definition_version: 1, source_sha256: instance.definition.source.sha256,
    public_identity_json: JSON.stringify(instance), process_locator: Buffer.from("locator"), observation: "active",
  };
};
const row = {
  now_epoch_ms: 1_000, has_begun: true, last_answer_at_epoch_ms: 999, deleted_readings: 0, work_action_head: 0, operate_action_head: 0, population_head: 2, registration_count: 2, lost_records: 0, lost_task_records: 0,
  ordinal: 1, population_ordinal: 1, read_at_epoch_ms: 999, unanswered_since_epoch_ms: null, fresh_at_epoch_ms: 999, unread_cause: null, unread_since_epoch_ms: null, later_actions: null,
  ...identity("one"),
  incident_process_instance_id: Buffer.from("one"), incident_element_id: Buffer.from(effectId.elementId), incident_activation: 1, incident_generation: 1,
  incident_json: JSON.stringify({
    hostingInstance: processPublication("one").instance, incident: { kind, id: incidentId, effect: { id: effectId, descriptor, withheldInputs: 0 }, calledProcess }, availableInteractions: [{ kind: "retryIncident", incidentId }],
  }),
  unsupported_incidents_json: JSON.stringify([{ processInstanceId: "one", elementId: "Other", reason: "job" }]),
  held_steps_json: JSON.stringify([1, 2].map((number) => ({ id: { life: "life", number, occurrence }, heldAt: since, reason: "answerRefused", received: "answer" }))),
  // Only a named handler can be `unanswered`, so this step is damaged where its handler is `null`, and the Script is not.
  untaken_steps_json: JSON.stringify({ known: true, untaken: [
    { handler: null, reason: "nextAttemptNotTaken", steps: 1, since, elements: [{ elementId: "Sum", calledProcessId: "Totals" }], among: false },
    { handler: { protocol: "urn:p", operation: "ship" }, reason: "unanswered", steps: 1, since, elements: [{ elementId: "Ship", calledProcessId: null }], among: false },
  ] }),
  waiting_steps_json: JSON.stringify({ steps: [{ occurrence, dueAt: since, cause: "calls" }], moreSteps: 0, awaitedCalls: [occurrence], moreAwaitedCalls: 0 }),
};
const beside = { ...row, ...identity("two"), ordinal: 2, population_ordinal: 2, incident_json: null, unsupported_incidents_json: "[]", held_steps_json: "[]", untaken_steps_json: '{"known":true,"untaken":[]}', waiting_steps_json: null };

async function read(damaged: object) {
  const reported: DiagnosedFailure[] = [];
  const reader = new PostgresqlIncidentSnapshotReader({
    runtime: { query: async () => ({ rows: [damaged, beside] }) } as never, maxAgeMs: 60_000, maxIncidentsPerProcess: 10, shownEntries: 10, reportUnread: (failure) => { reported.push(failure); },
  });
  await reader.read();
  const { incidents, heldSteps, unread, untakenSteps, waitingSteps } = (await reader.read()).value;
  const notKnown = [untakenSteps?.unknownInstances ?? 0, waitingSteps?.notKnown.length ?? 0];
  return { incidents: incidents.length, held: heldSteps?.length ?? 0, unread: unread?.causes[0]?.processInstances ?? 0, reported: reported.length, notKnown, failures: reported };
}

test("whatever is damaged of the stored incidents of an instance leaves that instance alone unread", async () => {
  assert.deepEqual(await read(row), { incidents: 1, held: 2, unread: 0, reported: 0, notKnown: [0, 0], failures: [] });
  const counts = { left: 0, read: 0 };
  // What only tells of waiting steps is not known where it is damaged, and costs nothing else of the instance.
  for (const [at, column] of (["untaken_steps_json", "waiting_steps_json"] as const).entries()) {
    let told = 0;
    for (const json of damagedJson(row[column])) {
      const { incidents, held, unread, notKnown, failures } = await read({ ...row, [column]: json });
      assert.deepEqual([incidents, held, unread], [1, 2, 0], `${column} ${json}`);
      assert.deepEqual(failures.map(({ diagnosis }) => diagnosis), failures.length === 0 ? [] : [FailureDiagnosis.StepNoticesUnreadable], `${column} ${json}`);
      if (failures.length === 1) assert.equal(notKnown[at], 1, `${column} ${json}`);
      told += failures.length;
    }
    assert.ok(told > 20, `${column} ${String(told)}`);
  }
  // Stored as not known, which the reading that stored it has reported.
  const notKnownStored = await read({ ...row, waiting_steps_json: '"notKnown"' });
  assert.deepEqual([notKnownStored.incidents, notKnownStored.notKnown, notKnownStored.reported], [1, [0, 1], 0]);
  const judge = async (over: object, name: string) => {
    const { incidents, unread, failures } = await read({ ...row, ...over });
    assert.deepEqual([incidents + unread, failures.map(({ diagnosis }) => diagnosis)], [1, unread === 1 ? [FailureDiagnosis.IncidentsUnreadable] : []], name);
    counts[unread === 1 ? "left" : "read"] += 1;
  };
  for (const column of ["incident_json", "unsupported_incidents_json", "held_steps_json", "public_identity_json"] as const) {
    for (const json of damagedJson(row[column])) await judge({ [column]: json }, `${column} ${json}`);
  }
  for (const column of ["incident_process_instance_id", "incident_element_id", "incident_activation", "incident_generation", "process_locator", "observation", "definition_version", "source_sha256"]) {
    for (const value of [undefined, "", "other", -1, 0.5, Buffer.alloc(0), Buffer.of(0xff)]) await judge({ [column]: value }, `${column} ${String(value)}`);
  }
  for (const column of ["fresh_at_epoch_ms", "read_at_epoch_ms", "population_ordinal"]) {
    for (const value of [undefined, "", "other", -1, "-1", 0.5, "999999999999999999", Buffer.of(0xff)]) {
      await judge({ [column]: value }, `${column} ${String(value)}`);
      await judge({ [column]: value, unread_cause: "other", unread_since_epoch_ms: value }, `${column} and the time of the first failure ${String(value)}`);
    }
  }
  for (const unread_cause of ["", "other", "unreadable"]) await judge({ unread_cause }, unread_cause);
  assert.ok(counts.left > 500 && counts.read > 0, JSON.stringify(counts));
});

test("a mistake while the incidents are decoded leaves that instance alone unread and is not told as damage", async () => {
  for (const column of ["incident_json", "unsupported_incidents_json", "held_steps_json", "public_identity_json"]) {
    const mistaken = Object.defineProperty({ ...row }, column, { enumerable: true, get: () => { throw mistake; } });
    const { incidents, unread, failures } = await read(mistaken);
    assert.deepEqual([incidents, unread, failures.map(({ diagnosis, processInstanceId, cause }) => [diagnosis, processInstanceId, cause])], [0, 1, [[FailureDiagnosis.RecordNotUnderstood, "one", mistake]]], column);
  }
  for (const column of ["untaken_steps_json", "waiting_steps_json"]) {
    const mistaken = Object.defineProperty({ ...row }, column, { enumerable: true, get: () => { throw mistake; } });
    const { incidents, unread, failures } = await read(mistaken);
    assert.deepEqual([incidents, unread, failures.map(({ diagnosis, processInstanceId, cause }) => [diagnosis, processInstanceId, cause])], [1, 0, [[FailureDiagnosis.RecordNotUnderstood, "one", mistake]]], column);
  }
  assert.deepEqual((await read({ ...row, public_identity_json: "{" })).failures.map(({ diagnosis }) => diagnosis), [FailureDiagnosis.IncidentsUnreadable]);
});
