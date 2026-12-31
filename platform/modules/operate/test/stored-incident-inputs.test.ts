/** What both databases hold of an incident whose step had input values, and what becomes of the rows from before it was one. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { PostgresqlIncidentLookup, PostgresqlIncidentSnapshotReader, IncidentSnapshotUnavailableError } from "@bpmn-lean/platform-operate";

import { incidentBinding } from "./support/incident-action-repository-contract.ts";
import { processPublication } from "./support/process-instance-repository-contract.ts";

const { boundIncident, decodeStoredAction, snapshotActionBinding, snapshotObservationResult } = await import(new URL("../dist/incident-values.js", import.meta.url).href) as
  typeof import("../src/incident-values.ts");

const effectId = { processInstanceId: "incident-instance", elementId: "Service_Task", activation: 1 } as const;
const incidentId = { effectId, generation: 1 } as const;
const interaction = { kind: "retryIncident", incidentId } as const;
const published = (effect: object) => ({ kind: "effectExecutionFailed", id: incidentId, effect: { id: effectId, descriptor: { protocol: "demo", operation: "invoke" }, ...effect } });

/** The text that a release before the counted input values stored of this action, byte for byte. */
const storedBefore = '{"actionId":"retry-1","actorId":"operator-a","hostingInstance":' + JSON.stringify(processPublication("incident-instance", "Incident_Process").instance) +
  `,"locator":${JSON.stringify(processPublication("incident-instance", "Incident_Process").locator)}` +
  ',"incident":{"kind":"effectExecutionFailed","id":{"effectId":{"processInstanceId":"incident-instance","elementId":"Service_Task","activation":1},"generation":1},' +
  '"effect":{"id":{"processInstanceId":"incident-instance","elementId":"Service_Task","activation":1},"descriptor":{"protocol":"demo","operation":"invoke"},"arguments":[]}},' +
  '"interaction":{"kind":"retryIncident","incidentId":{"effectId":{"processInstanceId":"incident-instance","elementId":"Service_Task","activation":1},"generation":1}}}';

test("an action is stored as every earlier release stored it, however many input values the step had", () => {
  const { binding } = decodeStoredAction(storedBefore, "reserved", null);
  assert.equal(JSON.stringify(binding), storedBefore);
  for (const withheldInputs of [0, 3]) {
    const observed = snapshotObservationResult({
      status: "observed", incidents: [{ incident: published({ withheldInputs }), interactions: [interaction] }],
      unsupportedIncidents: [], heldSteps: [], untakenSteps: { known: true, untaken: [] },
    }, "incident-instance");
    assert.ok(observed.status === "observed");
    const incident = boundIncident(observed.incidents[0]!.incident);
    assert.equal(JSON.stringify({ ...incidentBinding("retry-1"), incident, interaction }), storedBefore);
  }
  const ofScript = (more: object) => {
    const observed = snapshotObservationResult({
      status: "observed", incidents: [{ incident: { ...published({ withheldInputs: 1 }), script: true, ...more }, interactions: [interaction] }],
      unsupportedIncidents: [], heldSteps: [], untakenSteps: { known: true, untaken: [] },
    }, "incident-instance");
    assert.ok(observed.status === "observed");
    assert.equal(observed.incidents[0]!.incident.script, true);
    return JSON.stringify(snapshotActionBinding({ ...incidentBinding("retry-1"), incident: boundIncident(observed.incidents[0]!.incident), interaction }));
  };
  assert.equal(ofScript({}), storedBefore, "that the step is a Script is told to the page and not kept with the action");
  const withReason = storedBefore.replace('"arguments":[]}},', '"arguments":[]},"scriptFailure":"scriptTime"},');
  assert.equal(ofScript({ scriptFailure: "scriptTime" }), withReason);
  assert.equal(JSON.stringify(decodeStoredAction(withReason, "reserved", null).binding), withReason);
  assert.throws(() => decodeStoredAction(storedBefore.replace('"arguments":[]', '"arguments":["secret"]'), "reserved", null), TypeError);
});

test("an action in a called instance is bound to both instances, and keeps nothing of the process that is called", () => {
  const calledId = { ...effectId, processInstanceId: "call:17:incident-instance:3:Pay:1" };
  const calledRetry = { kind: "retryIncident", incidentId: { effectId: calledId, generation: 1 } } as const;
  const calledProcess = { processId: "Payment", version: 2, sourceSha256: "a".repeat(64) };
  const bound = (more: object) => {
    const incident = { ...published({ withheldInputs: 0 }), id: calledRetry.incidentId, effect: { id: calledId, descriptor: { protocol: "demo", operation: "invoke" }, withheldInputs: 0 }, ...more };
    const observed = snapshotObservationResult({
      status: "observed", incidents: [{ incident, interactions: [calledRetry] }], unsupportedIncidents: [], heldSteps: [], untakenSteps: { known: true, untaken: [] },
    }, "incident-instance");
    assert.ok(observed.status === "observed");
    assert.deepEqual(observed.incidents[0]!.incident, incident);
    return JSON.stringify(snapshotActionBinding({ ...incidentBinding("retry-1"), incident: boundIncident(observed.incidents[0]!.incident), interaction: calledRetry }));
  };
  const own = JSON.stringify(effectId);
  const storedCalled = storedBefore.replaceAll(own, JSON.stringify(calledId));
  assert.notEqual(storedCalled, storedBefore);
  assert.deepEqual([bound({}), bound({ calledProcess })], [storedCalled, storedCalled]);
  assert.equal(JSON.stringify(decodeStoredAction(storedCalled, "reserved", null).binding), storedCalled);
  assert.throws(() => bound({ calledProcess: { processId: "Payment" } }), TypeError);
});

const { instance, locator } = processPublication("incident-instance", "Incident_Process");
const columns = {
  ordinal: 1, process_instance_id: Buffer.from(instance.processInstanceId), process_id: Buffer.from(instance.definition.processId), definition_version: 1,
  source_sha256: instance.definition.source.sha256, public_identity_json: JSON.stringify(instance), process_locator: Buffer.from(locator), observation: "active",
};
const stored = (effect: object) => ({
  incident_process_instance_id: Buffer.from(effectId.processInstanceId), incident_element_id: Buffer.from(effectId.elementId), incident_activation: 1, incident_generation: 1,
  incident_json: JSON.stringify({ hostingInstance: instance, incident: published(effect), availableInteractions: [interaction] }),
});
const row = {
  ...columns, ...Object.fromEntries(Object.entries(columns).map(([name, value]) => [`expected_${name}`, value])),
  sound: true, audit_head: 0, now_epoch_ms: 1_000, population_head: 1, served_generation: 1, incident_count: 0, completed_at: new Date(999),
  target_population_head: 1, registration_count: 1, lost_records: 0, lost_task_records: 0, open_item_count: 1, not_read_yet_count: 0, not_read_yet: false,
  observed_after_at: new Date(999), last_reading_at: new Date(999), item_state: "succeeded", told_population_ordinal: 1, current_population_ordinal: 1,
  item_observed_at: new Date(999), item_process_instance_id: columns.process_instance_id, unsupported_incidents_json: "[]", held_steps_json: "[]",
  untaken_steps_json: '{"known":true,"untaken":[]}', unread_cause: null, unread_since_at: null, incident_json: null,
};

test("a stored reading of an earlier release leaves its instance unread, never wrong, until it is read again", async () => {
  const reported: DiagnosedFailure[] = [];
  const read = async (over: object) => (await new PostgresqlIncidentSnapshotReader({
    runtime: { query: async () => ({ rows: [{ ...row, ...over }] }) } as never,
    maxAgeMs: 1_000, shownEntries: 10, maxIncidentsPerProcess: 10, reportUnread: (failure) => { reported.push(failure); },
  }).read()).value;
  const notice = (reason: string) => ({ unsupported_incidents_json: JSON.stringify([{ processInstanceId: "incident-instance", elementId: "Service_Task", reason }]) });
  for (const before of [{ incident_count: 1, ...stored({ arguments: [] }) }, notice("effectArguments"), notice("calledProcess")]) {
    reported.length = 0;
    const { incidents, unsupportedIncidents, unread } = await read(before);
    assert.deepEqual([incidents, unsupportedIncidents], [[], undefined]);
    assert.deepEqual(unread?.causes.map(({ cause, processInstances }) => [cause, processInstances]), [["unreadable", 1]]);
    assert.deepEqual(reported.map(({ diagnosis }) => diagnosis), [FailureDiagnosis.IncidentsUnreadable]);
  }
  const again = await read({ incident_count: 1, ...stored({ withheldInputs: 3 }) });
  assert.deepEqual([again.incidents.map(({ incident }) => incident.effect.withheldInputs), again.unread], [[3], undefined]);
});

test("an action on such a stored reading is told as not possible now, and one on a new reading finds its incident", async () => {
  const find = async (effect: object) => await new PostgresqlIncidentLookup({
    runtime: { query: async () => ({ rows: [{ ...columns, ...stored(effect), held_steps_json: null, observed_at: new Date(999), fresh: true }] }) } as never, maxAgeMs: 1_000,
  }).find(interaction);
  await assert.rejects(find({ arguments: [] }), IncidentSnapshotUnavailableError);
  const found = await find({ withheldInputs: 3 });
  assert.deepEqual([found?.incident?.incident.effect.withheldInputs, found?.subject], [3, { incident: published({ arguments: [] }), interaction }]);
});
