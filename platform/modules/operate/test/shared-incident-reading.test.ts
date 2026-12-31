/** What everybody who may see the incidents gets of one shared reading: nothing of an instance that ended since, nothing that somebody ended, and what is out of date. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { IncidentTexts, PostgresqlIncidentSnapshotReader } from "@bpmn-lean/platform-operate";

import { incidentAudit, incidentBinding } from "./support/incident-action-repository-contract.ts";
import { processPublication } from "./support/process-instance-repository-contract.ts";

const { incident: { id: { effectId: otherEffect }, ...effectIncident }, ...action } = incidentBinding("retry");
const effectId = { ...otherEffect, processInstanceId: "read" };
const incidentId = { effectId, generation: 1 };
const incident = { ...effectIncident, id: incidentId, effect: { id: effectId, descriptor: effectIncident.effect.descriptor, withheldInputs: 0 } };
const interaction = { kind: "retryIncident", incidentId } as const;
const bound = { ...incident, effect: { id: effectId, descriptor: incident.effect.descriptor, arguments: [] } } as const;
const retry = { ...action, hostingInstance: processPublication("read").instance, incident: bound, interaction };
const storedIncident = {
  incident_process_instance_id: Buffer.from(effectId.processInstanceId), incident_element_id: Buffer.from(effectId.elementId), incident_activation: 1, incident_generation: 1,
  incident_json: JSON.stringify({ hostingInstance: retry.hostingInstance, incident: { kind: incident.kind, id: incidentId, effect: incident.effect }, availableInteractions: [interaction] }),
};

const hold = (number: number) => ({ life: "life", number, occurrence: { processInstanceId: "read", elementId: "Ship", activation: 1 } });
const held = [1, 2].map((number) => ({ id: hold(number), heldAt: "2026-12-28T00:00:00.000Z", reason: "answerRefused", received: "answer" }));

/** Two open instances: one was read and has an incident, two held steps and a step that no Worker took, the other one did not answer. */
function store() {
  const state = { generation: "7", readings: 0, isAway: false, ended: new Set<string>(), committed: [] as string[], later: [] as Readonly<{ kind: string; event: string | null }>[] };
  const row = (id: string, ordinal: number, over: object) => {
    const { instance } = processPublication(id);
    const columns = {
      ordinal, process_instance_id: Buffer.from(id), process_id: Buffer.from(instance.definition.processId), definition_version: 1,
      source_sha256: instance.definition.source.sha256, public_identity_json: JSON.stringify(instance), process_locator: Buffer.from("locator"), observation: "active",
    };
    return {
      ...columns, ...Object.fromEntries(Object.entries(columns).map(([name, value]) => [`expected_${name}`, value])),
      sound: true, now_epoch_ms: 1_000, population_head: 2, served_generation: state.generation, audit_head: String(state.committed.length), completed_at: new Date(999),
      target_population_head: 2, registration_count: 2, lost_records: 0, lost_task_records: 0, later_actions: null, not_read_yet_count: 0, not_read_yet: false, observed_after_at: new Date(999), last_reading_at: new Date(999),
      told_population_ordinal: ordinal, current_population_ordinal: ordinal, item_process_instance_id: columns.process_instance_id,
      unsupported_incidents_json: "[]", held_steps_json: "[]", incident_json: null, ...over,
    };
  };
  const untaken = { handler: null, reason: "nextAttemptNotTaken", steps: 1, since: "2026-12-28T00:00:00.000Z", elements: [{ elementId: "Sum", calledProcessId: "Totals" }], among: false };
  const rows = () => {
    const open = [
      row("read", 1, { ...storedIncident, item_state: "succeeded", item_observed_at: new Date(999), unread_cause: null, unread_since_at: null, held_steps_json: JSON.stringify(held), later_actions: state.later.length === 0 ? null : state.later, untaken_steps_json: JSON.stringify({ known: true, untaken: [untaken] }) }),
      row("silent", 2, { item_state: "unread", item_observed_at: null, unread_cause: "unanswered", unread_since_at: new Date(500), untaken_steps_json: null }),
    ].filter(({ process_instance_id: id }) => !state.ended.has(id.toString()));
    return open.map((each) => ({ ...each, open_item_count: open.length, incident_count: open.filter(({ incident_json: json }) => json !== null).length }));
  };
  const reader = new PostgresqlIncidentSnapshotReader({
    runtime: { query: async ({ text, values }: { text: string; values?: readonly unknown[] }) => {
      if (!text.includes("incident_json")) {
        // One whose stored identity is damaged keeps nobody from the list.
        const ended = [null, Buffer.of(0xff), ...[...state.ended].map((id) => Buffer.from(id))];
        const none = { process_instance_id: null, event_json: null, action_kind: null, action_event_json: null };
        return { rows: [
          ...ended.map((id) => ({ served_generation: state.generation, ...none, process_instance_id: id })),
          ...state.committed.slice(values![0] as number).map((event) => ({ served_generation: state.generation, ...none, event_json: event })),
          ...state.later.map(({ kind, event }) => ({ served_generation: state.generation, ...none, process_instance_id: Buffer.from("read"), action_kind: kind, action_event_json: event })),
        ] };
      }
      state.readings += 1;
      if (state.isAway) throw new Error("the store is away");
      return { rows: rows() };
    } } as never,
    maxAgeMs: 60_000, maxIncidentsPerProcess: 10, shownEntries: 10, sharedForMs: 60_000, reportUnread: () => undefined,
  });
  const look = async () => {
    const { untakenSteps, unread } = (await reader.read()).value;
    return [untakenSteps?.handlers.map(({ example }) => example.processInstanceId) ?? [], unread?.instances?.map(({ hostingInstance }) => hostingInstance.processInstanceId) ?? []];
  };
  return { state, look, reader };
}

test("all who look at once or soon after share one reading, and none can change it for the others", async () => {
  const { state, look, reader } = store();
  const both = [["read"], ["silent"]];
  assert.deepEqual(await Promise.all([look(), look()]), [both, both]);
  const { value } = await reader.read();
  Reflect.set(value.unread!.instances![0]!, "hostingInstance", { processInstanceId: "changed" });
  assert.deepEqual(await look(), both);
  assert.equal(state.readings, 1);
});

test("an instance that ended since is gone from the next look, and another generation is read anew", async () => {
  const { state, look } = store();
  await look();
  state.ended.add("silent");
  assert.deepEqual(await look(), [["read"], []]);
  state.ended.add("read");
  state.ended.delete("silent");
  assert.deepEqual(await look(), [[], ["silent"]]);
  assert.equal(state.readings, 1);
  for (const [generation, readings] of [["8", 2], ["9", 3], ["10", 4]] as const) {
    state.generation = generation;
    assert.deepEqual(await look(), [[], ["silent"]]);
    assert.deepEqual(await look(), [[], ["silent"]]);
    assert.equal(state.readings, readings);
  }
});

test("an incident whose Retry was committed is gone from the next look, whatever else its instance has, and one that was not stays", async () => {
  const { state, look, reader } = store();
  const incidents = async () => (await reader.read()).value.incidents.length;
  assert.equal(await incidents(), 1);
  state.committed.push("{", JSON.stringify(incidentAudit({ ...retry, interaction: { kind: "retryIncident", incidentId: { effectId, generation: 2 } } }, "committed")));
  assert.equal(await incidents(), 1, "a damaged event and that of another incident");
  state.committed.push(JSON.stringify(incidentAudit(retry, "committed")));
  assert.equal(await incidents(), 0);
  assert.deepEqual(await look(), [["read"], ["silent"]]);
  assert.equal(state.readings, 1);
  state.generation = "8";
  assert.equal(await incidents(), 1, "a restored engine has it open again, and a newer reading says so");
});

test("a released hold is gone from the next look and an instance after a Cancel has nothing, and either is told as not read yet until its next reading", async () => {
  const released = (number: number) => JSON.stringify(incidentAudit({ ...action, hostingInstance: retry.hostingInstance, interaction: { kind: "releaseHeldStep", heldStepId: hold(number) } } as never, "committed"));
  const [notReadYet, completed] = ["notReadYet", "taskCompleted"].map((cause) => ({ cause, processInstances: 1, sinceEpochMs: 999 }));
  const silent = { cause: "unanswered", processInstances: 1, sinceEpochMs: 500 };
  for (const [later, incidents, holds, untaken, causes] of [
    [[], 1, [1, 2], true, [silent]],
    [[{ kind: "releaseHeldStep", event: released(1) }], 1, [2], true, [notReadYet, silent]],
    [[{ kind: "releaseHeldStep", event: "{" }], 1, [1, 2], true, [notReadYet, silent]],
    [[{ kind: "retryIncident", event: null }], 1, [1, 2], true, [notReadYet, silent]],
    [[{ kind: "completeTask", event: null }], 1, [1, 2], true, [completed, silent]],
    [[{ kind: "cancelInstance", event: null }], 0, [], false, [notReadYet, silent]],
    [[{ kind: "cancelIncidentProcess", event: null }], 0, [], false, [notReadYet, silent]],
  ] as const) {
    const { state, reader } = store();
    const told = async () => {
      const { value } = await reader.read();
      return [value.incidents.length, value.heldSteps?.map(({ heldStep }) => heldStep.id.number) ?? [], value.untakenSteps !== undefined, value.unread?.causes];
    };
    await told();
    state.later.push(...later);
    assert.deepEqual(await told(), [incidents, holds, untaken, causes], `an earlier reading: ${JSON.stringify(later)}`);
    assert.equal(state.readings, 1);
    state.generation = "8";
    assert.deepEqual(await told(), [incidents, holds, untaken, causes], `a new reading: ${JSON.stringify(later)}`);
    assert.equal(state.readings, 2);
  }
});

test("whatever stays of an instance after an action says that it may be over, until the instance is read again", async () => {
  for (const kind of ["completeTask", "retryIncident", "releaseHeldStep"]) {
    const { state, reader } = store();
    const marks = async () => {
      const { incidents, heldSteps, untakenSteps } = (await reader.read()).value;
      return [incidents.map(({ mayBeOver }) => mayBeOver), heldSteps?.map(({ mayBeOver }) => mayBeOver), untakenSteps?.handlers.map(({ mayBeOverInstances }) => mayBeOverInstances)];
    };
    const none = [[undefined], [undefined, undefined], [undefined]];
    assert.deepEqual(await marks(), none);
    state.later.push({ kind, event: null });
    const marked = [[true], [true, true], [1]];
    assert.deepEqual(await marks(), marked, `${kind}: an earlier reading`);
    assert.equal(state.readings, 1);
    state.generation = "8";
    assert.deepEqual(await marks(), marked, `${kind}: a new reading`);
    state.later.length = 0;
    assert.deepEqual(await marks(), none);
  }
});

test("a failed reading reaches only those who waited for it", async () => {
  const { state, look } = store();
  state.isAway = true;
  for (const result of await Promise.allSettled([look(), look()])) assert.equal(result.status, "rejected");
  assert.equal(state.readings, 1);
  state.isAway = false;
  assert.deepEqual(await look(), [["read"], ["silent"]]);
});

test("a search looks into the shared reading and takes nothing from what others get of it", async () => {
  const { state, reader } = store();
  const texts = new IncidentTexts({
    names: { stepNames: async (steps) => steps.map(() => ({ name: null })) },
    keys: { searchFor: () => async (entries) => ({ matches: entries.map(() => false), hasAllKeys: true }), reasonsFor: async (_, entries) => entries.map(() => undefined) },
  });
  const found = async (find?: string) => {
    const { incidents, heldSteps, untakenSteps, unread } = (await reader.read(find === undefined ? undefined : texts.searchFor(find))).value;
    return [incidents.length, heldSteps?.length ?? 0, untakenSteps?.handlers.length, unread?.causes.length];
  };
  assert.deepEqual([await found("ship read"), await found(effectId.elementId), await found("silent"), await found()], [[0, 2, 1, 1], [1, 0, 1, 1], [0, 0, 1, 1], [1, 2, 1, 1]]);
  assert.equal(state.readings, 1);
});
