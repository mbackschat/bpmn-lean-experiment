/** What Product 2 does with each fact the engine publishes of an open User Task or incident, held to the engine's schema. */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { engineObservation } from "@bpmn-lean/engine-api/testing";
import {
  BpmnEngineGateway,
  BpmnProcessOperationsGateway,
  BpmnProcessWorkGateway,
  ProcessIncidentObservationStatus,
  ProcessWorkDetailStatus,
  ProcessWorkObservationStatus,
  processIncident,
  processWorkTask,
} from "@bpmn-lean/platform-engine-gateway";
import {
  FactUse,
  formFieldFacts,
  incidentEffectFacts,
  incidentFacts,
  userTaskFacts,
} from "@bpmn-lean/platform-engine-gateway/testing";
import {
  decodePublicEffectIncident,
  decodeUnsupportedIncident,
  decodeUnsupportedTask,
  decodeWorkTaskSnapshot,
  type UnsupportedIncidentReason,
  UnsupportedTaskReason,
} from "@bpmn-lean/platform-contracts";

import { limits, profileRelations, register, scenarioBytes, sha256, standardProfile, testHost } from "./support.ts";

const hosting = "hosting-instance";
const id = { processInstanceId: hosting, elementId: "Step", activation: 1 } as const;

const userTask = {
  kind: "userTask", name: "Review", assignee: null, candidateUsers: [], candidateGroups: ["reviewers"], formKey: null,
  formFields: [{ key: "approved", type: "boolean" }], dueDate: null, followUpDate: null, priority: null, inputs: [],
};
const effect = { protocol: "demo", operation: "invoke", arguments: [], failures: 1, send: null };
const incident = { kind: "incident", effect, generation: 1, cancellable: true };

/** Each reason's smallest example beside a presentable entry; a reason without one leaves this file untyped. */
const taskExamples: Readonly<Record<UnsupportedTaskReason, readonly object[]>> = {
  assignee: ["", " ada", "ada\n"].map((assignee) => ({ ...userTask, assignee })),
  candidateUsers: [{ ...userTask, candidateUsers: ["ada"] }],
  severalGroups: [{ ...userTask, candidateGroups: ["a", "b"] }],
  groupName: ["a,b", "${group}", "#{group}", " a", "a\n"].map((group) => ({ ...userTask, candidateGroups: [group] })),
  formKey: [{ ...userTask, formKey: "embedded:app:forms/review.html" }],
  severalFormFields: [{ ...userTask, formFields: [...userTask.formFields, { key: "comment", type: "string" }] }],
  formFieldType: [{ ...userTask, formFields: [{ key: "amount", type: "long" }] }],
  formFieldKey: [{ ...userTask, formFields: [{ key: "approved ", type: "boolean" }] }],
};

const { effect: _, ...withoutEffect } = incident;
const incidentExamples: Readonly<Record<UnsupportedIncidentReason, Readonly<{ id: object; detail: object }>>> = {
  job: { id: { ...id, role: "job" }, detail: { ...withoutEffect, job: { phase: "before", flow: null, dueMs: 0 } } },
  timer: { id, detail: { ...withoutEffect, timer: { deadlineMs: 1, recurrence: null } } },
  occurrenceRole: { id: { ...id, role: "multiInstanceBody" }, detail: incident },
};

function wait(detail: object, occurrence: object = id) {
  return { id: occurrence, definition: null, input: "command", detail };
}

/** The entry both gateways would be given: what the engine API reads of the wait. */
function read(detail: object, occurrence: object = id) {
  const { userTasks, incidents } = engineObservation({ status: "running", openWaits: [wait(detail, occurrence)] });
  return { userTask: userTasks[0]!, incident: incidents[0]! };
}

test("every member the engine's schema publishes of a task and an incident has its rule", async () => {
  const schema = JSON.parse(await readFile(
    new URL("../../../../contracts/schemas/canonical-result.schema.json", import.meta.url), "utf8",
  )) as Readonly<{ $defs: Readonly<Record<string, { properties: Record<string, { items?: { properties?: object } }> }>> }>;
  const { userTaskDetail, incidentDetail, incidentEffect } = schema.$defs;
  for (const [facts, published] of [
    [userTaskFacts, userTaskDetail?.properties],
    [formFieldFacts, userTaskDetail?.properties["formFields"]?.items?.properties],
    [incidentFacts, incidentDetail?.properties],
    [incidentEffectFacts, incidentEffect?.properties],
  ] as const) {
    assert.ok(published !== undefined);
    assert.deepEqual(Object.keys(facts).toSorted(), Object.keys(published).toSorted());
  }
});

test("an entry with none but presented and left-out facts is presented in its strict public form", () => {
  const tasks = [
    { ...userTask, description: "text", dueDate: "2027-01-01T00:00:00Z", priority: "50", owner: "ada", locals: [] },
    { ...userTask, name: null, formFields: [] },
    { ...userTask, candidateGroups: [], formFields: [] },
    { ...userTask, candidateGroups: [] },
    { ...userTask, assignee: "ada, the first", candidateGroups: [], formFields: [] },
  ].map((detail) => processWorkTask(read(detail).userTask));
  assert.deepEqual(tasks[0], {
    id, name: "Review", state: "active",
    metadata: {
      assignment: { candidates: [{ kind: "group", id: "reviewers" }] },
      form: { fields: [{ key: "approved", type: "boolean" }] },
    },
  });
  assert.deepEqual(tasks[2], { id, name: "Review", state: "active" });
  assert.deepEqual(tasks[3], { id, name: "Review", state: "active", metadata: { form: { fields: [{ key: "approved", type: "boolean" }] } } });
  assert.deepEqual(tasks[4], { id, name: "Review", state: "active", namedPerson: "ada, the first" });
  for (const task of tasks) assert.equal("reason" in task, false);
  assert.equal(userTaskFacts["priority"], FactUse.LeftOut);

  const shown = processIncident(read({ ...incident, cause: "connection refused" }).incident, hosting);
  assert.ok("incident" in shown);
  assert.deepEqual(decodePublicEffectIncident(shown.incident), shown.incident);
});

test("an incident of a step with input values is told with its actions and the number of them, and with neither a value nor a name", () => {
  const values = [{ name: "secretName", value: { kind: "string", value: "secret value" } }, { name: "b", value: { kind: "null" } }, { name: "c", value: { kind: "boolean", value: true } }];
  for (const cancellable of [true, false]) {
    const told = processIncident(read({ ...incident, cancellable, effect: { ...effect, arguments: values } }).incident, hosting);
    assert.ok("incident" in told);
    assert.equal(told.incident.effect.withheldInputs, 3);
    assert.deepEqual(decodePublicEffectIncident(told.incident), told.incident);
    assert.deepEqual(told.interactions.map(({ kind }) => kind), cancellable ? ["retryIncident", "cancelIncidentProcess"] : ["retryIncident"]);
    assert.doesNotMatch(JSON.stringify(told), /secret/u);
  }
});

test("each fact Product 2 cannot present is told as the step and its fixed reason, never as a value", () => {
  for (const [reason, details] of Object.entries(taskExamples)) {
    for (const detail of details) {
      const entry = processWorkTask(read(detail).userTask);
      assert.deepEqual(entry, { processInstanceId: hosting, elementId: "Step", reason });
      assert.deepEqual(decodeUnsupportedTask(entry), entry);
    }
  }
  for (const [reason, example] of Object.entries(incidentExamples)) {
    const entry = processIncident(read(example.detail, example.id).incident, hosting);
    assert.deepEqual(entry, { processInstanceId: hosting, elementId: "Step", reason });
    assert.deepEqual(decodeUnsupportedIncident(entry), entry);
  }
});

test("how a Script failed is told on its incident, with variables or without, in a called process too, but no other text of a cause", () => {
  const script = { ...effect, protocol: "urn:bpmn-lean:effect-protocol:script-v1" };
  const told = (given: object, cause: string, instance = hosting) => {
    const entry = processIncident(read({ ...incident, effect: given, cause }, { ...id, processInstanceId: instance }).incident, hosting);
    return "reason" in entry ? decodeUnsupportedIncident(entry).scriptFailure : decodePublicEffectIncident(entry.incident).scriptFailure;
  };
  const withVariables = { ...script, arguments: [{ name: "a", value: { kind: "null" } }] };
  for (const given of [script, withVariables]) {
    for (const instance of [hosting, "called-instance"]) assert.equal(told(given, "script-memory-exceeded", instance), "scriptMemory");
    assert.equal(told(given, "connection refused"), undefined);
  }
  assert.equal(told(effect, "script-memory-exceeded"), undefined);
});

test("the incident of a Script is told as one, also where the engine kept no reason", () => {
  const told = (given: object, more: object = {}) => {
    const entry = processIncident(read({ ...incident, effect: given, ...more }, id).incident, hosting);
    assert.ok("incident" in entry);
    const { script, scriptFailure } = decodePublicEffectIncident(entry.incident);
    return [script, scriptFailure];
  };
  const script = { ...effect, protocol: "urn:bpmn-lean:effect-protocol:script-v1" };
  assert.deepEqual(told(script), [true, undefined]);
  assert.deepEqual(told(script, { cause: "connection refused" }), [true, undefined]);
  assert.deepEqual(told(script, { cause: "script-time-exceeded" }), [true, "scriptTime"]);
  assert.deepEqual(told(effect), [undefined, undefined]);
});

test("a group or field name is presented exactly where the Work contract decodes it", () => {
  const instance = {
    processInstanceId: hosting,
    definition: {
      processId: "Process", version: 1, semanticProfile: "profile", sourceOverlay: null,
      startCapabilities: { messageStarts: [], timerStarts: [] },
      source: { kind: "bpmnSource", id: "source", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" },
    },
  };
  const names = ["a", "a b", "a,b", "${a", "#{a", "$a", " a", "a ", "\u00a0a", "a\u2028", "\ud800", "gr\u00fcn"];
  for (const name of names) {
    for (const [detail, metadata] of [
      [{ ...userTask, candidateGroups: [name], formFields: [] }, { assignment: { candidates: [{ kind: "group", id: name }] } }],
      [{ ...userTask, formFields: [{ key: name, type: "string" }] },
        { assignment: { candidates: [{ kind: "group", id: "reviewers" }] }, form: { fields: [{ key: name, type: "string" }] } }],
    ] as const) {
      const task = { id, name: "Review", state: "active", metadata };
      const snapshot = { tasks: [{ hostingInstance: instance, task, claimGeneration: 0, claim: null, claimableByCurrentActor: true }] };
      const presented = !("reason" in processWorkTask(read(detail).userTask));
      if (presented) assert.doesNotThrow(() => decodeWorkTaskSnapshot(snapshot), JSON.stringify(name));
      else assert.throws(() => decodeWorkTaskSnapshot(snapshot), TypeError, JSON.stringify(name));
    }
  }
});

const at = (elementId: string) => ({ ...id, elementId });

/** Both gateways over one running instance whose state the engine publishes with `changes`. */
async function gatewaysOver(changes: object) {
  const host = testHost();
  const gateway = new BpmnEngineGateway({ ...limits, host, profileRelations });
  const bytes = await scenarioBytes("user-task-preserved-notation/process.bpmn");
  const version = {
    bytes, resources: [], sourceId: "s", expectedSha256: await sha256(bytes), semanticProfile: standardProfile,
    expectedProcessId: "Process_SequentialUserTask", version: 1,
  };
  await register(gateway, version);
  await gateway.startDefinitionVersion({ ...version, processInstanceId: hosting, initialVariables: [] });
  const observe = host.processes.observation.bind(host.processes);
  Object.defineProperty(host.processes, "observation", {
    configurable: true,
    value: async (workflowId: string) => Object.assign({}, await observe(workflowId), changes),
  });
  const work = new BpmnProcessWorkGateway(host);
  const request = { locator: work.canonicalLocator(hosting), hostingProcessInstanceId: hosting };
  return { work, operations: new BpmnProcessOperationsGateway(host), request, host };
}

const { assignee: _assignee, ...withoutAssignee } = userTask;
for (const [damage, openWaits, place] of [
  ["a task without its assignee", [wait(withoutAssignee)], "openWaits[0].detail.assignee"],
  ["an incident of two subjects", [wait({ ...incident, timer: { deadlineMs: 1, recurrence: null } })], "openWaits[0].detail"],
  ["a task with a damaged member after a valid reason", [wait({ ...userTask, assignee: "ada", inputs: [{ name: "a" }] })], "openWaits[0].detail.inputs[0].value"],
  ["an incident with a damaged member after a valid reason", [wait({ ...incidentExamples.timer.detail, generation: 0 })], "openWaits[0].detail.generation"],
  ["a called instance's incident without a usable identity", [wait(incident, { ...id, processInstanceId: "called-instance", activation: 0 })], "openWaits[0].id.activation"],
  ["a wait of no known form beside healthy ones", [wait(userTask), wait({ ...userTask, kind: "weather" }, at("Other"))], "openWaits[1].detail.kind"],
] as const) {
  test(`${damage} is damage with its place, no notice and no silence, for work and incidents alike`, async () => {
    const { work, operations, request } = await gatewaysOver({ openWaits });
    const detail = await work.readWorkDetail({ ...request, taskId: id, inputVariableNames: [] });
    for (const result of [await work.observeOpenWork(request), detail, await operations.observeIncidents(request)]) {
      assert.equal(result.status, "unreadable");
      assert.ok("cause" in result && result.cause.message.includes(`${place} is not`), JSON.stringify(result));
    }
  });
}

test("damaged values are damage for the task's detail, which alone shows them", async () => {
  for (const values of [undefined, null, [{ name: "a" }]]) {
    const { work, request, host } = await gatewaysOver({ openWaits: [wait(userTask)] });
    Object.defineProperty(host.processes, "taskObservation", {
      value: async (workflowId: string) => ({ state: await host.processes.observation(workflowId), values }),
    });
    assert.equal((await work.observeOpenWork(request)).status, "open");
    assert.equal((await work.readWorkDetail({ ...request, taskId: id, inputVariableNames: ["a"] })).status, "unreadable");
  }
});

test("a damaged state that says it ended, or whose instance halted, is damage and closes nothing", async () => {
  for (const [state, halted, status] of [
    [{ status: "completed", openWaits: [] }, false, "closed"], [{ status: "completed", openWaits: {} }, false, "unreadable"],
    [{ openWaits: [] }, true, "closed"], [{ openWaits: {} }, true, "unreadable"],
  ] as const) {
    const { work, operations, request, host } = await gatewaysOver(state);
    if (halted) {
      const view = host.processes.hostView.bind(host.processes);
      Object.defineProperty(host.processes, "hostView", { value: async (id: string) => ({ ...await view(id), halt: { code: "halted" } }) });
    }
    assert.deepEqual([(await work.observeOpenWork(request)).status, (await operations.observeIncidents(request)).status], [status, status]);
  }
});

test("a state without a readable status is damage and closes nothing, and an engine that fails is only unavailable", async () => {
  for (const status of [undefined, "weather"]) {
    const { work, operations, request } = await gatewaysOver({ status });
    assert.deepEqual([(await work.observeOpenWork(request)).status, (await operations.observeIncidents(request)).status], ["unreadable", "unreadable"]);
  }
  const { work, operations, request, host } = await gatewaysOver({});
  Object.defineProperty(host.processes, "observation", { value: async () => { throw new TypeError("no answer"); } });
  assert.deepEqual([(await work.observeOpenWork(request)).status, (await operations.observeIncidents(request)).status], ["unavailable", "unavailable"]);
});

test("one entry Product 2 cannot present leaves the instance's others in its observation", async () => {
  const { work, operations, request } = await gatewaysOver({ openWaits: [
    wait(userTask, at("Readable")), wait({ ...userTask, candidateUsers: ["ada"] }, at("Assigned")),
    wait(incident, at("Effect")), wait(incidentExamples.job.detail, { ...at("Job"), role: "job" }),
  ] });

  const tasks = await work.observeOpenWork(request);
  assert.ok(tasks.status === ProcessWorkObservationStatus.Open);
  assert.deepEqual(tasks.openUserTasks.map((task) => task.id.elementId), ["Readable"]);
  assert.deepEqual(tasks.unsupportedTasks, [{ processInstanceId: hosting, elementId: "Assigned", reason: "candidateUsers" }]);
  const detail = await work.readWorkDetail({ ...request, taskId: at("Assigned"), inputVariableNames: [] });
  assert.deepEqual(detail, { status: ProcessWorkDetailStatus.NotFound });

  const incidents = await operations.observeIncidents(request);
  assert.ok(incidents.status === ProcessIncidentObservationStatus.Observed);
  assert.deepEqual(incidents.incidents.map(({ incident: { id: { effectId } } }) => effectId.elementId), ["Effect"]);
  assert.deepEqual(incidents.unsupportedIncidents, [{ processInstanceId: hosting, elementId: "Job", reason: "job" }]);
  assert.deepEqual(incidents.heldSteps, []);
});

test("an incident in a called process has its actions, whose Cancel names the hosting instance, and tells the called version that another file brought", () => {
  const calledId = { ...id, processInstanceId: "called-instance" };
  const definition = { key: "Check", version: 3, versionTag: null, deployment: 7, tenant: null, sourceSha256: "c".repeat(64) };
  const calledProcess = { processId: "Check", version: 3, sourceSha256: "c".repeat(64) };
  const told = (detail: object, occurrence: object, called: object | null) => {
    const { incidents } = engineObservation({ status: "running", openWaits: [{ ...wait(detail, occurrence), definition: called }] });
    return processIncident(incidents[0]!, hosting);
  };
  for (const [called, named] of [[definition, { calledProcess }], [null, {}], [{ ...definition, version: null, deployment: null, sourceSha256: null }, {}]] as const) {
    const incidentId = { effectId: calledId, generation: 1 };
    const presented = told(incident, calledId, called);
    assert.ok("incident" in presented);
    assert.deepEqual(presented.incident, {
      kind: "effectExecutionFailed", id: incidentId, effect: { id: calledId, descriptor: { protocol: "demo", operation: "invoke" }, withheldInputs: 0 }, ...named,
    });
    assert.equal(JSON.stringify(decodePublicEffectIncident(presented.incident)), JSON.stringify(presented.incident));
    assert.deepEqual(presented.interactions, [
      { kind: "retryIncident", incidentId }, { kind: "cancelIncidentProcess", processInstanceId: hosting, incidentId },
    ]);
    const notice = told({ ...withoutEffect, timer: { deadlineMs: 1, recurrence: null } }, calledId, called);
    assert.deepEqual(notice, { processInstanceId: "called-instance", elementId: "Step", reason: "timer", ...named });
    assert.equal(JSON.stringify(decodeUnsupportedIncident(notice)), JSON.stringify(notice));
  }
});

test("a task tells the called version that another file brought, and nothing of a deployment", () => {
  const called = { key: "Check", version: 3, versionTag: null, deployment: 7, tenant: null, sourceSha256: "c".repeat(64) };
  const taskOf = (definition: object | null, detail: object = userTask) => {
    const { userTasks } = engineObservation({ status: "running", openWaits: [{ ...wait(detail), definition }] });
    return processWorkTask(userTasks[0]!);
  };
  assert.deepEqual("calledProcess" in taskOf(called) && taskOf(called), {
    ...taskOf(null), calledProcess: { processId: "Check", version: 3, sourceSha256: "c".repeat(64) },
  });
  assert.equal("calledProcess" in taskOf({ ...called, version: null, deployment: null, sourceSha256: null }), false, "one of the caller's own file has no version of its own");
  const notice = taskOf(called, { ...userTask, formKey: "embedded:form.html" });
  assert.deepEqual(notice, { processInstanceId: hosting, elementId: "Step", reason: "formKey", calledProcess: { processId: "Check", version: 3, sourceSha256: "c".repeat(64) } });
  assert.deepEqual(decodeUnsupportedTask(notice), notice);
});
