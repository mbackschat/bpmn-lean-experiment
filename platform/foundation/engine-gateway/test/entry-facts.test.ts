/** What Product 2 does with each fact the engine publishes of an open User Task or incident, held to the engine's schema. */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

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
  UnsupportedIncidentReason,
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
  assignee: [{ ...userTask, assignee: "ada" }],
  candidateUsers: [{ ...userTask, candidateUsers: ["ada"] }],
  severalGroups: [{ ...userTask, candidateGroups: ["a", "b"] }],
  groupName: ["a,b", "${group}", "#{group}", " a", "a\n"].map((group) => ({ ...userTask, candidateGroups: [group] })),
  formKey: [{ ...userTask, formKey: "embedded:app:forms/review.html" }],
  severalFormFields: [{ ...userTask, formFields: [...userTask.formFields, { key: "comment", type: "string" }] }],
  formWithoutGroup: [{ ...userTask, candidateGroups: [] }],
  formFieldType: [{ ...userTask, formFields: [{ key: "amount", type: "long" }] }],
  formFieldKey: [{ ...userTask, formFields: [{ key: "approved ", type: "boolean" }] }],
};

const { effect: _, ...withoutEffect } = incident;
const incidentExamples: Readonly<Record<UnsupportedIncidentReason, Readonly<{ id: object; detail: object }>>> = {
  effectArguments: { id, detail: { ...incident, effect: { ...effect, arguments: [{ name: "a", value: { kind: "null" } }] } } },
  job: { id: { ...id, role: "job" }, detail: { ...withoutEffect, job: { phase: "before", flow: null, dueMs: null } } },
  timer: { id, detail: { ...withoutEffect, timer: { deadlineMs: 1, recurrence: null } } },
  occurrenceRole: { id: { ...id, role: "multiInstanceBody" }, detail: incident },
  calledProcess: { id: { ...id, processInstanceId: "called-instance" }, detail: incident },
};

function wait(detail: object, occurrence: object = id) {
  return { id: occurrence, definition: null, input: null, detail } as Parameters<typeof processWorkTask>[0];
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
  ].map((detail) => processWorkTask(wait(detail)));
  assert.deepEqual(tasks[0], {
    id, name: "Review", state: "active",
    metadata: {
      assignment: { candidates: [{ kind: "group", id: "reviewers" }] },
      form: { fields: [{ key: "approved", type: "boolean" }] },
    },
  });
  for (const task of tasks) assert.equal("reason" in task, false);
  assert.equal(userTaskFacts["priority"], FactUse.LeftOut);

  const shown = processIncident(wait({ ...incident, cause: "connection refused" }), hosting);
  assert.ok("incident" in shown);
  assert.deepEqual(decodePublicEffectIncident(shown.incident), shown.incident);
});

test("each fact Product 2 cannot present is told as the step and its fixed reason, never as a value", () => {
  for (const [reason, details] of Object.entries(taskExamples)) {
    for (const detail of details) {
      const entry = processWorkTask(wait(detail));
      assert.deepEqual(entry, { processInstanceId: hosting, elementId: "Step", reason });
      assert.deepEqual(decodeUnsupportedTask(entry), entry);
    }
  }
  for (const [reason, example] of Object.entries(incidentExamples)) {
    const entry = processIncident(wait(example.detail, example.id), hosting);
    assert.deepEqual(entry, {
      processInstanceId: reason === UnsupportedIncidentReason.CalledProcess ? "called-instance" : hosting, elementId: "Step", reason,
    });
    assert.deepEqual(decodeUnsupportedIncident(entry), entry);
  }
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
      const presented = !("reason" in processWorkTask(wait(detail)));
      if (presented) assert.doesNotThrow(() => decodeWorkTaskSnapshot(snapshot), JSON.stringify(name));
      else assert.throws(() => decodeWorkTaskSnapshot(snapshot), TypeError, JSON.stringify(name));
    }
  }
});

test("one entry Product 2 cannot present leaves the instance's others in its observation", async () => {
  const at = (elementId: string) => ({ ...id, elementId });
  const openWaits = [
    wait(userTask, at("Readable")), wait({ ...userTask, assignee: "ada" }, at("Assigned")),
    wait(incident, at("Effect")), wait(incidentExamples.job.detail, { ...at("Job"), role: "job" }),
  ];
  const host = testHost();
  const gateway = new BpmnEngineGateway({ ...limits, host, profileRelations });
  const bytes = await scenarioBytes("user-task-preserved-notation/process.bpmn");
  const version = {
    bytes, sourceId: "s", expectedSha256: await sha256(bytes), semanticProfile: standardProfile,
    expectedProcessId: "Process_SequentialUserTask", version: 1,
  };
  await register(gateway, version);
  await gateway.startDefinitionVersion({ ...version, processInstanceId: hosting, initialVariables: [] });
  const observe = host.processes.observation.bind(host.processes);
  Object.defineProperty(host.processes, "observation", {
    value: async (workflowId: string) => Object.assign({}, await observe(workflowId), { openWaits }),
  });
  const work = new BpmnProcessWorkGateway(host);
  const request = { locator: work.canonicalLocator(hosting), hostingProcessInstanceId: hosting };

  const tasks = await work.observeOpenWork(request);
  assert.ok(tasks.status === ProcessWorkObservationStatus.Open);
  assert.deepEqual(tasks.openUserTasks.map((task) => task.id.elementId), ["Readable"]);
  assert.deepEqual(tasks.unsupportedTasks, [{ processInstanceId: hosting, elementId: "Assigned", reason: "assignee" }]);
  const detail = await work.readWorkDetail({ ...request, taskId: at("Assigned"), inputVariableNames: [] });
  assert.deepEqual(detail, { status: ProcessWorkDetailStatus.NotFound });

  const incidents = await new BpmnProcessOperationsGateway(host).observeIncidents(request);
  assert.ok(incidents.status === ProcessIncidentObservationStatus.Observed);
  assert.deepEqual(incidents.incidents.map(({ incident: { id: { effectId } } }) => effectId.elementId), ["Effect"]);
  assert.deepEqual(incidents.unsupportedIncidents, [{ processInstanceId: hosting, elementId: "Job", reason: "job" }]);
});
