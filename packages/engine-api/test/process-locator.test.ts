/**
 * An instance locator names one process instance. A definition's identity is none, in whatever form a caller may hold it:
 * every operation that takes a locator refuses it before it asks the host.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionCompilationStatus,
  EngineIncidentObservationStatus,
  EngineIncidentOperationKind,
  EngineOpenWorkStatus,
  EnginePublicationStatus,
  compileBpmnDefinition,
  completeWork,
  engineDeploymentRequestId,
  engineProcessLocatorForWorkflowId,
  observeEngineProcessExecution,
  observeEngineProcessFlowNodeOccurrences,
  observeEngineProcessIncidents,
  observeOpenWork,
  parseEngineProcessLocator,
  readWorkDetail,
  submitEngineIncidentOperation,
  type EngineProcessLocator,
} from "@bpmn-lean/engine-api";

import { cibProfile, deployed, limits, scenarioBytes, sha256, testHost } from "./support.ts";

const path = "open-rows/signal-broadcast-population/shift-awaiting.bpmn";
const bytes = await scenarioBytes(path);
const profile = await cibProfile();
const compiled = await compileBpmnDefinition({ bytes, sourceId: path, profile, limits });
if (compiled.status !== EngineDefinitionCompilationStatus.Accepted) throw new Error(`not admitted: ${compiled.diagnostics[0].code}`);
const definition = { ...compiled.definition, ref: { ...compiled.definition.ref, version: 1 } };

test("every operation on an instance refuses a definition's identity in place of a locator, before it asks the host", async () => {
  const unasked = new Proxy({}, { get: (_, name) => { throw new Error(`the host was asked for ${String(name)}`); } });
  const host = { ...testHost(), processes: unasked as ReturnType<typeof testHost>["processes"] };
  const occurrence = { processInstanceId: "instance", elementId: "ReconcileTill", activation: 1 };
  for (const identity of [engineDeploymentRequestId(definition), definition.ref.definitionKey, definition.ref.sha256, JSON.stringify(definition), definition]) {
    const locator = identity as unknown as EngineProcessLocator;
    const instance = { host, locator, hostingProcessInstanceId: "instance" };
    const page = { host, locator, definition, processInstanceId: "instance", afterRevision: 0 };
    const operations: Readonly<Record<string, () => unknown>> = {
      parse: () => parseEngineProcessLocator(identity as string),
      work: () => observeOpenWork(instance),
      detail: () => readWorkDetail({ ...instance, taskId: occurrence, inputVariableNames: [] }),
      completion: () => completeWork({ ...instance, completion: { commandId: "completion", taskId: occurrence, values: [] } }, Infinity),
      incidents: () => observeEngineProcessIncidents(instance),
      operation: () => submitEngineIncidentOperation({ ...instance, operation: {
        kind: EngineIncidentOperationKind.CancelIncidentProcess, commandId: "cancel", incident: { occurrence, generation: 1 } } }, Infinity),
      execution: () => observeEngineProcessExecution(page),
      occurrences: () => observeEngineProcessFlowNodeOccurrences(page),
    };
    for (const [name, operation] of Object.entries(operations)) {
      await assert.rejects(async () => operation(), { name: "TypeError", message: "Engine process locator is not a canonical token" }, name);
    }
  }
});

test("a locator made of a deployed definition's registration names no instance", async () => {
  const host = testHost();
  await deployed({ host, bytes, sourceId: path, expectedSha256: await sha256(bytes), profile,
    expectedProcessId: definition.ref.definitionKey, version: 1, limits });
  const locator = engineProcessLocatorForWorkflowId(engineDeploymentRequestId(definition));
  const instance = { host, locator, hostingProcessInstanceId: definition.ref.definitionKey };
  assert.equal((await observeOpenWork(instance)).status, EngineOpenWorkStatus.Unknown);
  assert.equal((await observeEngineProcessIncidents(instance)).status, EngineIncidentObservationStatus.Unknown);
  assert.equal((await observeEngineProcessExecution({ host, locator, definition, processInstanceId: definition.ref.definitionKey, afterRevision: 0 })).status,
    EnginePublicationStatus.Unknown);
});
