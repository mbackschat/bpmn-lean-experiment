/** How often a stored version is compiled for what it says of its tasks. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { DefinitionUserTaskService } from "@bpmn-lean/platform-definitions";
import { BpmnDefinitionUserTaskGateway } from "@bpmn-lean/platform-engine-gateway";

import { decisionPlatform, profile, text } from "./support/decision-file-platform.ts";

const model = text(`<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:tasks">
  <bpmn:process id="P" isExecutable="true"><bpmn:startEvent id="S"/><bpmn:userTask id="A" camunda:candidateGroups="reviewers"/><bpmn:userTask id="B"/>
  <bpmn:sequenceFlow id="F" sourceRef="S" targetRef="A"/><bpmn:sequenceFlow id="G" sourceRef="A" targetRef="B"/></bpmn:process></bpmn:definitions>`);

test("a stored version is compiled once for all readings of its tasks, and one that does not compile not again for ten minutes", async () => {
  const { deployment, artifacts, definitions, context } = decisionPlatform();
  const deployed = await deployment.deploy({ bytes: model, decisionFiles: [], sourceId: "p", semanticProfile: profile.id, expectedSha256: undefined, asVersion: null });
  assert.equal(deployed.status, "deployed", JSON.stringify(deployed.diagnostics));
  const gateway = new BpmnDefinitionUserTaskGateway(context);
  const told: string[] = [];
  let [compiled, nowMs, failing, stored] = [0, 0, true, false];
  const repository = {
    get: async (reference: Parameters<typeof definitions.get>[0]) => {
      if (!stored) throw new Error("no database now");
      return await definitions.get(reference);
    },
    decisionFiles: definitions.decisionFiles.bind(definitions),
  };
  const service = new DefinitionUserTaskService({ repository, artifacts, nowMs: () => nowMs, reportFailure: (error) => { told.push((error as Error).message); }, host: {
    describeUserTasks: async (request) => {
      compiled += 1;
      if (failing) throw new Error("compiles no longer");
      return await gateway.describeUserTasks(request);
    },
  } });
  const version = { processId: "P", version: 1 };
  assert.equal(await service.userTask(version, "A"), null);
  stored = true;
  assert.deepEqual(await Promise.all([service.userTask(version, "A"), service.userTask(version, "B")]), [null, null]);
  failing = false;
  nowMs = 10 * 60_000 - 1;
  assert.equal(await service.userTask(version, "A"), null);
  assert.deepEqual([compiled, told], [1, ["no database now", "compiles no longer"]]);
  nowMs += 1;
  assert.deepEqual(await Promise.all(["A", "B", "S"].map(async (id) => await service.userTask(version, id))), [
    { elementId: "A", claimHindrance: null, namesNoGroup: false, namesPerson: false, expectedEntries: null, lostEntries: [], counterFields: [], undeclaredReads: [] },
    { elementId: "B", claimHindrance: null, namesNoGroup: true, namesPerson: false, expectedEntries: null, lostEntries: [], counterFields: [], undeclaredReads: [] }, null,
  ]);
  nowMs *= 1_000;
  await service.userTask(version, "A");
  assert.equal(compiled, 2);
  assert.equal(await service.userTask({ processId: "P", version: 2 }, "A"), null);
  assert.match(told[2] ?? "", /not stored/u);
});
