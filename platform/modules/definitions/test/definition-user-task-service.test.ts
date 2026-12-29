/** How often a stored version is compiled for what it says of its tasks. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { DefinitionUserTaskService } from "@bpmn-lean/platform-definitions";
import { BpmnDefinitionUserTaskGateway } from "@bpmn-lean/platform-engine-gateway";

import { decisionPlatform, profile, text } from "./support/decision-file-platform.ts";

const model = text(`<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:tasks">
  <bpmn:process id="P" isExecutable="true"><bpmn:startEvent id="S"/><bpmn:userTask id="A" camunda:candidateGroups="reviewers"/><bpmn:userTask id="B"/>
  <bpmn:sequenceFlow id="F" sourceRef="S" targetRef="A"/><bpmn:sequenceFlow id="G" sourceRef="A" targetRef="B"/></bpmn:process></bpmn:definitions>`);

test("a stored version is compiled once for all readings of its tasks, and again only after a failure", async () => {
  const { deployment, artifacts, definitions, context } = decisionPlatform();
  const deployed = await deployment.deploy({ bytes: model, decisionFiles: [], sourceId: "p", semanticProfile: profile.id, expectedSha256: undefined, asVersion: null });
  assert.equal(deployed.status, "deployed", JSON.stringify(deployed.diagnostics));
  const gateway = new BpmnDefinitionUserTaskGateway(context);
  let compiled = 0;
  let failing = true;
  const service = new DefinitionUserTaskService({ repository: definitions, artifacts, host: {
    describeUserTasks: async (request) => {
      compiled += 1;
      if (failing) throw new Error("the parser was too slow");
      return await gateway.describeUserTasks(request);
    },
  } });
  const version = { processId: "P", version: 1 };
  await assert.rejects(service.userTask(version, "A"), /too slow/u);
  failing = false;
  const [task, other, none] = await Promise.all(["A", "B", "S"].map(async (id) => await service.userTask(version, id)));
  assert.deepEqual([task, other, none], [
    { elementId: "A", namesGroup: true, expectedEntries: null }, { elementId: "B", namesGroup: false, expectedEntries: null }, null,
  ]);
  assert.equal(compiled, 2);
  await assert.rejects(service.userTask({ processId: "P", version: 2 }, "A"), /not stored/u);
});
