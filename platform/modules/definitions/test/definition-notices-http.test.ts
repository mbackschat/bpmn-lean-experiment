/** The notices of a stored version over HTTP: those its deployment answered, read again from its retained files. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeDefinitionDeployResult, decodeDefinitionNoticesResponse, DefinitionDeployStatus, definitionNoticesPath } from "@bpmn-lean/platform-contracts";
import { unexpectedInternalFailure } from "@bpmn-lean/platform-contracts/testing";
import { DefinitionHttpRoutes } from "@bpmn-lean/platform-definitions";

import { decisionPlatform, files, profile, ruleProcess, sha256, text } from "./support/decision-file-platform.ts";

/** Two repetitions of `Review` are to collect their results in the list `Results`, which `Report` reads. */
const collecting = text(`<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:t">
<process id="Collect" isExecutable="true"><dataObject id="Results" isCollection="true"/><dataObjectReference id="R" dataObjectRef="Results"/>
<startEvent id="S"/><sequenceFlow id="F1" sourceRef="S" targetRef="Review"/>
<userTask id="Review"><ioSpecification id="IO"><dataOutput id="Out" isCollection="true"/><dataOutput id="One"/><inputSet id="IS"/>
<outputSet id="OS"><dataOutputRefs>Out</dataOutputRefs><dataOutputRefs>One</dataOutputRefs></outputSet></ioSpecification>
<dataOutputAssociation id="A1"><sourceRef>Out</sourceRef><targetRef>R</targetRef></dataOutputAssociation>
<dataOutputAssociation id="A2"><sourceRef>One</sourceRef><targetRef>Item</targetRef></dataOutputAssociation>
<multiInstanceLoopCharacteristics><loopCardinality>2</loopCardinality><loopDataOutputRef>Out</loopDataOutputRef><outputDataItem id="Item"/></multiInstanceLoopCharacteristics></userTask>
<sequenceFlow id="F2" sourceRef="Review" targetRef="Report"/>
<userTask id="Report"><extensionElements><camunda:inputOutput><camunda:inputParameter name="all">\${Results}</camunda:inputParameter></camunda:inputOutput></extensionElements></userTask>
<sequenceFlow id="F3" sourceRef="Report" targetRef="E"/><endEvent id="E"/></process></definitions>`);

const expected = [
  { code: "reader.outputCollectionIgnored", element: "Review", detail: "Results" },
  { code: "reader.ignoredCollectionNamed", element: "Report", detail: "Results" },
  { code: "platform.taskWithoutGroup", element: "Review", detail: "candidateGroups" },
  { code: "platform.taskWithoutGroup", element: "Report", detail: "candidateGroups" },
];

function server() {
  const own = decisionPlatform();
  const routes = new DefinitionHttpRoutes(own.deployment, own.starts, { maxSourceBytes: 1_048_576, reportInternalFailure: unexpectedInternalFailure });
  const ask = async (path: string, init?: RequestInit) =>
    await routes.handle(new Request(`http://test${path}`, init)) ?? assert.fail(`no route for ${path}`);
  return { ...own, ask };
}

test("a version tells later what its deployment told of a list that no repetition fills and of tasks without a group", async () => {
  const { ask } = server();
  const answer = await ask(`/api/v1/definitions?${new URLSearchParams({ sourceId: "s", semanticProfile: profile.id }).toString()}`,
    { method: "POST", body: Uint8Array.from(collecting), headers: { "content-type": "application/xml" } });
  assert.equal(answer.status, 201, await answer.clone().text());
  const deployed = decodeDefinitionDeployResult(await answer.json());
  assert.ok(deployed.status === DefinitionDeployStatus.Deployed);
  assert.deepEqual(deployed.notices, expected);
  const later = await ask(definitionNoticesPath("Collect", 1));
  assert.equal(later.status, 200);
  assert.deepEqual(decodeDefinitionNoticesResponse(await later.json()), { processId: "Collect", version: 1, notices: expected });
});

test("a version compiled with its DMN files has no notice, and one the engine no longer accepts says that none can be told", async () => {
  const { ask, deploy, definitions, artifacts } = server();
  await deploy(ruleProcess("P"), files);
  assert.deepEqual(await (await ask(definitionNoticesPath("P", 1))).json(), { processId: "P", version: 1, notices: [] });

  const refused = text("<definitions xmlns=\"http://www.omg.org/spec/BPMN/20100524/MODEL\" id=\"D\" targetNamespace=\"urn:t\"/>");
  const digest = sha256(refused);
  await artifacts.put({ sha256: digest, bytes: refused });
  await definitions.allocateNext({ processId: "Old", semanticProfile: profile.id, sourceOverlay: null, startCapabilities: { messageStarts: [], timerStarts: [] },
    source: { kind: "bpmnSource", id: "s", sha256: digest, byteLength: refused.byteLength, declaredEncoding: null, decodedAs: "UTF-8" } }, null, []);
  assert.deepEqual(await (await ask(definitionNoticesPath("Old", 1))).json(), { processId: "Old", version: 1, notices: null });
});

test("the notices of an unknown version are not found, and nothing else is asked of them", async () => {
  const { ask } = server();
  assert.equal((await ask(definitionNoticesPath("P", 1))).status, 404);
  assert.equal((await ask(definitionNoticesPath("P", 1), { method: "PUT" })).status, 405);
  assert.equal((await ask(`${definitionNoticesPath("P", 1)}?a=b`)).status, 400);
});
