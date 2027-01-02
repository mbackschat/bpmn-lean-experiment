/** The notices of a stored version over HTTP: those its deployment answered, read again from its retained files. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeDefinitionDeployResult, decodeDefinitionNoticesResponse, DefinitionDeployStatus, definitionNoticesPath } from "@bpmn-lean/platform-contracts";
import { unexpectedInternalFailure } from "@bpmn-lean/platform-contracts/testing";
import { DefinitionHttpRoutes } from "@bpmn-lean/platform-definitions";
import { DefinitionCompilationStatus } from "@bpmn-lean/platform-engine-gateway";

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
  const routes = new DefinitionHttpRoutes(own.deployment, own.starts, { operator: () => ({ actorId: "olga" }), maxSourceBytes: 1_048_576, reportInternalFailure: unexpectedInternalFailure });
  const ask = async (path: string, init?: RequestInit) =>
    await routes.handle(new Request(`http://test${path}`, init)) ?? assert.fail(`no route for ${path}`);
  return { ...own, ask };
}

async function deployCollecting({ ask }: ReturnType<typeof server>) {
  const answer = await ask(`/api/v1/definitions?${new URLSearchParams({ sourceId: "s", semanticProfile: profile.id }).toString()}`,
    { method: "POST", body: Uint8Array.from(collecting), headers: { "content-type": "application/xml" } });
  assert.equal(answer.status, 201, await answer.clone().text());
  return decodeDefinitionDeployResult(await answer.json());
}

test("a version tells later what its deployment told of a list that no repetition fills and of tasks without a group", async () => {
  const platform = server();
  const { ask } = platform;
  const deployed = await deployCollecting(platform);
  assert.ok(deployed.status === DefinitionDeployStatus.Deployed);
  assert.deepEqual(deployed.notices, expected);
  const later = await ask(definitionNoticesPath("Collect", 1));
  assert.equal(later.status, 200);
  assert.deepEqual(decodeDefinitionNoticesResponse(await later.json()), { processId: "Collect", version: 1, notices: expected, historyDays: { kind: "none" } });
});

test("a Manual Task with two retry cycles deploys as in CIB, and its version tells that neither counts", async () => {
  const { ask } = server();
  const cycles = ["R1/PT1M", "${cycle}"].map((cycle) => `<camunda:failedJobRetryTimeCycle>${cycle}</camunda:failedJobRetryTimeCycle>`).join("");
  const model = (kind: string) => Uint8Array.from(text(`<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:t">
<process id="Pack" isExecutable="true"><startEvent id="S"/><sequenceFlow id="F1" sourceRef="S" targetRef="Wrap"/>
<${kind} id="Wrap" camunda:asyncAfter="true"><extensionElements>${cycles}</extensionElements></${kind}>
<sequenceFlow id="F2" sourceRef="Wrap" targetRef="E"/><endEvent id="E"/></process></definitions>`));
  const deploy = (kind: string) => ask(`/api/v1/definitions?${new URLSearchParams({ sourceId: "s", semanticProfile: profile.id }).toString()}`,
    { method: "POST", body: model(kind), headers: { "content-type": "application/xml" } });
  assert.match(await (await deploy("task")).text(), /job\.retryCycleRepeated/u, "CIB refuses a second cycle at a task whose cycle it reads");
  const deployed = await deploy("manualTask");
  assert.equal(deployed.status, 201, await deployed.clone().text());
  const notices = [{ code: "reader.retryCycleIgnored", element: "Wrap", detail: "R1/PT1M" }];
  assert.deepEqual(decodeDefinitionNoticesResponse(await (await ask(definitionNoticesPath("Pack", 1))).json()), { processId: "Pack", version: 1, notices, historyDays: { kind: "none" } });
});

test("a version that the engine holds otherwise than it reads the files now says so beside its notices", async (context) => {
  const platform = server();
  await deployCollecting(platform);
  const read = platform.engine.readDefinitionNotices.bind(platform.engine);
  const asked: unknown[] = [];
  context.mock.method(platform.engine, "readDefinitionNotices", async (request: Parameters<typeof read>[0], version?: number) => {
    asked.push(version);
    return { ...(await read(request, version))!, isRegisteredOtherwise: true };
  });
  const answer = decodeDefinitionNoticesResponse(await (await platform.ask(definitionNoticesPath("Collect", 1))).json());
  assert.deepEqual([answer, asked], [{ processId: "Collect", version: 1, notices: expected, historyDays: { kind: "none" }, isRegisteredOtherwise: true }, [1]]);
  assert.throws(() => decodeDefinitionNoticesResponse({ ...answer, isRegisteredOtherwise: false }), TypeError);
});

test("an engine that gives no verdict on the model, because it is busy or slow, keeps no notice back", async (context) => {
  const platform = server();
  await deployCollecting(platform);
  const checks = context.mock.method(platform.engine, "compileDefinition", async () => ({
    status: DefinitionCompilationStatus.Rejected, definition: undefined, diagnostics: [{ code: "host.admission.noVerdict", element: null, evidence: "busy" }],
    source: { kind: "bpmnSource" as const, id: "s", sha256: sha256(collecting), byteLength: collecting.byteLength, declaredEncoding: "UTF-8", decodedAs: "UTF-8" },
  }));
  assert.deepEqual(await (await platform.ask(definitionNoticesPath("Collect", 1))).json(), { processId: "Collect", version: 1, notices: expected, historyDays: { kind: "none" } });
  assert.equal(checks.mock.callCount(), 0, "nothing waits for a check whose answer the notices do not need");
});

test("a version compiled with its DMN files has no notice, and one the engine no longer accepts says that none can be told", async () => {
  const { ask, deploy, definitions, artifacts } = server();
  await deploy(ruleProcess("P"), files);
  assert.deepEqual(await (await ask(definitionNoticesPath("P", 1))).json(), { processId: "P", version: 1, notices: [], historyDays: { kind: "none" } });

  const refused = text("<definitions xmlns=\"http://www.omg.org/spec/BPMN/20100524/MODEL\" id=\"D\" targetNamespace=\"urn:t\"/>");
  const digest = sha256(refused);
  await artifacts.put({ sha256: digest, bytes: refused });
  await definitions.allocateNext({ processId: "Old", semanticProfile: profile.id, sourceOverlay: null, startCapabilities: { messageStarts: [], timerStarts: [] },
    source: { kind: "bpmnSource", id: "s", sha256: digest, byteLength: refused.byteLength, declaredEncoding: null, decodedAs: "UTF-8" } }, null, []);
  assert.deepEqual(await (await ask(definitionNoticesPath("Old", 1))).json(), { processId: "Old", version: 1, notices: null, historyDays: { kind: "notRead" } });
});

test("the notices of an unknown version are not found, and nothing else is asked of them", async () => {
  const { ask } = server();
  assert.equal((await ask(definitionNoticesPath("P", 1))).status, 404);
  assert.equal((await ask(definitionNoticesPath("P", 1), { method: "PUT" })).status, 405);
  assert.equal((await ask(`${definitionNoticesPath("P", 1)}?a=b`)).status, 400);
});
