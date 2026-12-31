/** The deployment of a form with a field that nobody could read or no completion could bring, with the real engine and projection. */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { projectHumanTaskCatalog } from "@bpmn-lean/platform-bpmn-definition-projection";
import { DefinitionDeploymentService, SqliteDefinitionRepository } from "@bpmn-lean/platform-definitions";
import type { ExactArtifactStore } from "@bpmn-lean/platform-definitions";
import { BpmnEngineGateway } from "@bpmn-lean/platform-engine-gateway";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";

const repositoryFile = async (path: string) => await readFile(new URL(`../../../../${path}`, import.meta.url), "utf8");
const profileOf = async (id: string) => JSON.parse(await repositoryFile(`profiles/${id}/profile.json`)) as Readonly<{ id: string; bpmn: Readonly<{ relationships: readonly string[] }> }>;
const profile = await profileOf("bpmn-2.0.2");
const model = await repositoryFile("scenarios/expense-exception-review/process.bpmn");

/** The model with `source` copied to `target` behind every other copy. */
const copiedLast = (source: string, target: string, of = model) => of.replace("<bpmn:rendering ",
  `<bpmn:dataOutputAssociation id="Another"><bpmn:sourceRef>${source}</bpmn:sourceRef><bpmn:targetRef>${target}</bpmn:targetRef></bpmn:dataOutputAssociation>
      <bpmn:rendering `);
const written = (name: string, text: string) => model.replace("</bpmn:documentation>",
  `</bpmn:documentation>
      <bpmn:extensionElements><c7:inputOutput><c7:outputParameter name="${name}">${text}</c7:outputParameter></c7:inputOutput></bpmn:extensionElements>`);

type EngineHost = ReturnType<typeof createMemoryEngineHostRuntime>["host"];

/** A platform over `host`, or over an engine of its own; without `refuses` it reads no form, as one from before it could tell a lost field takes the file. */
function platform(host: EngineHost = createMemoryEngineHostRuntime({ taskQueue: "lost-form-field", now: () => 1_000 }).host, refuses = true, { id, bpmn: { relationships } } = profile) {
  const content = new Map<string, Uint8Array>();
  const artifacts: ExactArtifactStore = {
    put: async ({ sha256, bytes }) => { content.set(sha256, Uint8Array.from(bytes)); return { status: "stored" }; },
    get: async (digest) => content.get(digest)?.slice() ?? null,
  };
  const engine = new BpmnEngineGateway({ maxSourceBytes: 1_048_576, parserDeadlineMs: 5_000, host, profileRelations: () => relationships });
  const definitions = new SqliteDefinitionRepository(":memory:");
  const service = new DefinitionDeploymentService(engine, artifacts, definitions, { project: refuses ? projectHumanTaskCatalog : () => ({ kind: "absent" }) });
  const deploy = async (source: string) => await service.deploy({
    bytes: new TextEncoder().encode(source), decisionFiles: [], sourceId: "review.bpmn", semanticProfile: id, expectedSha256: undefined,
  });
  return { host, engine, definitions, service, deploy };
}

const processId = "Process_ExpenseExceptionReview";
const notKept = "platform.entryNotKept";

test("a form with a visible field that a later copy of its task writes over is refused with the field, the writer and the way out", async () => {
  const { deploy, definitions } = platform();
  assert.deepEqual((await deploy(model)).status, "deployed", "each field has an item of its own");
  const result = await deploy(copiedLast("costCenter", "Property_RiskFlags"));
  assert.equal(result.status, "rejected");
  assert.equal(result.diagnostics[0]?.code, "unsupportedHumanTaskCatalog");
  assert.match(result.diagnostics[0]?.evidence ?? "",
    /form of User Task ReviewException .*field riskFlags.* is lost.* the task copies costCenter to Property_RiskFlags after it\. Give the field one item of its own\./u);
  assert.deepEqual([...(await definitions.storedNumbers(processId)).all], [1]);
});

test("a field that keeps one of its two items is taken without a word", async () => {
  const second = copiedLast("requestReference", "Property_Second", model.replace("<bpmn:startEvent ", '<bpmn:property id="Property_Second"/>\n    <bpmn:startEvent '));
  const result = await platform().deploy(copiedLast("costCenter", "Property_RequestReference", second).replace('id="Another"', 'id="Before"'));
  assert.ok(result.status === "deployed", JSON.stringify(result.diagnostics));
  assert.deepEqual(result.notices, []);
});

test("a form with a field over whose item an output parameter writes is refused, unless the parameter passes the entry on", async () => {
  const result = await platform().deploy(written("Property_RequestReference", "fixed"));
  assert.equal(result.status, "rejected");
  assert.match(result.diagnostics[0]?.evidence ?? "",
    /has the field requestReference, .* is lost, because an output parameter of the task writes Property_RequestReference after it\. Remove the output parameter, or let it write another item\./u);
  const passedOn = await platform().deploy(written("Property_RequestReference", "${requestReference}"));
  assert.ok(passedOn.status === "deployed", JSON.stringify(passedOn.diagnostics));
  assert.deepEqual(passedOn.notices, []);
});

test("a parameter that computes with an entry is refused by the engine, so an entry written over is certainly lost beside a parameter too", async () => {
  const { diagnostics } = await platform().deploy(written("Property_RequestReference", "${requestReference.trim()}"));
  assert.deepEqual(diagnostics.map(({ code }) => code), ["mapping.expression"]);
});

test("a field that some action hides is refused like any other where a parameter writes over it, and so is the chosen action", async () => {
  for (const [item, told] of [["Property_ApprovedAmount", /has the field approvedAmount, and what a person enters there is lost,/u],
    ["Property_Resolution", /gives the chosen action to resolution, and that is lost,/u]] as const) {
    const { status, diagnostics } = await platform().deploy(written(item, "fixed"));
    assert.equal(status, "rejected");
    assert.match(diagnostics[0]?.evidence ?? "", told);
    assert.match(diagnostics[0]?.evidence ?? "", /Remove the output parameter, or let it write another item\.$/u);
  }
  const { diagnostics } = await platform().deploy(copiedLast("costCenter", "Property_Resolution"));
  assert.match(diagnostics[0]?.evidence ?? "", /the task copies costCenter to Property_Resolution after it\. Give the action one item of its own\.$/u);
});

test("a lost version whose form is refused by now comes back under its number, can be opened, and tells what its form loses", async () => {
  const source = copiedLast("costCenter", "Property_RiskFlags");
  const before = platform(undefined, false);
  assert.equal((await before.deploy(source)).status, "deployed");
  const { deploy, definitions, service } = platform(before.host);
  const result = await deploy(source);
  assert.ok(result.status === "deployed", JSON.stringify(result.diagnostics));
  assert.deepEqual(result.notices.map(({ code }) => code), [notKept, "platform.versionRestored"]);
  const catalog = await definitions.getHumanTaskCatalog({ processId, version: 1 });
  assert.equal(catalog?.tasks[0]?.elementId, "ReviewException");
  assert.deepEqual((await service.getNotices({ processId, version: 1 }))?.notices?.map(({ code }) => code), [notKept]);
  assert.equal((await deploy(source)).status, "rejected", "as a new version it is refused");
});

test("a form whose task has an output parameter that reads no Data Output is refused, and a task without a form tells it", async () => {
  const reading = written("Property_RequestReference", "${Other}");
  const { status, diagnostics } = await platform().deploy(reading);
  assert.equal(status, "rejected");
  assert.equal(diagnostics[0]?.evidence, "The form of User Task ReviewException could never be completed: the output parameter of the task for Property_RequestReference reads Other, which is no Data Output of the task, " +
    "and an output reads nothing else. Remove the output parameter, or let it read a Data Output.");
  const formless = await platform(undefined, false).deploy(reading);
  assert.ok(formless.status === "deployed", JSON.stringify(formless.diagnostics));
  assert.deepEqual(formless.notices.filter(({ code }) => code === "platform.entryNotDeclared").map(({ element, detail }) => [element, detail]), [["ReviewException",
    "its output parameter for Property_RequestReference reads Other, which is no Data Output of the task. Nobody can complete it in Tasks: the engine takes only a completion that brings a value for Other, which another program can send."]]);
});

const flow = (from: string, to: string, condition = "") => `<sequenceFlow id="${from}_${to}" sourceRef="${from}" targetRef="${to}">${condition}</sequenceFlow>`;
const extended = (inside: string) => inside === "" ? "" : `<extensionElements>${inside}</extensionElements>`;
const takes = (name: string, more = "") => `<camunda:inputOutput><camunda:inputParameter name="${name}">before</camunda:inputParameter>${more}</camunda:inputOutput>`;
/** `P` with the Sub-Process `Sub` that holds `T`, whose generated form asks for `name`; `sub`, `own` and `inTask` go into them. */
const generated = ({ name = "A", sub = "", own = "", inTask = "", leaving = "" }) => `<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" id="Definitions" targetNamespace="urn:generated"><process id="P" isExecutable="true"><startEvent id="Start"/><subProcess id="Sub">${sub}<startEvent id="In"/>
  <userTask id="T" camunda:candidateGroups="reviewers" ${leaving === "" ? "" : 'default="T_Out"'}>${extended(`<camunda:formData><camunda:formField id="${name}" type="string"/></camunda:formData>${own}`)}${inTask}</userTask>
  <endEvent id="Out"/>${flow("In", "T")}${flow("T", "Out")}${leaving}</subProcess><endEvent id="End"/>${flow("Start", "Sub")}${flow("Sub", "End")}</process></definitions>`;
const loop = (attributes: string, inside = "") => `<multiInstanceLoopCharacteristics isSequential="true" ${attributes}>${inside}</multiInstanceLoopCharacteristics>`;
const counting = loop("", '<loopCardinality xsi:type="tFormalExpression">3</loopCardinality>');

test("the notice of an entry that does not stay says where it ends and what can still use it, and says lost only where nothing can", async () => {
  const { deploy } = platform(undefined, true, await profileOf("cibseven-2.2.0"));
  const list = 'camunda:collection="items" camunda:elementVariable="A"';
  const reads = '<conditionExpression xsi:type="tFormalExpression">${A == \'anna\'}</conditionExpression>';
  const until = '<completionCondition xsi:type="tFormalExpression">${A == \'anna\'}</completionCondition>';
  const asked = `<endEvent id="Else"/>${flow("T", "Else", reads)}`;
  const input = "an input parameter of the task has the same name, and no output parameter of the task passes the value on";
  const inputThere = "an input parameter there has the same name, and no output parameter there passes the value on";
  for (const [model, told] of [
    [{ own: takes("A") }, `is lost, because ${input}.`],
    [{ own: takes("A"), leaving: asked }, `ends with the task, because ${input}; only the conditions on the flows leaving the task can still read it.`],
    [{ sub: extended(takes("A")) }, `ends with the Sub-Process Sub, because ${inputThere}; only steps inside it can use it.`],
    [{ sub: extended(takes("Kept")), own: takes("A", '<camunda:outputParameter name="Kept">${A}</camunda:outputParameter>') },
      "ends with the Sub-Process Sub, because an input parameter there has the name Kept, under which it is passed on, and no output parameter there passes the value on; only steps inside it can use it."],
    [{ inTask: loop(list) }, "is lost, because the loop of the task gives its element the same name."],
    [{ inTask: loop(list, until) }, "ends with that round of the task, because the loop of the task gives its element the same name; only the condition that ends the loop can still read it."],
    [{ sub: loop(list, until) }, "ends with that round of the Sub-Process Sub, because the loop there gives its element the same name; only steps inside that round and the condition that ends the loop can use it."],
  ] as const) {
    const result = await deploy(generated(model));
    assert.ok(result.status === "deployed", JSON.stringify(result.diagnostics));
    assert.deepEqual(result.notices.filter(({ code }) => code === notKept).map(({ detail }) => detail), [`what is entered for A ${told}`]);
  }
});

test("a form field named like a counter of a loop around it is refused with the field, the loop and the way out, and nowhere else", async () => {
  for (const id of ["cibseven-2.2.0", "cibseven-2.2.0-scope-chain"]) {
    const { deploy } = platform(undefined, true, await profileOf(id));
    for (const [model, holder] of [[{ inTask: counting }, "T"], [{ sub: counting }, "Sub"]] as const) {
      const { status, diagnostics } = await deploy(generated({ name: "loopCounter", ...model }));
      assert.equal(status, "rejected");
      assert.deepEqual(diagnostics, [{ code: "platform.fieldNamedLikeLoopCounter", element: "T", evidence: "User Task T: its form has the field loopCounter. " +
        `The loop of ${holder} counts under that name, and the engine takes no entry in its place, so the task can never be completed with the form. Give the field another name.` }]);
    }
    assert.equal((await deploy(generated({ name: "loopCounter" }))).status, "deployed", "no loop, no counter");
    assert.equal((await deploy(generated({ name: "loopCounter", sub: counting, own: takes("loopCounter") }))).status, "deployed", "the entry stays at the task");
  }
});

test("a lost version whose form names a counter comes back under its number and tells it", async () => {
  const cib = await profileOf("cibseven-2.2.0");
  const source = generated({ name: "loopCounter", sub: counting });
  const { engine, deploy } = platform(undefined, true, cib);
  const bytes = new TextEncoder().encode(source);
  await engine.registerDefinitionVersion({
    bytes, resources: [], sourceId: "review.bpmn", expectedSha256: createHash("sha256").update(bytes).digest("hex"), semanticProfile: cib.id, expectedProcessId: "P", version: 1,
  });
  const result = await deploy(source);
  assert.ok(result.status === "deployed", JSON.stringify(result.diagnostics));
  assert.deepEqual(result.notices.map(({ code }) => code), ["platform.fieldNamedLikeLoopCounter", "platform.versionRestored"]);
});
