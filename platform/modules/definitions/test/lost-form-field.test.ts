/** The deployment of a structured form whose field something else of its task writes over, with the real engine and projection. */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { projectHumanTaskCatalog } from "@bpmn-lean/platform-bpmn-definition-projection";
import { DefinitionDeploymentService, SqliteDefinitionRepository } from "@bpmn-lean/platform-definitions";
import type { ExactArtifactStore } from "@bpmn-lean/platform-definitions";
import { BpmnEngineGateway } from "@bpmn-lean/platform-engine-gateway";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";

const repositoryFile = async (path: string) => await readFile(new URL(`../../../../${path}`, import.meta.url), "utf8");
const profile = JSON.parse(await repositoryFile("profiles/bpmn-2.0.2/profile.json")) as Readonly<{ id: string; bpmn: Readonly<{ relationships: readonly string[] }> }>;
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
function platform(host: EngineHost = createMemoryEngineHostRuntime({ taskQueue: "lost-form-field", now: () => 1_000 }).host, refuses = true) {
  const content = new Map<string, Uint8Array>();
  const artifacts: ExactArtifactStore = {
    put: async ({ sha256, bytes }) => { content.set(sha256, Uint8Array.from(bytes)); return { status: "stored" }; },
    get: async (digest) => content.get(digest)?.slice() ?? null,
  };
  const engine = new BpmnEngineGateway({ maxSourceBytes: 1_048_576, parserDeadlineMs: 5_000, host, profileRelations: () => profile.bpmn.relationships });
  const definitions = new SqliteDefinitionRepository(":memory:");
  const service = new DefinitionDeploymentService(engine, artifacts, definitions, { project: refuses ? projectHumanTaskCatalog : () => ({ kind: "absent" }) });
  const deploy = async (source: string) => await service.deploy({
    bytes: new TextEncoder().encode(source), decisionFiles: [], sourceId: "review.bpmn", semanticProfile: profile.id, expectedSha256: undefined,
  });
  return { host, definitions, service, deploy };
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
