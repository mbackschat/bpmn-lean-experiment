/**
 * A deploying document compiles against its population: the host does not assemble another deployment's processes
 * into a program, so a Call that only such a process answers is the host's restriction, while a Call nothing answers
 * stays the kernel's refusal.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionCompilationStatus,
  compileBpmnDefinition,
  compileDefinitionForDeployment,
  engineCrossDeploymentCallCode,
  registerEngineDeployment,
  EngineDeploymentStatus,
  type EngineDiagnostic,
} from "@bpmn-lean/engine-api";
import { compileCaller } from "@bpmn-lean/engine-api/testing";

import { cibProfile, limits, sha256, standardProfile, testHost, type TestHost } from "./support.ts";

const definitions = (body: string): Uint8Array => new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  id="Definitions" targetNamespace="urn:calls">${body}</bpmn:definitions>`);

const callee = definitions(`<bpmn:process id="Callee" isExecutable="true">
  <bpmn:startEvent id="Start"/><bpmn:endEvent id="End"/><bpmn:sequenceFlow id="f" sourceRef="Start" targetRef="End"/>
</bpmn:process>`);

const caller = (calledElement: string): Uint8Array => definitions(`<bpmn:process id="Caller" isExecutable="true">
  <bpmn:startEvent id="Start"/><bpmn:callActivity id="Call" calledElement="${calledElement}"/><bpmn:endEvent id="End"/>
  <bpmn:sequenceFlow id="f1" sourceRef="Start" targetRef="Call"/><bpmn:sequenceFlow id="f2" sourceRef="Call" targetRef="End"/>
</bpmn:process>`);

async function withCallee(): Promise<TestHost> {
  const host = testHost();
  const registered = await registerEngineDeployment({
    host, bytes: callee, sourceId: "callee", expectedSha256: await sha256(callee), profile: standardProfile,
    expectedProcessId: "Callee", version: 1, limits,
  });
  assert.equal(registered.status, EngineDeploymentStatus.Registered);
  return host;
}

async function refusalOf(host: TestHost, bytes: Uint8Array, profile = standardProfile): Promise<EngineDiagnostic | null> {
  const result = await compileDefinitionForDeployment({ host, bytes, sourceId: "caller", profile, limits });
  return result.status === EngineDefinitionCompilationStatus.Rejected ? result.diagnostics[0] : null;
}
const codeOf = async (host: TestHost, bytes: Uint8Array): Promise<string | null> => (await refusalOf(host, bytes))?.code ?? null;
const evidenceOf = async (host: TestHost, bytes: Uint8Array): Promise<string | null> => (await refusalOf(host, bytes))?.evidence ?? null;

test("a Call that only another registered deployment's process answers is the host's cross-deployment refusal", async () => {
  const host = await withCallee();
  const result = await compileDefinitionForDeployment({ host, bytes: caller("Callee"), sourceId: "caller", profile: standardProfile, limits });
  assert.equal(result.status, EngineDefinitionCompilationStatus.Rejected);
  if (result.status !== EngineDefinitionCompilationStatus.Rejected) return;
  assert.equal(result.diagnostics[0].code, engineCrossDeploymentCallCode);
  assert.equal(engineCrossDeploymentCallCode, "host.call.crossDeployment");
  assert.equal(result.diagnostics[0].element, null);
});

test("a Call that no deployment's process answers keeps the kernel's calledProcessMissing", async () => {
  assert.equal(await codeOf(await withCallee(), caller("Nowhere")), "work.call.calledProcessMissing");
  assert.equal(await codeOf(testHost(), caller("Callee")), "work.call.calledProcessMissing",
    "with nothing registered, no other deployment answers the Call");
});

test("a Call that only a deployment Temporal no longer holds would answer tells which one is lost", async () => {
  const host = await withCallee();
  assert.equal(await codeOf(host, caller("Callee")), engineCrossDeploymentCallCode);
  const lost: TestHost = { ...host, population: { ...host.population, registered: async () => null } };
  assert.equal(await evidenceOf(lost, caller("Callee")), "The engine no longer has `Callee` version 1. Deploy `Callee` again, then `Caller`.");
});

test("a document admitted on its own compiles for deployment as it compiles alone", async () => {
  const host = await withCallee();
  const alone = await compileBpmnDefinition({ bytes: callee, sourceId: "callee-again", profile: standardProfile, limits });
  assert.deepEqual(
    await compileDefinitionForDeployment({ host, bytes: callee, sourceId: "callee-again", profile: standardProfile, limits }), { ...alone, unbound: [] });
});

test("a Call binding another registered deployment's root by its version tag is the host's cross-deployment refusal", async () => {
  const profile = await cibProfile();
  const tagged = definitions(`<bpmn:process id="Callee" isExecutable="true" camunda:versionTag="t1">
  <bpmn:startEvent id="Start"/><bpmn:endEvent id="End"/><bpmn:sequenceFlow id="f" sourceRef="Start" targetRef="End"/>
</bpmn:process>`);
  const host = testHost();
  const registered = await registerEngineDeployment({
    host, bytes: tagged, sourceId: "callee", expectedSha256: await sha256(tagged), profile, expectedProcessId: "Callee", version: 1, limits,
  });
  assert.equal(registered.status, EngineDeploymentStatus.Registered);
  const byTag = (tag: string): Uint8Array => definitions(`<bpmn:process id="Caller" isExecutable="true">
  <bpmn:startEvent id="Start"/>
  <bpmn:callActivity id="Call" calledElement="Callee" camunda:calledElementBinding="versionTag" camunda:calledElementVersionTag="${tag}"/>
  <bpmn:endEvent id="End"/>
  <bpmn:sequenceFlow id="f1" sourceRef="Start" targetRef="Call"/><bpmn:sequenceFlow id="f2" sourceRef="Call" targetRef="End"/>
</bpmn:process>`);
  const codeUnder = async (bytes: Uint8Array): Promise<string | null> => {
    const result = await compileDefinitionForDeployment({ host, bytes, sourceId: "caller", profile, limits });
    return result.status === EngineDefinitionCompilationStatus.Rejected ? result.diagnostics[0].code : null;
  };
  assert.equal(await codeUnder(byTag("t1")), engineCrossDeploymentCallCode);
  assert.equal((await refusalOf(host, byTag("t2"), profile))?.evidence,
    "`Caller` calls a fixed version of `Callee`. The engine can only call the newest one of another file. Set the binding to `latest`.");
});

test("a program over the host's byte bound is refused by its size, whatever admission would say of it", async () => {
  const tasks = Array.from({ length: 400 }, (_entry, index) => `Task_${String(index + 1)}`);
  const row = (calledElement: string | null): Uint8Array => {
    const steps = ["Start", ...tasks, ...(calledElement === null ? [] : ["Call"]), "End"];
    return definitions(`<bpmn:process id="Row" isExecutable="true"><bpmn:startEvent id="Start"/><bpmn:endEvent id="End"/>` +
      tasks.map((id) => `<bpmn:userTask id="${id}"/>`).join("") + (calledElement === null ? "" : `<bpmn:callActivity id="Call" calledElement="${calledElement}"/>`) +
      steps.slice(1).map((id, index) => `<bpmn:sequenceFlow id="f${String(index)}" sourceRef="${String(steps[index])}" targetRef="${id}"/>`).join("") + "</bpmn:process>");
  };
  const host = testHost();
  for (const [bytes, told] of [[row(null), "a sound model"], [row("Nowhere"), "a model whose Call nothing answers"]] as const) {
    assert.equal(await codeOf(host, bytes), "host.capacity.program", told);
    const registered = await registerEngineDeployment({
      host, bytes, sourceId: "row", expectedSha256: await sha256(bytes), profile: standardProfile, expectedProcessId: "Row", version: 1, limits,
    });
    assert.equal(registered.status, EngineDeploymentStatus.Unproducible, told);
    assert.equal("failure" in registered && registered.failure.code, "host.capacity.program", told);
  }
});

test("a caller compiles as unbound where nothing but the called process is wrong, and with its own refusals first where there are any", async () => {
  const compiled = async (host: TestHost, bytes: Uint8Array) => await compileCaller({ host, bytes, sourceId: "caller", profile: standardProfile, limits });
  const missing = { code: "work.call.calledProcessMissing", evidence: "`Caller` calls the process `Callee`, which is not deployed. Deploy `Callee` first, then `Caller` again.", curedBy: ["Callee"] };
  const alone = await compiled(testHost(), caller("Callee"));
  assert.ok(alone.status === EngineDefinitionCompilationStatus.Accepted);
  assert.deepEqual([alone.calledElsewhere, alone.unbound], [["Callee"], [missing]]);
  const fixed = new TextEncoder().encode(new TextDecoder().decode(caller("Callee")).replace(`calledElement="Callee"`, `calledElement="Callee" camunda:calledElementBinding="deployment"`));
  const own = await compileCaller({ host: testHost(), bytes: fixed, sourceId: "caller", profile: await cibProfile(), limits });
  assert.equal(own.status, EngineDefinitionCompilationStatus.Rejected, "no called process on its way makes it a version");
  const bound = await compiled(await withCallee(), caller("Callee"));
  assert.ok(bound.status === EngineDefinitionCompilationStatus.Accepted);
  assert.deepEqual([bound.calledElsewhere, bound.unbound], [["Callee"], []]);
  const unsound = new TextEncoder().encode(new TextDecoder().decode(caller("Callee")).replace("<bpmn:endEvent id=\"End\"/>",
    "<bpmn:endEvent id=\"End\"/><bpmn:callActivity id=\"Loop\" calledElement=\"Caller\"/>"));
  const refused = await compiled(testHost(), unsound);
  assert.ok(refused.status === EngineDefinitionCompilationStatus.Rejected);
  assert.deepEqual(refused.diagnostics.map(({ code }) => code), ["work.call.rootProcess", missing.code]);
});

test("a Call to an older version of a process that its own file declares is told so", async () => {
  const both = (binding: string): Uint8Array => new TextEncoder().encode(new TextDecoder().decode(caller("Callee")).replace(`calledElement="Callee"`, `calledElement="Callee" ${binding}`)
    .replace("</bpmn:definitions>", `<bpmn:process id="Callee" isExecutable="true"><bpmn:startEvent id="S2"/></bpmn:process></bpmn:definitions>`));
  const told = async (binding: string) => await refusalOf(await withCallee(), both(binding), await cibProfile());
  const rest = "and its own file contains a newer `Callee`. An older version is not available to a caller that carries a newer one. Set the binding to `latest` to call the one in the file.";
  assert.equal((await told(`camunda:calledElementBinding="version" camunda:calledElementVersion="2"`))?.evidence, `\`Caller\` calls version 2 of \`Callee\`, ${rest}`);
  assert.equal((await told(`camunda:calledElementBinding="versionTag" camunda:calledElementVersionTag="stable"`))?.evidence,
    `\`Caller\` calls \`Callee\` with the tag \`stable\`, ${rest}`);
});
