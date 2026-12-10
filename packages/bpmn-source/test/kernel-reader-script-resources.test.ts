/**
 * The deployment's script resources the reader carries into the program (`Program.scriptResources`): CIB loads a script
 * named `deployment://<name>` from its deployment's resource of that name and decodes it as UTF-8
 * (`ResourceUtil.loadResourceContent`, `ResourceUtil.java:43-81`), while a name without a prefix or with `classpath://`
 * is a file of the engine's class path, which no deployment carries. The reader binds each named resource by its exact
 * bytes; admission still refuses every script that names a resource, so no evaluation reads one.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { test } from "node:test";

import { kernelProfileOptions, readKernelProgram, ReadRefusalCode } from "@bpmn-lean/bpmn-source";
import type { KernelRead } from "@bpmn-lean/bpmn-source";

type Json = Record<string, any>;

const sha256 = (bytes: Uint8Array): string => createHash("sha256").update(bytes).digest("hex");
const resource = (name: string, text: string | Uint8Array, digest?: string) => {
  const bytes = typeof text === "string" ? new TextEncoder().encode(text) : text;
  return { name, bytes, sha256: digest ?? sha256(bytes) };
};

async function read(tasks: string, resources: ReturnType<typeof resource>[]): Promise<KernelRead> {
  const xml = `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:t">
<bpmn:process id="P" isExecutable="true">${tasks}</bpmn:process></bpmn:definitions>`;
  return readKernelProgram({
    bytes: new TextEncoder().encode(xml), overlay: null, profile: "any-profile", limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 },
    resources,
  }, kernelProfileOptions([]));
}

const script = (id: string, name: string): string => `<bpmn:scriptTask id="${id}" scriptFormat="javascript" camunda:resource="${name}"/>`;

async function scriptResources(tasks: string, resources: ReturnType<typeof resource>[]): Promise<Json[]> {
  const result = await read(tasks, resources);
  assert.equal(result.kind, "read", JSON.stringify(result));
  return ((result as Extract<KernelRead, { kind: "read" }>).program as Json).scriptResources;
}

test("a deployment resource a script names with deployment:// is carried by name, digest and UTF-8 text, once", async () => {
  const total = resource("scripts/total.js", "total = a + b;");
  const carried = await scriptResources(script("A", "deployment://scripts/total.js") + script("B", "deployment://scripts/total.js"),
    [resource("logo.png", new Uint8Array([0x89, 0x50, 0xff])), total]);
  assert.deepEqual(carried, [{ name: "scripts/total.js", sourceSha256: total.sha256, text: "total = a + b;" }]);
});

test("a class-path script names no deployment resource, so none is carried", async () => {
  const total = resource("scripts/total.js", "total = a + b;");
  assert.deepEqual(await scriptResources(script("A", "scripts/total.js") + script("B", "classpath://scripts/total.js"), [total]), []);
});

test("a named resource whose bytes do not match their digest or are not UTF-8 is refused", async () => {
  const mismatch = await read(script("A", "deployment://a.js"), [resource("a.js", "x", "0".repeat(64))]);
  assert.equal(mismatch.kind === "refused" ? mismatch.code : mismatch.kind, ReadRefusalCode.SourceIdentityMismatch);
  const binary = await read(script("A", "deployment://a.js"), [resource("a.js", new Uint8Array([0xc3, 0x28]))]);
  assert.equal(binary.kind === "refused" ? binary.code : binary.kind, ReadRefusalCode.SourceEncoding);
});

test("a condition's and a structured parameter's deployment resources are carried too", async () => {
  const condition = resource("conditions/ok.js", "ok");
  const parameter = resource("parameters/p.js", "1");
  const carried = await scriptResources(`<bpmn:startEvent id="S"/><bpmn:exclusiveGateway id="G"/><bpmn:endEvent id="E"/>
<bpmn:userTask id="U"><bpmn:extensionElements><camunda:inputOutput><camunda:inputParameter name="x">
<camunda:script scriptFormat="javascript" resource="deployment://parameters/p.js"/></camunda:inputParameter></camunda:inputOutput>
</bpmn:extensionElements></bpmn:userTask>
<bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="G"/><bpmn:sequenceFlow id="f2" sourceRef="G" targetRef="U">
<bpmn:conditionExpression xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" xsi:type="bpmn:tFormalExpression" language="javascript" camunda:resource="deployment://conditions/ok.js"/>
</bpmn:sequenceFlow><bpmn:sequenceFlow id="f3" sourceRef="U" targetRef="E"/>`, [parameter, condition]);
  assert.deepEqual(carried.map((entry) => entry.name), ["conditions/ok.js", "parameters/p.js"]);
});
