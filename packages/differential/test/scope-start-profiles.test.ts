/**
 * A Sub-Process or Transaction without a start Event under each profile (`ScopeStart`, CIB-LIM-0024). BPMN 2.0.2
 * §13.3.4 lets such a Scope begin its Activities without incoming flow, which the standards profile runs. CIB Seven
 * `2.2.0` refuses deploying a Sub-Process without a start Event (`BpmnParse.java:967-968`) and fails entering such a
 * Transaction (`SubProcessActivityBehavior.java:41-43`), so the cibseven profiles refuse both at admission. Each model
 * is read from BPMN under the profile's own relations, so the selection, not a hand-set option, is under test. A Scope
 * that holds an End Event needs a start Event under every profile: "If there is an End Event, then there MUST be at
 * least one Start Event" at each process level (§10.5.2, `BPMN-2.0.2.md:7302`, `:7294`).
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { test } from "node:test";

import { decodeProgram, step, stimulusFromJson, valuesOf } from "../../kernel/test/lean-paired.ts";

import { catalogProfile, kernelAdmission, profilesSelecting, readCaseSource } from "./kernel-program.ts";

const implicitStart = catalogProfile([], ["CIB-LIM-0024"]);

const definitions = (body: string): Uint8Array => new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="Definitions_ScopeStart"
  targetNamespace="urn:bpmn-lean:test:scope-start">
<bpmn:process id="Process_ScopeStart" isExecutable="true">
  <bpmn:startEvent id="S"/><bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="Region"/>
  ${body}
  <bpmn:sequenceFlow id="f2" sourceRef="Region" targetRef="E"/><bpmn:endEvent id="E"/>
</bpmn:process></bpmn:definitions>`);

/** `Region` holds the User Tasks `A` and `B` and no start Event, so entering it begins both. */
const startless = (tag: "subProcess" | "transaction"): Uint8Array =>
  definitions(`<bpmn:${tag} id="Region"><bpmn:userTask id="A"/><bpmn:userTask id="B"/></bpmn:${tag}>`);

/** `Region` holds the User Task `A` ending at its End Event `RE`, and no start Event. */
const endedStartless = (tag: "subProcess" | "transaction"): Uint8Array =>
  definitions(`<bpmn:${tag} id="Region"><bpmn:userTask id="A"/><bpmn:endEvent id="RE"/>
    <bpmn:sequenceFlow id="r1" sourceRef="A" targetRef="RE"/></bpmn:${tag}>`);

/** The same Scope with a none start Event forking to `A` and `B`. */
const started = (tag: "subProcess" | "transaction"): Uint8Array =>
  definitions(`<bpmn:${tag} id="Region"><bpmn:startEvent id="RS"/><bpmn:parallelGateway id="RG"/>
    <bpmn:sequenceFlow id="r1" sourceRef="RS" targetRef="RG"/><bpmn:sequenceFlow id="r2" sourceRef="RG" targetRef="A"/>
    <bpmn:sequenceFlow id="r3" sourceRef="RG" targetRef="B"/><bpmn:userTask id="A"/><bpmn:userTask id="B"/></bpmn:${tag}>`);

async function read(bytes: Uint8Array, profile: string) {
  const sha256 = createHash("sha256").update(bytes).digest("hex");
  return readCaseSource({ relativePath: "inline.bpmn", bytes, sha256, overlay: null }, profile);
}

for (const tag of ["subProcess", "transaction"] as const) {
  for (const profile of profilesSelecting("CIB-LIM-0024")) {
    test(`a ${tag} without a start Event is refused under ${profile}`, async () => {
      assert.deepEqual(kernelAdmission(await read(startless(tag), profile)), { status: "rejected", refusal: "scope.withoutStart" });
      assert.deepEqual(kernelAdmission(await read(started(tag), profile)), { status: "accepted" }, "the control has a start Event");
    });
  }

  test(`a ${tag} with an End Event and no start Event is refused under ${implicitStart}`, async () => {
    assert.deepEqual(kernelAdmission(await read(endedStartless(tag), implicitStart)),
      { status: "rejected", refusal: "scope.endWithoutStart" });
    assert.deepEqual(kernelAdmission(await read(startless(tag), implicitStart)), { status: "accepted" }, "the control has no End Event");
  });

  test(`a ${tag} without a start Event begins its Activities under ${implicitStart}`, async () => {
    const program = await read(startless(tag), implicitStart);
    assert.deepEqual(kernelAdmission(program), { status: "accepted" });
    assert.equal(program.kind, "read");
    const decoded = decodeProgram((program as Extract<typeof program, { kind: "read" }>).program);
    assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
    const stimulus = stimulusFromJson({ kind: "start", commandId: "s01", instanceId: "Instance_1", variables: [] });
    assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
    const outcome = step(decoded.value, null, stimulus.value[1]);
    assert.ok(outcome.ok, outcome.ok ? "" : JSON.stringify(outcome.failure));
    assert.deepEqual(valuesOf(outcome.value.openItems).map((item) => item.element).sort(), ["A", "B"]);
  });
}
