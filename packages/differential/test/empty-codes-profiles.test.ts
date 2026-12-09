/**
 * An Error's or Escalation's empty code (`errorCode=""`, `escalationCode=""`), read from BPMN under every catalog profile's
 * own relations. BPMN 2.0.2 leaves open whether an empty code is a code or none, so a profile not selecting CIB-INT-0097
 * refuses one an Event names as unreadable source (`source.emptyCode`); one selecting it reads it as CIB parses it, an
 * Error's as the code `""` and an Escalation's as none, and refuses what CIB refuses deploying: an Error End throwing the
 * empty code (`deployment.throw.error.emptyCode`, CIB-LIM-0121) and an Escalation throw, which has no code then
 * (`throw.escalation.withoutCode`). A declaration no Event names is admitted under every profile. Each form has a control
 * naming a declaration with a code, admitted under every profile.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readdirSync, readFileSync } from "node:fs";
import { test } from "node:test";

import { kernelAdmission, readCaseKernelProgram, readCaseSource } from "./kernel-program.ts";
import type { CaseSource } from "./kernel-program.ts";

const profileRoot = new URL("../../../profiles/", import.meta.url);
const profiles = readdirSync(profileRoot, { withFileTypes: true }).filter((entry) => entry.isDirectory()).map((entry) => entry.name);
const relation = "CIB-INT-0097";

function selects(profile: string): boolean {
  const document = JSON.parse(readFileSync(new URL(`${profile}/profile.json`, profileRoot), "utf8")) as { bpmn?: { relationships?: string[] } };
  return document.bpmn?.relationships?.includes(relation) ?? false;
}

/** The roots `Err` and `Esc`, each with `code`, beside a process holding `body`. */
const document = (body: string, code: string): CaseSource => {
  const bytes = new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="Definitions_Codes" targetNamespace="urn:bpmn-lean:test:codes">
<bpmn:error id="Err" errorCode="${code}"/><bpmn:escalation id="Esc" escalationCode="${code}"/>
<bpmn:process id="Process_Codes" isExecutable="true">${body}</bpmn:process></bpmn:definitions>`);
  return { relativePath: "inline.bpmn", bytes, sha256: createHash("sha256").update(bytes).digest("hex"), overlay: null };
};

/** `S -> Review -> E`, `Review` carrying a boundary on `definition`, which ends at `BE`. */
const caught = (definition: string): string => `<bpmn:startEvent id="S"/><bpmn:userTask id="Review"/><bpmn:endEvent id="E"/>
<bpmn:boundaryEvent id="B" attachedToRef="Review">${definition}</bpmn:boundaryEvent><bpmn:endEvent id="BE"/>
<bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="Review"/><bpmn:sequenceFlow id="f2" sourceRef="Review" targetRef="E"/>
<bpmn:sequenceFlow id="fb" sourceRef="B" targetRef="BE"/>`;
/** `S -> E`, `E` throwing `definition`. */
const thrown = (definition: string): string => `<bpmn:startEvent id="S"/><bpmn:endEvent id="E">${definition}</bpmn:endEvent>
<bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="E"/>`;
const plain = `<bpmn:startEvent id="S"/><bpmn:userTask id="Review"/><bpmn:endEvent id="E"/>
<bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="Review"/><bpmn:sequenceFlow id="f2" sourceRef="Review" targetRef="E"/>`;

const errorDefinition = `<bpmn:errorEventDefinition errorRef="Err"/>`;
const escalationDefinition = `<bpmn:escalationEventDefinition escalationRef="Esc"/>`;

const forms: ReadonlyArray<Readonly<{ description: string; body: string; underRelation: string | null }>> = [
  { description: "an Error catch", body: caught(errorDefinition), underRelation: null },
  { description: "an Escalation catch", body: caught(escalationDefinition), underRelation: null },
  { description: "an Error End", body: thrown(errorDefinition), underRelation: "deployment.throw.error.emptyCode" },
  { description: "an Escalation End", body: thrown(escalationDefinition), underRelation: "throw.escalation.withoutCode" },
];

test("the profile catalog is read, and one profile on each side of CIB-INT-0097", () => {
  assert.ok(profiles.some(selects), profiles.join(", "));
  assert.ok(profiles.some((profile) => !selects(profile)), profiles.join(", "));
});

for (const form of forms) {
  test(`an empty code on ${form.description} takes CIB's reading under CIB-INT-0097 and is refused elsewhere`, async () => {
    for (const profile of profiles) {
      assert.deepEqual(await kernelAdmission(await readCaseSource(document(form.body, "e"), profile)), { status: "accepted" }, `${profile} control`);
      const verdict = await kernelAdmission(await readCaseSource(document(form.body, ""), profile));
      const expected = !selects(profile) ? "source.emptyCode" : form.underRelation;
      assert.deepEqual(verdict, expected === null ? { status: "accepted" } : { status: "rejected", refusal: expected }, profile);
    }
  });
}

test("an empty code on a declaration no Event names is admitted under every profile", async () => {
  for (const profile of profiles) {
    assert.deepEqual(await kernelAdmission(await readCaseSource(document(plain, ""), profile)), { status: "accepted" }, profile);
  }
});

test("under CIB-INT-0097 an empty Escalation code catches every Escalation and an empty Error code only the code itself", async () => {
  for (const profile of profiles.filter(selects)) {
    const read = (definition: string) => readCaseKernelProgram(document(caught(definition), ""), profile);
    const boundaryOf = (program: unknown): { subscription: { trigger: Record<string, { payload: { code: unknown } }> } } =>
      ((program as { elements: Array<{ activity?: { header: { id: string }; payload: { envelope: { boundaries: unknown[] } } } }> })
        .elements.find((element) => element.activity?.header.id === "Review")?.activity?.payload.envelope.boundaries[0]) as never;
    assert.equal(boundaryOf(await read(escalationDefinition)).subscription.trigger.escalation?.payload.code, null, profile);
    assert.equal(boundaryOf(await read(errorDefinition)).subscription.trigger.error?.payload.code, "", profile);
  }
});
