/**
 * Standard properties pinned CIB never reads, read from BPMN under every catalog profile's own relations. A limited Data
 * Store without a capacity states no bound, so it is inert under every profile (CIB-AGR-0041). A User Task's
 * `implementation` names a technology the kernel has no binding for: a profile selecting CIB-LIM-0097 holds it inert, as
 * CIB does, and any other refuses it (`extension.retained`). Each form has a control that differs from it only in the
 * property and is admitted under every profile. A task's `operationRef` beside the CIB implementation
 * that keys it is held alike, so its verdict is its control's under CIB-LIM-0097. The Errors an Operation declares are
 * held inert under CIB-LIM-0120 and refused elsewhere.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readdirSync, readFileSync } from "node:fs";
import { test } from "node:test";

import { kernelAdmission, readCaseSource } from "./kernel-program.ts";

const profileRoot = new URL("../../../profiles/", import.meta.url);
const profiles = readdirSync(profileRoot, { withFileTypes: true }).filter((entry) => entry.isDirectory()).map((entry) => entry.name);

/** Whether `profile` selects the register relation `relation`. */
function selects(profile: string, relation: string): boolean {
  const document = JSON.parse(readFileSync(new URL(`${profile}/profile.json`, profileRoot), "utf8")) as { bpmn?: { relationships?: string[] } };
  return document.bpmn?.relationships?.includes(relation) ?? false;
}

/** `S -> Review -> E`, the User Task carrying `attributes`, beside the root elements `roots`. */
const document = (attributes: string, roots = ""): Uint8Array => new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="Definitions_Ignored"
  targetNamespace="urn:bpmn-lean:test:ignored">${roots}
<bpmn:process id="Process_Ignored" isExecutable="true"><bpmn:startEvent id="S"/><bpmn:userTask id="Review" ${attributes}/>
<bpmn:endEvent id="E"/><bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="Review"/>
<bpmn:sequenceFlow id="f2" sourceRef="Review" targetRef="E"/></bpmn:process></bpmn:definitions>`);

async function admission(bytes: Uint8Array, profile: string) {
  const sha256 = createHash("sha256").update(bytes).digest("hex");
  return kernelAdmission(await readCaseSource({ relativePath: "inline.bpmn", bytes, sha256, overlay: null }, profile));
}

test("the profile catalog is read, and one profile on each side of CIB-LIM-0097", () => {
  assert.ok(profiles.some((profile) => selects(profile, "CIB-LIM-0097")), profiles.join(", "));
  assert.ok(profiles.some((profile) => !selects(profile, "CIB-LIM-0097")), profiles.join(", "));
});

test("a limited Data Store without a capacity is inert under every profile", async () => {
  for (const profile of profiles) {
    assert.deepEqual(await admission(document("", `<bpmn:dataStore id="Archive" isUnlimited="false"/>`), profile), { status: "accepted" }, profile);
  }
});

test("a User Task's implementation is inert under CIB-LIM-0097 and refused under every other profile, and its control is admitted", async () => {
  for (const profile of profiles) {
    for (const technology of ["##WebService", "webService"]) {
      assert.deepEqual(await admission(document(`implementation="${technology}"`), profile), selects(profile, "CIB-LIM-0097")
        ? { status: "accepted" } : { status: "rejected", refusal: "extension.retained" }, `${profile} ${technology}`);
    }
    assert.deepEqual(await admission(document(`implementation="##unspecified"`), profile), { status: "accepted" }, profile);
    assert.deepEqual(await admission(document(""), profile), { status: "accepted" }, profile);
  }
});

/** `S -> Charge -> E`, a Service Task keyed by its Java class and carrying `attributes`, beside an Operation. */
const keyedTask = (attributes: string): Uint8Array => new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  id="Definitions_Keyed" targetNamespace="urn:bpmn-lean:test:ignored"><bpmn:message id="M"/>
<bpmn:interface id="If" name="If"><bpmn:operation id="O" name="O"><bpmn:inMessageRef>M</bpmn:inMessageRef></bpmn:operation></bpmn:interface>
<bpmn:process id="Process_Keyed" isExecutable="true"><bpmn:startEvent id="S"/>
<bpmn:serviceTask id="Charge" camunda:class="org.example.Charge" ${attributes}/><bpmn:endEvent id="E"/>
<bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="Charge"/><bpmn:sequenceFlow id="f2" sourceRef="Charge" targetRef="E"/>
</bpmn:process></bpmn:definitions>`);

test("a keyed task's Operation is inert under CIB-LIM-0097, its control's verdict, and refused otherwise", async () => {
  for (const profile of profiles) {
    const control = await admission(keyedTask(""), profile);
    const verdict = await admission(keyedTask(`operationRef="O"`), profile);
    if (selects(profile, "CIB-LIM-0097")) assert.deepEqual(verdict, control, profile);
    else assert.equal(verdict.status, "rejected", profile);
  }
});

/** An Interface whose Operation `O` declares `errors`, beside the Error `Err`. */
const operationRoots = (errors: string): string => `<bpmn:message id="M"/><bpmn:error id="Err" errorCode="e"/>
<bpmn:interface id="If" name="If"><bpmn:operation id="O" name="O"><bpmn:inMessageRef>M</bpmn:inMessageRef>${errors}</bpmn:operation></bpmn:interface>`;

test("an Operation's Errors are inert under CIB-LIM-0120 and refused under every other profile, and its control is admitted", async () => {
  for (const profile of profiles) {
    assert.deepEqual(await admission(document("", operationRoots(`<bpmn:errorRef>Err</bpmn:errorRef>`)), profile),
      selects(profile, "CIB-LIM-0120") ? { status: "accepted" } : { status: "rejected", refusal: "extension.retained" }, profile);
    assert.deepEqual(await admission(document("", operationRoots("")), profile), { status: "accepted" }, profile);
  }
});
