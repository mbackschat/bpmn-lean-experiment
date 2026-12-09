/**
 * Standard properties pinned CIB never reads, read from BPMN under every catalog profile's own relations. A limited Data
 * Store without a capacity states no bound, so it is inert under every profile (CIB-AGR-0041). A User Task's
 * `implementation` names a technology the kernel has no binding for: a profile selecting CIB-LIM-0097 holds it inert, as
 * CIB does, and any other refuses it (`extension.retained`). Each form has a control that differs from it only in the
 * property and is admitted under every profile.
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
