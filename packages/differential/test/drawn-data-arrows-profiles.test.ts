/**
 * The data arrows modelling tools draw at an Activity, under every catalog profile's own relations: a profile selecting
 * CIB-LIM-0202, CIB-LIM-0203 or CIB-LIM-0204 admits the arrows that relation ignores; every other one refuses the bare
 * Property an arrow into the Activity needs as unreadable source (`reader.unknownProperty`), as each profile refuses a
 * Property that writes, and an arrow out of it as an association without a source.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { kernelAdmission, profilesSelecting, readCaseSource } from "./kernel-program.ts";

const models = "scenarios/open-rows/drawn-data-arrows/";

async function admission(model: string, profile: string): Promise<Awaited<ReturnType<typeof kernelAdmission>>> {
  const relativePath = `${models}${model}.bpmn`;
  const bytes = readFileSync(new URL(`../../../${relativePath}`, import.meta.url));
  return kernelAdmission(await readCaseSource({
    relativePath, bytes, sha256: createHash("sha256").update(bytes).digest("hex"), overlay: null }, profile));
}

const refused = { status: "rejected", refusal: "reader.unknownProperty" };

test("a drawn arrow and its bare Property are admitted where CIB-LIM-0202 is selected and refused elsewhere", async () => {
  const [selecting, others] = [profilesSelecting("CIB-LIM-0202"), profilesSelecting("CIB-LIM-0202", false)];
  assert.ok(selecting.length > 0 && others.length > 0);
  for (const model of ["plain-input-arrow", "plain-input-arrow-store", "two-input-arrows"]) {
    for (const profile of selecting) assert.deepEqual(await admission(model, profile), { status: "accepted" }, `${model} ${profile}`);
    for (const profile of others) assert.deepEqual(await admission(model, profile), refused, `${model} ${profile}`);
  }
  for (const profile of [...selecting, ...others]) assert.deepEqual(await admission("property-mapped", profile), refused, profile);
});

test("an arrow out of an Activity is admitted where CIB-LIM-0203 is selected and refused elsewhere", async () => {
  const [selecting, others] = [profilesSelecting("CIB-LIM-0203"), profilesSelecting("CIB-LIM-0203", false)];
  assert.ok(selecting.length > 0 && others.length > 0);
  for (const [model, refusal] of [["plain-output-arrow", "data.associationSources"], ["plain-output-arrow-store", "data.store"]] as const) {
    for (const profile of selecting) assert.deepEqual(await admission(model, profile), { status: "accepted" }, `${model} ${profile}`);
    for (const profile of others) assert.deepEqual(await admission(model, profile), { status: "rejected", refusal }, `${model} ${profile}`);
  }
});

test("an arrow out of an Activity to an item a declared input reads is refused under every profile", async () => {
  for (const profile of [...profilesSelecting("CIB-LIM-0203"), ...profilesSelecting("CIB-LIM-0203", false)]) {
    assert.deepEqual(await admission("output-arrow-read", profile), { status: "rejected", refusal: "data.associationSources" }, profile);
    assert.deepEqual(await admission("output-arrow-store-read", profile), { status: "rejected", refusal: "data.store" }, profile);
  }
});

test("arrows at every other Activity are admitted where CIB-LIM-0203 and CIB-LIM-0204 are selected and refused elsewhere", async () => {
  const outputs = profilesSelecting("CIB-LIM-0203");
  const selecting = profilesSelecting("CIB-LIM-0204").filter((profile) => outputs.includes(profile));
  const others = profilesSelecting("CIB-LIM-0204", false);
  assert.ok(selecting.length > 0 && others.length > 0);
  for (const model of ["every-activity-arrows", "call-and-script-arrows"]) {
    for (const profile of selecting) assert.deepEqual(await admission(model, profile), { status: "accepted" }, `${model} ${profile}`);
    for (const profile of others) assert.deepEqual(await admission(model, profile), refused, `${model} ${profile}`);
  }
});
