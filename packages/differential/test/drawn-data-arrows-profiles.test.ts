/**
 * A data arrow Camunda Modeler draws into a User Task, under every catalog profile's own relations: a profile selecting
 * CIB-LIM-0202 admits the bare Property and the arrows into it, every other one refuses the Property as unreadable source
 * (`reader.unknownProperty`), as each profile refuses a Property that writes.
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
