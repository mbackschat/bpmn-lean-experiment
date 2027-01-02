import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeEnginePopulationApiResponse, decodePublicEnginePopulation, enginePopulationPath, matchEnginePopulationPath } from "@bpmn-lean/platform-contracts";

const at = "2026-12-28T00:00:00.000Z";
const known = { recordedAt: at, sameSince: at, seenAt: at, olderSince: null };
const same = { look: "same", hasRegisteredVersion: true, known };
const lost = { ...known, sameSince: null };

test("each look is read as it is, with the engine that is known or none", () => {
  for (const told of [
    same, { ...same, known: { ...known, olderSince: at } }, { ...same, look: "other", known: lost }, { ...same, look: "ended", known: lost },
    { ...same, look: "absent", known: null }, { ...same, look: "unanswered" }, { ...same, look: "unanswered", known: lost }, { ...same, look: "unanswered", known: null },
    { ...same, hasRegisteredVersion: false }, { ...same, look: "absent", hasRegisteredVersion: false, known: null },
  ]) assert.deepEqual(decodePublicEnginePopulation(told), told);
  assert.deepEqual(decodeEnginePopulationApiResponse({ error: { code: "forbidden", message: "no" } }), { error: { code: "forbidden", message: "no" } });
});

test("an answer that contradicts itself or says something else is refused", () => {
  for (const wrong of [
    { ...same, known: null }, { ...same, known: lost }, { ...same, look: "other" }, { ...same, look: "other", known: null }, { ...same, look: "absent" },
    { ...same, look: "copy" }, { ...same, taskQueue: "bpmn" }, { ...same, known: { ...known, seenAt: "yesterday" } },
    { ...same, known: { ...known, firstRunId: "run-1" } }, { ...same, more: true },
    { look: "same", known }, { ...same, hasRegisteredVersion: 1 }, { ...same, look: "other", hasRegisteredVersion: false, known: lost },
    { ...same, look: "absent", hasRegisteredVersion: false, known: lost }, { ...same, look: "ended", hasRegisteredVersion: false, known: lost },
  ]) assert.throws(() => decodePublicEnginePopulation(wrong), TypeError);
});

test("the path takes no query", () => {
  assert.equal(matchEnginePopulationPath(enginePopulationPath()), true);
  assert.equal(matchEnginePopulationPath("/api/v1/incidents"), false);
  assert.throws(() => matchEnginePopulationPath(`${enginePopulationPath()}?all=1`), TypeError);
});
