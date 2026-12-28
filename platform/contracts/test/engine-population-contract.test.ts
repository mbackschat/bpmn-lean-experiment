import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeEnginePopulationApiResponse, decodePublicEnginePopulation, enginePopulationPath, matchEnginePopulationPath } from "@bpmn-lean/platform-contracts";

const at = "2026-12-28T00:00:00.000Z";
const known = { firstRunId: "run-1", recordedAt: at, sameSince: at, runStartedAt: at, seenAt: at, olderSince: null };
const same = { look: "same", namespace: "default", taskQueue: "bpmn", known };
const lost = { ...known, sameSince: null };

test("each look is read as it is, with the engine that is known or none", () => {
  for (const told of [
    same, { ...same, known: { ...known, olderSince: at } }, { ...same, look: "other", known: lost }, { ...same, look: "ended", known: lost },
    { ...same, look: "absent", known: null }, { ...same, look: "unanswered" }, { ...same, look: "unanswered", known: lost }, { ...same, look: "unanswered", known: null },
  ]) assert.deepEqual(decodePublicEnginePopulation(told), told);
  assert.deepEqual(decodeEnginePopulationApiResponse({ error: { code: "forbidden", message: "no" } }), { error: { code: "forbidden", message: "no" } });
});

test("an answer that contradicts itself or says something else is refused", () => {
  for (const wrong of [
    { ...same, known: null }, { ...same, known: lost }, { ...same, look: "other" }, { ...same, look: "other", known: null }, { ...same, look: "absent" },
    { ...same, look: "copy" }, { ...same, namespace: "" }, { ...same, taskQueue: undefined }, { ...same, known: { ...known, seenAt: "yesterday" } },
    { ...same, known: { ...known, firstRunId: "" } }, { ...same, known: { ...known, historyLength: 1 } }, { ...same, more: true },
  ]) assert.throws(() => decodePublicEnginePopulation(wrong), TypeError);
});

test("the path takes no query", () => {
  assert.equal(matchEnginePopulationPath(enginePopulationPath()), true);
  assert.equal(matchEnginePopulationPath("/api/v1/incidents"), false);
  assert.throws(() => matchEnginePopulationPath(`${enginePopulationPath()}?all=1`), TypeError);
});
