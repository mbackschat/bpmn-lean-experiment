import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeInstanceSearchApiResponse, decodePublicInstanceSearch, instanceSearchPath, matchInstanceSearchPath } from "@bpmn-lean/platform-contracts";

const version = { processId: "Order_Process", version: 4, sourceSha256: "5f".repeat(32), state: "missing", instances: 3 };
const search = { looking: false, searchedAt: "2026-12-28T00:00:00.000Z", versions: [version], moreVersions: false, startedByEngine: 2, undecided: 1, takenUp: 3, foreign: 0 };

test("the answer is read as it is", () => {
  for (const told of [search, { ...search, looking: true, searchedAt: null, versions: [] }, { ...search, versions: [{ ...version, state: "present" }, { ...version, state: "replaced" }, { ...version, state: "unconfirmed" }] }]) {
    assert.deepEqual(decodePublicInstanceSearch(told), told);
  }
  assert.deepEqual(decodeInstanceSearchApiResponse({ error: { code: "forbidden", message: "no" } }), { error: { code: "forbidden", message: "no" } });
});

test("an answer that contradicts itself or says something else is refused", () => {
  for (const wrong of [
    { ...search, searchedAt: null }, { ...search, looking: "no" }, { ...search, undecided: -1 }, { ...search, takenUp: -1 }, { ...search, takenUp: undefined }, { ...search, taskQueue: "bpmn" }, { ...search, versions: Array.from({ length: 51 }, () => version) },
    ...[{ state: "gone" }, { instances: 0 }, { version: 0 }, { sourceSha256: "5F" }, { processId: "" }].map((differing) => ({ ...search, versions: [{ ...version, ...differing }] })),
  ]) assert.throws(() => decodePublicInstanceSearch(wrong), TypeError);
});

test("the path takes no query", () => {
  assert.equal(matchInstanceSearchPath(instanceSearchPath()), true);
  assert.equal(matchInstanceSearchPath("/api/v1/incidents"), false);
  assert.throws(() => matchInstanceSearchPath(`${instanceSearchPath()}?all=1`), TypeError);
});
