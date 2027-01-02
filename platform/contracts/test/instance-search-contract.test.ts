import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeInstanceSearchApiResponse, decodePublicInstanceSearch, instanceSearchPath, matchInstanceSearchPath } from "@bpmn-lean/platform-contracts";

const version = { processId: "Order_Process", version: 4, sourceSha256: "5f".repeat(32), state: "missing", instances: 3 };
const search = { looking: false, searchedAt: "2026-12-28T00:00:00.000Z", versions: [version], deployments: [{ number: 0, processId: "Order_Process", sourceSha256: "5f".repeat(32), instances: 1 }, { number: 9, processId: null, sourceSha256: null, instances: 2 }], moreVersions: false, undecided: 1, takenUp: 3, foreign: 0 };

test("the answer is read as it is", () => {
  for (const told of [search, { ...search, hasUnreadable: true }, { ...search, looking: true, searchedAt: null, versions: [] }, { ...search, versions: [{ ...version, state: "present" }, { ...version, state: "replaced" }, { ...version, state: "unconfirmed" }] }]) {
    assert.deepEqual(decodePublicInstanceSearch(told), told);
  }
  assert.deepEqual(decodeInstanceSearchApiResponse({ error: { code: "forbidden", message: "no" } }), { error: { code: "forbidden", message: "no" } });
});

test("an answer that contradicts itself or says something else is refused", () => {
  for (const wrong of [
    { ...search, searchedAt: null }, { ...search, looking: "no" }, { ...search, undecided: -1 }, { ...search, takenUp: -1 }, { ...search, takenUp: undefined }, { ...search, taskQueue: "bpmn" }, { ...search, hasUnreadable: false }, { ...search, versions: Array.from({ length: 51 }, () => version) },
    { ...search, deployments: Array.from({ length: 51 }, () => search.deployments[0]) }, { ...search, deployments: undefined },
    ...[{ number: -1 }, { instances: 0 }, { processId: null }, { sourceSha256: null }, { sourceSha256: "5F" }, { taskQueue: "bpmn" }].map((differing) => ({ ...search, deployments: [{ ...search.deployments[0], ...differing }] })),
    ...[{ state: "gone" }, { instances: 0 }, { version: 0 }, { sourceSha256: "5F" }, { processId: "" }].map((differing) => ({ ...search, versions: [{ ...version, ...differing }] })),
  ]) assert.throws(() => decodePublicInstanceSearch(wrong), TypeError);
});

test("the path takes no query", () => {
  assert.equal(matchInstanceSearchPath(instanceSearchPath()), true);
  assert.equal(matchInstanceSearchPath("/api/v1/incidents"), false);
  assert.throws(() => matchInstanceSearchPath(`${instanceSearchPath()}?all=1`), TypeError);
});
