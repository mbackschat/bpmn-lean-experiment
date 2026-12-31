import assert from "node:assert/strict";
import { test } from "node:test";

import { decodePublicStoppedInstances, decodeStoppedInstancesApiResponse, matchStoppedInstancesPath, maximumNamedStoppedInstances, stoppedInstancesPath } from "@bpmn-lean/platform-contracts";

const instance = {
  processInstanceId: "order-1",
  definition: {
    processId: "Process_1", version: 1, semanticProfile: "profile", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
    source: { kind: "bpmnSource", id: "process.bpmn", sha256: "a".repeat(64), byteLength: 42, declaredEncoding: null, decodedAs: "UTF-8" },
  },
};
const named = (over: object = {}) => ({ instance, stopped: "stoppedByEngine", stopReason: "waitingInstancesFull", noticedAt: "2026-12-30T10:00:00.000Z", ...over });
const listed = (count: number, ...names: readonly object[]) => ({ count, named: names, nextCursor: null, everyInstance: true });
const cursor = "v1.WzEsImEiXQ";

test("the stopped instances are counted, and those that were found named with their reason", () => {
  for (const answer of [listed(0), listed(12), listed(2, named(), named({ stopReason: null })), listed(1, named({ stopped: "endedOutsideEngine", stopReason: null }))]) {
    assert.deepEqual(decodePublicStoppedInstances(answer), answer);
    assert.equal(decodePublicStoppedInstances({ ...answer, nextCursor: cursor }).nextCursor, cursor);
  }
});

test("no more are named than counted or allowed, and a reason is the engine's alone", () => {
  const many = Array.from({ length: maximumNamedStoppedInstances + 1 }, () => named());
  for (const wrong of [listed(0, named()), listed(many.length, ...many), listed(-1), listed(1, named({ stopped: "endedOutsideEngine" })), listed(1, named({ stopReason: "somethingElse" })),
    listed(1, named({ workflowId: "private" })), { ...listed(0), everyInstance: null }, { ...listed(0), nextCursor: "1" }, listed(1, named({ noticedAt: "yesterday" })),
    listed(2, named(), named({ noticedAt: "2026-12-30T10:00:00.001Z" }))]) assert.throws(() => decodePublicStoppedInstances(wrong), TypeError);
});

test("the route is the collection's alone and takes the cursor of an answer, and a refusal has the public shape", () => {
  assert.deepEqual(matchStoppedInstancesPath(stoppedInstancesPath()), { cursor: null });
  assert.deepEqual(matchStoppedInstancesPath(stoppedInstancesPath(cursor)), { cursor });
  assert.equal(matchStoppedInstancesPath(`${stoppedInstancesPath()}/one`), null);
  for (const query of ["all=1", "cursor=", "cursor=1", `cursor=${cursor}&all=1`, `all=1&cursor=${cursor}`, `cursor=${cursor}?all=1`]) assert.throws(() => matchStoppedInstancesPath(`${stoppedInstancesPath()}?${query}`), TypeError, query);
  assert.throws(() => stoppedInstancesPath("a cursor"), TypeError);
  const refused = { error: { code: "forbidden", message: "The stopped instances are forbidden." } };
  assert.deepEqual(decodeStoppedInstancesApiResponse(refused), refused);
});

test("those that cannot be named are counted where there are any, and never more than there are", () => {
  const answer = { ...listed(3, named()), unnamed: 2 };
  assert.deepEqual(decodePublicStoppedInstances(answer), answer);
  for (const unnamed of [0, 3, -1, "2", null]) assert.throws(() => decodePublicStoppedInstances({ ...answer, unnamed }), TypeError, String(unnamed));
});
