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
const named = (over: object = {}) => ({ instance, stopped: "stoppedByEngine", stopReason: "waitingInstancesFull", ...over });
const listed = (count: number, ...names: readonly object[]) => ({ count, named: names, everyInstance: true });

test("the stopped instances are counted, and those that were found named with their reason", () => {
  for (const answer of [listed(0), listed(12), listed(2, named(), named({ stopReason: null })), listed(1, named({ stopped: "endedOutsideEngine", stopReason: null }))]) {
    assert.deepEqual(decodePublicStoppedInstances(answer), answer);
  }
});

test("no more are named than counted or allowed, and a reason is the engine's alone", () => {
  const many = Array.from({ length: maximumNamedStoppedInstances + 1 }, () => named());
  for (const wrong of [listed(0, named()), listed(many.length, ...many), listed(-1), listed(1, named({ stopped: "endedOutsideEngine" })), listed(1, named({ stopReason: "somethingElse" })),
    listed(1, named({ workflowId: "private" })), { ...listed(0), everyInstance: null }]) assert.throws(() => decodePublicStoppedInstances(wrong), TypeError);
});

test("the route is the collection's alone and takes no query, and a refusal has the public shape", () => {
  assert.equal(matchStoppedInstancesPath(stoppedInstancesPath()), true);
  assert.equal(matchStoppedInstancesPath(`${stoppedInstancesPath()}/one`), false);
  assert.throws(() => matchStoppedInstancesPath(`${stoppedInstancesPath()}?all=1`), TypeError);
  const refused = { error: { code: "forbidden", message: "The stopped instances are forbidden." } };
  assert.deepEqual(decodeStoppedInstancesApiResponse(refused), refused);
});
