import assert from "node:assert/strict";
import { test } from "node:test";

import { decodePublicFailingInstances, failingInstancesPath, matchFailingInstancesPath } from "@bpmn-lean/platform-contracts";

const instance = (processInstanceId: string) => ({
  processInstanceId,
  definition: {
    processId: "Process_1", version: 1, semanticProfile: "profile", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
    source: { kind: "bpmnSource", id: "process.bpmn", sha256: "a".repeat(64), byteLength: 42, declaredEncoding: null, decodedAs: "UTF-8" },
  },
});
const failing = (id: string, since: string | null) => ({ instance: instance(id), start: false, reason: "failed", since });
const early = "2026-12-28T10:00:00.000Z";
const late = "2026-12-28T11:00:00.000Z";

test("the failing instances begin with the longest wait and end with those of no known time", () => {
  const listed = { instances: [failing("b", early), failing("a", late), failing("c", late), failing("a", null)], unnamed: 1, more: true };
  assert.deepEqual(decodePublicFailingInstances(listed), listed);
  for (const [first, second] of [[failing("a", late), failing("b", early)], [failing("a", null), failing("b", early)], [failing("a", early), failing("a", early)]]) {
    assert.throws(() => decodePublicFailingInstances({ ...listed, instances: [first, second] }), /canonical strict order/u);
  }
});

test("nothing beyond the public fields passes, and no unknown reason", () => {
  const listed = (over: object) => ({ instances: [{ ...failing("a", early), ...over }], unnamed: 0, more: false });
  assert.throws(() => decodePublicFailingInstances(listed({ stack: "Error: at private.js" })), TypeError);
  assert.throws(() => decodePublicFailingInstances(listed({ reason: "somethingElse" })), /reason is not public/u);
  assert.throws(() => decodePublicFailingInstances(listed({ since: "yesterday" })), /canonical UTC instant/u);
  assert.throws(() => decodePublicFailingInstances({ ...listed({}), unnamed: -1 }), TypeError);
});

test("the route is the collection's alone and takes no query", () => {
  assert.equal(matchFailingInstancesPath(failingInstancesPath()), true);
  assert.equal(matchFailingInstancesPath(`${failingInstancesPath()}/a`), false);
  assert.throws(() => matchFailingInstancesPath(`${failingInstancesPath()}?a=1`), TypeError);
});
