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
const goesOn = { parts: [], more: false, ingress: { known: true, stands: [] } };

test("the failing instances begin with the longest wait and end with those of no known time", () => {
  const listed = { instances: [failing("b", early), failing("a", late), failing("c", late), failing("a", null)], unnamed: 1, more: true, engine: goesOn };
  assert.deepEqual(decodePublicFailingInstances(listed), listed);
  for (const [first, second] of [[failing("a", late), failing("b", early)], [failing("a", null), failing("b", early)], [failing("a", early), failing("a", early)]]) {
    assert.throws(() => decodePublicFailingInstances({ ...listed, instances: [first, second] }), /canonical strict order/u);
  }
});

test("nothing beyond the public fields passes, and no unknown reason", () => {
  const listed = (over: object) => ({ instances: [{ ...failing("a", early), ...over }], unnamed: 0, more: false, engine: goesOn });
  assert.throws(() => decodePublicFailingInstances(listed({ stack: "Error: at private.js" })), TypeError);
  assert.throws(() => decodePublicFailingInstances(listed({ reason: "somethingElse" })), /reason is not public/u);
  assert.throws(() => decodePublicFailingInstances(listed({ since: "yesterday" })), /canonical UTC instant/u);
  assert.throws(() => decodePublicFailingInstances({ ...listed({}), unnamed: -1 }), TypeError);
});

test("what stands of the engine itself is told by kind and reason, the part most depends on first", () => {
  const part = (kind: string, reason: string, over: object = {}) => ({ part: kind, reason, count: 1, since: early, ...over });
  const listed = (...parts: readonly object[]) => ({ instances: [], unnamed: 0, more: false, engine: { parts, more: true, ingress: { known: true, stands: [] } } });
  const all = listed(part("ingress", "otherRelease"), part("registryShard", "failed", { count: 256, since: null }), part("registryShard", "notFinished"),
    part("keyShard", "failed"), part("deployment", "failed"));
  assert.deepEqual(decodePublicFailingInstances(all), all);
  for (const [first, second] of [[part("keyShard", "failed"), part("ingress", "failed")], [part("keyShard", "failed"), part("keyShard", "failed")]] as const) {
    assert.throws(() => decodePublicFailingInstances(listed(first, second)), /canonical strict order/u);
  }
  assert.throws(() => decodePublicFailingInstances(listed(part("commandRecord", "failed"))), /part is not public/u);
  assert.throws(() => decodePublicFailingInstances(listed(part("ingress", "failed", { count: 0 }))), /count must be positive/u);
  assert.throws(() => decodePublicFailingInstances(listed(part("ingress", "failed", { workflowId: "private" }))), TypeError);
  assert.throws(() => decodePublicFailingInstances({ instances: [], unnamed: 0, more: false }), TypeError, "a report that leaves the engine out is none");
});

test("what the engine says of itself is told once for each cause, and nothing without its answer", () => {
  const listed = (ingress: object) => ({ instances: [], unnamed: 0, more: false, engine: { parts: [], more: false, ingress } });
  for (const ingress of [{ known: false, stands: [] }, { known: true, stands: [{ cause: "shardLost", since: null }] },
    { known: true, stands: [{ cause: "stepWaits", since: early }, { cause: "deploymentWaits", since: late }] }]) {
    assert.deepEqual(decodePublicFailingInstances(listed(ingress)), listed(ingress));
  }
  const step = { cause: "stepWaits", since: early };
  assert.throws(() => decodePublicFailingInstances(listed({ known: false, stands: [step] })), /does not know/u);
  assert.throws(() => decodePublicFailingInstances(listed({ known: true, stands: [step, step] })), /canonical strict order/u);
  assert.throws(() => decodePublicFailingInstances(listed({ known: true, stands: [{ cause: "somethingElse", since: null }] })), /cause is not public/u);
  assert.throws(() => decodePublicFailingInstances(listed({ known: true, stands: [{ ...step, workflowId: "private" }] })), TypeError);
});

test("the route is the collection's alone and takes no query", () => {
  assert.equal(matchFailingInstancesPath(failingInstancesPath()), true);
  assert.equal(matchFailingInstancesPath(`${failingInstancesPath()}/a`), false);
  assert.throws(() => matchFailingInstancesPath(`${failingInstancesPath()}?a=1`), TypeError);
});
