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
const goesOn = { parts: [], more: false, ingress: { known: true, stands: [], waiting: null, cutSignals: [], failedSignals: [], unansweredMessages: [], unansweredSince: null } };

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
  const listed = (...parts: readonly object[]) => ({ instances: [], unnamed: 0, more: false, engine: { parts, more: true, ingress: { known: true, stands: [], waiting: null, cutSignals: [], failedSignals: [], unansweredMessages: [], unansweredSince: null } } });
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
  const quiet = { waiting: null, cutSignals: [], failedSignals: [], unansweredMessages: [], unansweredSince: null };
  for (const ingress of [{ known: false, stands: [], ...quiet }, { known: true, stands: [{ cause: "shardLost", since: null }], ...quiet },
    { known: true, stands: [{ cause: "stepWaits", since: early }, { cause: "deploymentWaits", since: late }], ...quiet }]) {
    assert.deepEqual(decodePublicFailingInstances(listed(ingress)), listed(ingress));
  }
  const step = { cause: "stepWaits", since: early };
  const silent = { cause: "instanceSilent", since: early, asked: "look", instance: instance("silent"), others: 2, message: { process: { processId: "Order", version: 3 }, messageId: "Message_Paid" } };
  for (const told of [[silent, step], [{ ...silent, asked: "delivery" }], [{ ...silent, asked: "start" }], [{ ...silent, instance: null, others: 0, message: null }], [{ ...silent, message: { process: null, messageId: null } }]]) {
    assert.deepEqual(decodePublicFailingInstances(listed({ known: true, stands: told, ...quiet })), listed({ known: true, stands: told, ...quiet }));
  }
  for (const wrong of [{ ...silent, since: null }, { ...silent, asked: "somethingElse" }, { ...silent, asked: undefined }, { ...step, asked: "look" }, { ...silent, others: -1 }, { ...silent, workflowId: "private" }, { cause: "instanceSilent", since: early }, { ...step, instance: null, others: 0 }, { ...step, message: null },
    { ...silent, message: { ...silent.message, name: "private" } }, { ...silent, message: { ...silent.message, messageId: 1 } }, { ...silent, message: undefined }]) {
    assert.throws(() => decodePublicFailingInstances(listed({ known: true, stands: [wrong], ...quiet })), TypeError);
  }
  assert.throws(() => decodePublicFailingInstances(listed({ known: false, stands: [step], ...quiet })), /does not know/u);
  assert.throws(() => decodePublicFailingInstances(listed({ known: true, stands: [step, step], ...quiet })), /canonical strict order/u);
  assert.throws(() => decodePublicFailingInstances(listed({ known: true, stands: [{ cause: "somethingElse", since: null }], ...quiet })), /cause is not public/u);
  assert.throws(() => decodePublicFailingInstances(listed({ known: true, stands: [{ ...step, workflowId: "private" }], ...quiet })), TypeError);
});

test("the room for waiting instances and the Signals that left some out are told with their numbers, and nothing private with them", () => {
  const listed = (over: object) => ({ instances: [], unnamed: 0, more: false, engine: { parts: [], more: false, ingress: { known: true, stands: [], waiting: null, cutSignals: [], failedSignals: [], unansweredMessages: [], unansweredSince: null, ...over } } });
  const waiting = { instances: { held: 6_554, limit: 8_192 }, addresses: { held: 0, limit: 65_536 } };
  const cut = { at: late, instance: instance("thrower"), reached: 1_000 };
  const failed = { elementId: "Paid", process: { processId: "Order", version: 3 }, reason: "dataMissing", count: 2, first: early, last: late, receiver: { kind: "waits", instance: instance("receiver") }, sender: instance("thrower") };
  const all = listed({ waiting, cutSignals: [cut, { ...cut, at: early, instance: null, reached: 0 }],
    failedSignals: [failed, { ...failed, last: early, reason: "stepFailed", receiver: { kind: "start", processId: "Shipping" }, sender: null }, { ...failed, last: early, process: null, receiver: { kind: "start", processId: null } },
      { ...failed, last: early, elementId: null, process: null, reason: "versionLost", receiver: { kind: "mayStart" } },
      { ...failed, last: early, elementId: null, process: null, reason: "noAnswer", receiver: { kind: "mayWait", instance: instance("receiver") } }] });
  assert.deepEqual(decodePublicFailingInstances(all), all);
  for (const [wrong, refusal] of [
    [{ cutSignals: [{ ...cut, at: early }, cut] }, /begin with the last one/u],
    [{ cutSignals: [{ ...cut, reached: -1 }] }, TypeError], [{ cutSignals: [{ ...cut, name: "Go" }] }, TypeError],
    [{ waiting: { ...waiting, instances: { held: 1, limit: 0 } } }, TypeError], [{ waiting: { ...waiting, ingressId: "private" } }, TypeError],
    [{ failedSignals: [{ ...failed, last: early }, failed] }, /begin with the last one/u], [{ failedSignals: [{ ...failed, first: late, last: early }] }, /not be before its first/u],
    [{ failedSignals: [{ ...failed, elementId: null }] }, /elementId must be missing for/u], [{ failedSignals: [{ ...failed, receiver: { kind: "mayStart" } }] }, /elementId must be missing for/u],
    [{ failedSignals: [{ ...failed, receiver: { kind: "mayWait", instance: null } }] }, /elementId must be missing for/u], [{ failedSignals: [{ ...failed, elementId: null, receiver: { kind: "mayWait" } }] }, TypeError],
    [{ failedSignals: [{ ...failed, process: { processId: "Order", version: 0 } }] }, TypeError], [{ failedSignals: [{ ...failed, process: { ...failed.process, deploymentId: 1 } }] }, TypeError],
    [{ failedSignals: [{ ...failed, count: 0 }] }, TypeError], [{ failedSignals: [{ ...failed, reason: "unknown-variable" }] }, /reason is not public/u],
    [{ failedSignals: [{ ...failed, code: "private" }] }, TypeError], [{ failedSignals: [{ ...failed, receiver: { kind: "waits", instance: null, deploymentId: 1 } }] }, TypeError],
    [{ failedSignals: [{ ...failed, receiver: { kind: "other", processId: "P" } }] }, /kind is not public/u], [{ known: false, failedSignals: [failed] }, /does not know/u],
    [{ known: false, waiting }, /does not know/u], [{ known: false, cutSignals: [cut] }, /does not know/u],
  ] as const) assert.throws(() => decodePublicFailingInstances(listed(wrong)), refusal);
});

test("the Messages refused for an instance that did not answer are told the last one first, with since when they are counted, and nothing of what they brought", () => {
  const listed = (over: object) => ({ instances: [], unnamed: 0, more: false, engine: { ...goesOn, ingress: { ...goesOn.ingress, unansweredSince: early, ...over } } });
  const line = { instance: instance("silent"), process: { processId: "Order", version: 3 }, messageId: "Message_Paid", refused: 4, first: early, last: late, answered: null };
  const all = listed({ unansweredMessages: [line, { ...line, last: early, answered: early, refused: 1 }, { ...line, instance: null, process: null, messageId: null, last: early }] });
  assert.deepEqual(decodePublicFailingInstances(all), all);
  assert.deepEqual(decodePublicFailingInstances(listed({})), listed({}), "nothing was refused since");
  const many = (count: number) => ({ unansweredMessages: Array.from({ length: count }, () => line) });
  assert.doesNotThrow(() => decodePublicFailingInstances(listed(many(16))));
  for (const [wrong, refusal] of [
    [many(17), /at most 16/u], [{ unansweredMessages: [{ ...line, last: early }, line] }, /begin with the last one/u], [{ unansweredMessages: [line], unansweredSince: null }, /since when/u],
    [{ unansweredMessages: [{ ...line, first: late, last: early }] }, /not be before its first/u], [{ unansweredMessages: [{ ...line, answered: early }] }, /not be before its last/u],
    [{ unansweredMessages: [{ ...line, refused: 0 }] }, TypeError], [{ unansweredMessages: [{ ...line, messageId: undefined }] }, TypeError], [{ unansweredMessages: {} }, TypeError],
    ...["commandId", "key", "payload", "name", "workflowId"].map((member) => [{ unansweredMessages: [{ ...line, [member]: "private" }] }, TypeError] as const),
    [{ known: false }, /does not know/u], [{ unansweredSince: "yesterday" }, /canonical UTC instant/u],
  ] as const) assert.throws(() => decodePublicFailingInstances(listed(wrong)), refusal);
});

test("the route is the collection's alone and takes no query", () => {
  assert.equal(matchFailingInstancesPath(failingInstancesPath()), true);
  assert.equal(matchFailingInstancesPath(`${failingInstancesPath()}/a`), false);
  assert.throws(() => matchFailingInstancesPath(`${failingInstancesPath()}?a=1`), TypeError);
});
