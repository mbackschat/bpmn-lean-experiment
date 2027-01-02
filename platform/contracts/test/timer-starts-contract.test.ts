import assert from "node:assert/strict";
import { test } from "node:test";

import {
  CompletionRefusalReason,
  decodeDefinitionDeployResult, decodePostTimerStartDoneRequest, decodePublicTimerStart, decodePutTimerStartRequest, decodeTimerStartChangeApiResponse,
  decodeTimerStartApiResponse, decodeTimerStartListApiResponse, definitionTimerStartDonePath, definitionTimerStartPath, matchDefinitionTimerStartDonePath,
  matchDefinitionTimerStartPath, matchTimerStartsPath, maximumListedTimerStarts, openNotMade, timerStartsPath,
} from "@bpmn-lean/platform-contracts";
import type { PublicTimerStart } from "@bpmn-lean/platform-contracts";

const at = "2027-01-01T00:00:00.000Z";
const timer = {
  processId: "Nightly", version: 4, startEventId: "S", schedule: { kind: "cycle", periodMs: 3_600_000, repetitions: null }, state: "active", revision: 1, pending: false,
  engineLacks: null, readAt: at, setBy: { by: "inherited", actorId: null, fromVersion: 3, at }, nextDueAt: at, startingDueAt: at, lastStart: { dueAt: at, processInstanceId: "instance" },
  lastStartByHand: { state: "requested", processInstanceId: "by-hand", actorId: "olga", at },
  notMade: [
    { reason: "refused", refusal: "code", refusalReason: CompletionRefusalReason.TooManyTimers, count: 3, atLeast: false, firstDueAt: at, lastDueAt: at, done: { count: 2, actorId: "olga", at } },
    { reason: "skipped", refusal: null, count: 1, atLeast: false, firstDueAt: at, lastDueAt: at, done: null },
  ],
} as const satisfies PublicTimerStart;

test("a timer is decoded with the source of its state, its dates and what did not happen", () => {
  assert.deepEqual(decodePublicTimerStart(timer), timer);
  for (const schedule of [null, { kind: "date", at }, { kind: "duration", ms: 0 }, { kind: "cycle", periodMs: 1, repetitions: 3 }, { kind: "cron", expression: "0 0 * * *" }]) {
    assert.deepEqual(decodePublicTimerStart({ ...timer, schedule }).schedule, schedule);
  }
  const unnamed = { ...timer, engineLacks: "laterVersion", readAt: null, setBy: { by: "operator", actorId: null, fromVersion: null, at } };
  assert.deepEqual(decodePublicTimerStart(unnamed), unnamed);
  for (const fromVersion of [null, 3]) {
    const engines = { ...timer, setBy: { by: "engine", actorId: null, fromVersion, at } };
    assert.deepEqual(decodePublicTimerStart(engines), engines);
  }
});

test("a timer that contradicts itself or tells more than its public fields is refused", () => {
  for (const [field, value] of [
    ["revision", 0], ["state", "paused"], ["pending", 1], ["nextDueAt", "tomorrow"], ["startingDueAt", undefined], ["schedule", { kind: "cron", expression: "" }],
    ["engineLacks", "engine"], ["readAt", 0], ["setBy", { by: "default", actorId: "olga", fromVersion: null, at }],
    ["setBy", { by: "inherited", actorId: null, fromVersion: null, at }], ["setBy", { by: "recovered", actorId: null, fromVersion: 3, at }],
    ["notMade", [{ ...timer.notMade[0], refusal: null }]], ["notMade", [{ ...timer.notMade[0], reason: "skipped" }]], ["notMade", [{ ...timer.notMade[1], refusalReason: CompletionRefusalReason.TooManyTimers }]], ["notMade", [{ ...timer.notMade[0], refusalReason: "taskNotOpen" }]], ["workflowId", "private"],
    ["notMade", [{ ...timer.notMade[0], done: undefined }]], ["notMade", [{ ...timer.notMade[0], done: { count: 0, actorId: "olga", at } }]],
    ["lastStartByHand", { ...timer.lastStartByHand, actorId: null }], ["lastStartByHand", { ...timer.lastStartByHand, state: "refused" }],
  ] as const) {
    assert.throws(() => decodePublicTimerStart({ ...timer, [field]: value }), TypeError, `${field} ${JSON.stringify(value)}`);
  }
});

test("a deployment's answer tells the version's timer, or that it has none", () => {
  const definition = {
    processId: "Nightly", version: 4, semanticProfile: "profile", sourceOverlay: null, startCapabilities: { messageStarts: [], timerStarts: [] },
    source: { kind: "bpmnSource", id: "s", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" },
  };
  for (const timerStart of [null, timer]) {
    const deployed = { status: "deployed", definition, notices: [], historyDays: { kind: "none" }, timerStart };
    assert.deepEqual(decodeDefinitionDeployResult(deployed), deployed);
  }
  assert.throws(() => decodeDefinitionDeployResult({ status: "deployed", definition, notices: [], historyDays: { kind: "none" } }), TypeError);
});

test("the list and the answer to a change are decoded, as is a refusal of either", () => {
  assert.deepEqual(decodeTimerStartListApiResponse({ timerStarts: [timer], more: true }), { timerStarts: [timer], more: true });
  assert.throws(() => decodeTimerStartListApiResponse({ timerStarts: Array.from({ length: maximumListedTimerStarts + 1 }, () => timer), more: true }), TypeError);
  assert.deepEqual(decodeTimerStartChangeApiResponse({ timerStart: timer, alsoHeld: [5, 6] }), { timerStart: timer, alsoHeld: [5, 6] });
  const refusal = { error: { code: "conflict", message: "Somebody changed this timer." } };
  assert.deepEqual([decodeTimerStartListApiResponse(refusal), decodeTimerStartChangeApiResponse(refusal)], [refusal, refusal]);
});

test("a change is active or held on a revision, and nothing else", () => {
  assert.deepEqual(decodePutTimerStartRequest({ state: "held", revision: 2 }), { state: "held", revision: 2 });
  for (const request of [{ state: "replaced", revision: 2 }, { state: "held" }, { state: "held", revision: "2" }, { state: "held", revision: 2, actorId: "olga" }]) {
    assert.throws(() => decodePutTimerStartRequest(request), TypeError);
  }
});

test("done names the dates of one reason, and what came after them stays open", () => {
  for (const done of [{ reason: "refused", refusal: "code", count: 2 }, { reason: "skipped", refusal: null, count: 1 }]) assert.deepEqual(decodePostTimerStartDoneRequest(done), done);
  for (const refused of [{ reason: "refused", refusal: null, count: 2 }, { reason: "skipped", refusal: "code", count: 1 }, { reason: "skipped", refusal: null, count: 0 }, { reason: "skipped", refusal: null }]) {
    assert.throws(() => decodePostTimerStartDoneRequest(refused), TypeError);
  }
  assert.deepEqual(timer.notMade.map(openNotMade), [1, 1]);
  assert.equal(openNotMade({ count: 2, done: { count: 3, actorId: "olga", at } }), 0);
  assert.deepEqual(decodeTimerStartApiResponse({ timerStart: timer }), { timerStart: timer });
  const path = definitionTimerStartDonePath("a/b", 3);
  assert.equal(path, "/api/v1/definitions/a%2Fb/versions/3/timer-start/done");
  assert.deepEqual(matchDefinitionTimerStartDonePath(path), { processId: "a/b", version: 3 });
  assert.deepEqual([matchDefinitionTimerStartDonePath(definitionTimerStartPath("a", 3)), matchDefinitionTimerStartPath(path)], [null, null]);
});

test("the paths name the process exactly", () => {
  const path = definitionTimerStartPath("a/b ü", 4);
  assert.deepEqual(matchDefinitionTimerStartPath(path), { processId: "a/b ü", version: 4 });
  assert.throws(() => matchDefinitionTimerStartPath(path.replace("/4/", "/0/")), TypeError);
  for (const other of [`${path}/x`, "/api/v1/definitions"]) assert.equal(matchDefinitionTimerStartPath(other), null, other);
  assert.deepEqual([matchTimerStartsPath(timerStartsPath()), matchTimerStartsPath("/api/v1/timer-starts/x")], [true, false]);
});
