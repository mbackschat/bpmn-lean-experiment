import assert from "node:assert/strict";
import { test } from "node:test";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import { OperationsAuthorizationDecision } from "@bpmn-lean/platform-identity-policy";
import { FailingInstancesHttpRoutes, type FailingInstancesReading } from "@bpmn-lean/platform-operate";

const address = "http://platform.example/api/v1/failing-instances";
const instance = (processInstanceId: string) => ({
  processInstanceId,
  definition: {
    processId: "Process_1", version: 1, semanticProfile: "profile", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
    source: { kind: "bpmnSource" as const, id: "process.bpmn", sha256: "a".repeat(64), byteLength: 42, declaredEncoding: null, decodedAs: "UTF-8" as const },
  },
});
const going = { known: true, stands: [], waiting: null, cutSignals: [], failedSignals: [], unansweredMessages: [], unansweredSinceEpochMs: null };
const goesOn = { parts: [], more: false, ingress: going };
/** The same as the public answer tells it. */
const quiet = { known: true, stands: [], waiting: null, cutSignals: [], failedSignals: [], unansweredMessages: [], unansweredSince: null };
const failing = (processInstanceId: string, sinceEpochMs: number | null) => ({ processInstanceId, reason: "failed" as const, sinceEpochMs });

/** The routes over an engine that answers `reading` and a platform that knows `known`, by whether its start is confirmed. */
function platform(reading: () => Promise<FailingInstancesReading>, known: Readonly<Record<string, boolean | "unreadable">> = {}, permitted = true,
  deployedVersion: (deploymentId: number) => Promise<{ readonly processId: string; readonly version: number } | null> = async () => null, sharedForMs?: number) {
  const internal = recordingInternalFailures();
  const routes = new FailingInstancesHttpRoutes({
    actors: { resolveActor: () => ({ id: "someone", groups: [] }) },
    authorization: { decide: () => permitted ? OperationsAuthorizationDecision.Permitted : OperationsAuthorizationDecision.Forbidden },
    engine: { failingInstances: reading, deployedVersion },
    find: async (id) => {
      const confirmed = known[id];
      if (confirmed === "unreadable") throw new Error("private row detail");
      return confirmed === undefined ? null : { instance: instance(id), confirmed };
    },
    reportInternalFailure: internal.reporter,
    ...(sharedForMs === undefined ? {} : { sharedForMs }),
  });
  let retryAfter: string | null = null;
  const ask = async (init?: RequestInit, url = address) => {
    const response = await routes.handle(new Request(url, init));
    assert.ok(response !== null);
    retryAfter = response.headers.get("retry-after");
    return { status: response.status, body: await response.json() as unknown };
  };
  return { ask, reports: internal.reports, retryAfter: () => retryAfter };
}

test("the operations group reads the instances the longest waiting first, a start as such, and the unnamed ones as a number", async () => {
  const { ask, reports } = platform(async () => ({
    instances: [failing("no-time", null), failing("late", 2_000), failing("foreign", 1), failing("start", 1_000), failing("damaged", 1)], more: true, engine: goesOn,
  }), { "no-time": true, late: true, start: false, damaged: "unreadable" });
  assert.deepEqual(await ask(), { status: 200, body: {
    instances: [
      { instance: instance("start"), start: true, reason: "failed", since: "1970-01-01T00:00:01.000Z" },
      { instance: instance("late"), start: false, reason: "failed", since: "1970-01-01T00:00:02.000Z" },
      { instance: instance("no-time"), start: false, reason: "failed", since: null },
    ],
    unnamed: 2,
    more: true,
    engine: { ...goesOn, ingress: quiet },
  } });
  assert.equal(reports.length, 1, "the unreadable row is reported");
});

test("the engine's own parts are told by kind and reason, with their number and since when the first stands", async () => {
  const part = (kind: "ingress" | "keyShard" | "registryShard", sinceEpochMs: number | null, reason: "failed" | "otherRelease" = "failed") => ({ part: kind, reason, sinceEpochMs });
  const { ask } = platform(async () => ({ instances: [], more: false, engine: { more: true, ingress: { ...going, stands: [{ cause: "stepWaits", sinceEpochMs: 5_000 }] }, parts: [
    part("keyShard", null), part("keyShard", 2_000), part("registryShard", null), part("keyShard", 1_000), part("keyShard", 3_000, "otherRelease"), part("ingress", 4_000),
  ] } }));
  assert.deepEqual((await ask()).body, { instances: [], unnamed: 0, more: false, engine: { more: true, ingress: { ...quiet, stands: [{ cause: "stepWaits", since: "1970-01-01T00:00:05.000Z" }] }, parts: [
    { part: "ingress", reason: "failed", count: 1, since: "1970-01-01T00:00:04.000Z" },
    { part: "registryShard", reason: "failed", count: 1, since: null },
    { part: "keyShard", reason: "failed", count: 3, since: "1970-01-01T00:00:01.000Z" },
    { part: "keyShard", reason: "otherRelease", count: 1, since: "1970-01-01T00:00:03.000Z" },
  ] } });
});

test("an instance that does not answer the engine is named where the platform knows it, with how many more", async () => {
  const silent = (told: string | null) => ({ cause: "instanceSilent" as const, sinceEpochMs: 5_000, asked: "delivery" as const, processInstanceId: told, others: 3, message: told === null ? null : { deploymentId: 7, messageId: "Message_Paid" } });
  for (const [told, named, reported] of [["waits", instance("waits"), 0], ["foreign", null, 0], [null, null, 0], ["damaged", null, 1]] as const) {
    const { ask, reports } = platform(async () => ({ instances: [], more: false, engine: { ...goesOn, ingress: { ...going, stands: [silent(told), { cause: "stepWaits", sinceEpochMs: 5_000 }] } } }),
      { waits: true, damaged: "unreadable" }, true, async (deploymentId) => ({ processId: "Order", version: deploymentId - 4 }));
    const { engine } = (await ask()).body as { engine: { ingress: { stands: object } } };
    assert.deepEqual(engine.ingress.stands, [{ cause: "instanceSilent", since: "1970-01-01T00:00:05.000Z", asked: "delivery", instance: named, others: 3,
      message: told === null ? null : { process: { processId: "Order", version: 3 }, messageId: "Message_Paid" } }, { cause: "stepWaits", since: "1970-01-01T00:00:05.000Z" }]);
    assert.equal(reports.length, reported);
  }
});

test("a Signal that left waiting instances out is told the last one first, with its sender where the platform can name it", async () => {
  const waiting = { instances: { held: 8_000, limit: 8_192 }, addresses: { held: 1, limit: 65_536 } };
  const cut = (processInstanceId: string | null, atEpochMs: number, reached: number) => ({ processInstanceId, atEpochMs, reached });
  const { ask, reports } = platform(async () => ({ instances: [], more: false, engine: { ...goesOn, ingress: { ...going, waiting, cutSignals: [
    cut("thrower", 1_000, 1), cut("unheard-of", 3_000, 2), cut(null, 3_000, 3), cut("damaged", 2_000, 4), cut("start", 2_000, 5),
  ] } } }), { thrower: true, damaged: "unreadable", start: false });
  const { engine } = (await ask()).body as { engine: { ingress: object } };
  const told = (seconds: number, sender: object | null, reached: number) => ({ at: `1970-01-01T00:00:0${seconds}.000Z`, instance: sender, reached });
  assert.deepEqual(engine.ingress, { ...quiet, waiting, cutSignals: [
    told(3, null, 3), told(3, null, 2), told(2, instance("start"), 5), told(2, null, 4), told(1, instance("thrower"), 1),
  ] });
  assert.equal(reports.length, 1, "the unreadable row is reported");
});

test("a Signal whose receiver failed is told the last one first, with each instance that the platform can name", async () => {
  const line = (lastEpochMs: number, receiver: object, senderId: string | null) => ({ deploymentId: null, elementId: "Paid", reason: "dataMissing" as const, count: 2, firstEpochMs: 1_000, lastEpochMs, receiver, senderId });
  const { ask, reports } = platform(async () => ({ instances: [], more: false, engine: { ...goesOn, ingress: { ...going, failedSignals: [
    line(2_000, { kind: "waits", processInstanceId: "waiter" }, "thrower"), line(4_000, { kind: "start", processId: "Shipping" }, "unheard-of"),
    line(3_000, { kind: "waits", processInstanceId: null }, null), line(3_000, { kind: "waits", processInstanceId: "damaged" }, "thrower"),
    { ...line(1_000, { kind: "mayWait", processInstanceId: "waiter" }, null), elementId: null, reason: "noAnswer" },
  ] as FailingInstancesReading["engine"]["ingress"]["failedSignals"] } } }), { waiter: true, thrower: true, damaged: "unreadable" });
  const { engine } = (await ask()).body as { engine: { ingress: { failedSignals: object } } };
  const told = (seconds: number, receiver: object, sender: object | null) =>
    ({ elementId: "Paid", process: null, reason: "dataMissing", count: 2, first: "1970-01-01T00:00:01.000Z", last: `1970-01-01T00:00:0${seconds}.000Z`, receiver, sender });
  assert.deepEqual(engine.ingress.failedSignals, [told(4, { kind: "start", processId: "Shipping" }, null), told(3, { kind: "waits", instance: null }, instance("thrower")),
    told(3, { kind: "waits", instance: null }, null), told(2, { kind: "waits", instance: instance("waiter") }, instance("thrower")), { ...told(1, { kind: "mayWait", instance: instance("waiter") }, null), elementId: null, reason: "noAnswer" }]);
  assert.equal(reports.length, 1, "the unreadable row is reported");
});

test("a line whose clock stepped back, or whose version the engine does not tell, costs neither the other lines nor the answer", async () => {
  const line = (deploymentId: number | null, lastEpochMs: number, over: object = {}) =>
    ({ deploymentId, elementId: "Begin", reason: "dataMissing" as const, count: 2, firstEpochMs: 5_000, lastEpochMs, receiver: { kind: "start" as const, processId: "Shipping" }, senderId: null, ...over });
  const asked: number[] = [];
  const { ask, reports } = platform(async () => ({ instances: [], more: false, engine: { ...goesOn, ingress: { ...going, failedSignals: [
    line(7, 6_000), line(8, 1_000), line(7, 5_500), line(9, 5_800), line(4, 7_000, { elementId: null, reason: "versionLost", receiver: { kind: "mayStart" } }),
  ] } } }), {}, true, async (deploymentId) => {
    asked.push(deploymentId);
    if (deploymentId === 9) throw new Error("private Workflow detail");
    return { processId: "Shipping", version: deploymentId - 5, sourceSha256: "private" };
  });
  const { status, body } = await ask();
  assert.equal(status, 200, JSON.stringify(body));
  const told = (body as { engine: { ingress: { failedSignals: { process: object | null; last: string }[] } } }).engine.ingress.failedSignals;
  assert.deepEqual(told.map(({ process, last }) => [process, Date.parse(last)]), [
    [null, 7_000], [{ processId: "Shipping", version: 2 }, 6_000], [null, 5_800], [{ processId: "Shipping", version: 2 }, 5_500], [{ processId: "Shipping", version: 3 }, 5_000]]);
  assert.deepEqual([asked.toSorted(), reports.length], [[7, 8, 9], 1], "each version once, and a lost one not at all");
});

test("a Message refused for an instance that did not answer is told the last one first, and an instance or a version that nobody can tell costs its line nothing else", async () => {
  const line = (processInstanceId: string | null, deploymentId: number | null, lastEpochMs: number, over: object = {}) =>
    ({ processInstanceId, deploymentId, messageId: "Message_Paid", refused: 4, firstEpochMs: 2_000, lastEpochMs, answeredEpochMs: null, ...over });
  const { ask, reports } = platform(async () => ({ instances: [], more: false, engine: { ...goesOn, ingress: { ...going, unansweredSinceEpochMs: 1_000, unansweredMessages: [
    line("waits", 7, 1_500, { answeredEpochMs: 1_000 }), line("waits", 9, 3_000, { messageId: null }), line("damaged", 7, 4_000), line(null, null, 5_000, { answeredEpochMs: 6_000 }),
  ] } } }), { waits: true, damaged: "unreadable" }, true, async (deploymentId) => {
    if (deploymentId === 9) throw new Error("private Workflow detail");
    return { processId: "Order", version: deploymentId - 4 };
  });
  const { status, body } = await ask();
  assert.equal(status, 200, JSON.stringify(body));
  const { unansweredMessages, unansweredSince } = (body as { engine: { ingress: { unansweredMessages: object; unansweredSince: string } } }).engine.ingress;
  const at = (seconds: number) => `1970-01-01T00:00:0${seconds}.000Z`;
  const told = { process: { processId: "Order", version: 3 }, messageId: "Message_Paid", refused: 4, first: at(2), answered: null };
  assert.deepEqual([unansweredSince, unansweredMessages], [at(1), [
    { ...told, instance: null, process: null, last: at(5), answered: at(6) }, { ...told, instance: null, last: at(4) },
    { ...told, instance: instance("waits"), process: null, messageId: null, last: at(3) }, { ...told, instance: instance("waits"), last: at(2), answered: at(2) },
  ]], "a clock that was set back costs a line its later time alone");
  assert.equal(reports.length, 2, "the unreadable row and the version are reported");
});

test("nobody else is told, and the engine is not asked for them", async () => {
  let asked = 0;
  const { ask } = platform(async () => { asked += 1; return { instances: [], more: false, engine: goesOn }; }, {}, false);
  assert.equal((await ask()).status, 403);
  assert.equal(asked, 0);
});

test("the pages that ask within the time share one question to the engine, and a failed one reaches only those who waited for it", async (context) => {
  let [asked, nowMs, isAway] = [0, 1_000, false];
  context.mock.method(performance, "now", () => nowMs);
  const known: Record<string, boolean> = {};
  const { ask } = platform(async () => {
    asked += 1;
    if (isAway) throw new DiagnosedFailure(FailureDiagnosis.EngineQuestionUnanswered);
    return { instances: [failing("start", 1_000)], more: false, engine: goesOn };
  }, known, true, undefined, 10_000);
  const unnamed = async () => ((await ask()).body as { unnamed?: number }).unnamed;
  assert.deepEqual([await Promise.all([unnamed(), unnamed()]), asked], [[1, 1], 1]);
  known.start = false;
  nowMs += 9_999;
  assert.deepEqual([await unnamed(), asked], [0, 1], "what the platform knows of an instance is of now");
  nowMs += 1;
  isAway = true;
  assert.deepEqual([(await ask()).status, asked], [503, 2]);
  isAway = false;
  assert.deepEqual([(await ask()).status, asked], [200, 3]);
});

test("an engine that cannot be asked is no empty list, and its cause goes to the internal report alone", async () => {
  const { ask, reports, retryAfter } = platform(async () => {
    throw new DiagnosedFailure(FailureDiagnosis.EngineQuestionUnanswered, { cause: new Error("private engine detail") });
  });
  assert.deepEqual(await ask(), { status: 503, body: { error: { code: "engineUnanswered",
    message: "The engine does not tell at the moment which steps it fails to carry out, so nobody can say whether there are any. Nothing was changed. Try again in a moment." } } });
  assert.deepEqual([reports.length, retryAfter()], [1, "5"]);
});

test("a fault of the program is not told as an engine that does not answer", async () => {
  const { ask, reports, retryAfter } = platform(async () => { throw new TypeError("private detail"); });
  const { status, body } = await ask();
  assert.deepEqual([status, (body as Readonly<{ error: Readonly<{ code: string }> }>).error.code, retryAfter(), reports.length], [500, "internalFailure", null, 1]);
});

test("the route takes a plain GET alone", async () => {
  const { ask } = platform(async () => ({ instances: [], more: false, engine: goesOn }));
  assert.equal((await ask({ method: "POST" })).status, 405);
  assert.equal((await ask(undefined, `${address}?all=1`)).status, 400);
  assert.deepEqual(await ask(), { status: 200, body: { instances: [], unnamed: 0, more: false, engine: { ...goesOn, ingress: quiet } } });
});
