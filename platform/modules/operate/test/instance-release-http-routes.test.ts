import assert from "node:assert/strict";
import { test } from "node:test";

import { DamagedEntryKind, DiagnosedFailure, FailureDiagnosis, instanceReleaseBodyByteLimit, instanceReleasePath, unknownInstancesPath } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import { OperationsAuthorizationDecision, OperationsAuthorizationSurface } from "@bpmn-lean/platform-identity-policy";
import { InstanceReleaseHttpRoutes } from "@bpmn-lean/platform-operate";
import type { InstanceReleaseService } from "@bpmn-lean/platform-operate";

import { registration } from "./execution-publication-fixture.ts";
import { knownEngine } from "./support/engine-population-repository-contract.ts";
import { day, hour, releaseId } from "./support/instance-release-repository-contract.ts";

type List = Awaited<ReturnType<InstanceReleaseService["list"]>>;
type Answer = Awaited<ReturnType<InstanceReleaseService["release"]>>;

const now = Date.UTC(2026, 11, 28, 12);
const instance = (processInstanceId: string) => ({ ...registration.instance, processInstanceId });
const listed: List = {
  finding: { look: "same", bound: true, known: { ...knownEngine, sameSinceEpochMs: now - 3 * hour, olderSinceEpochMs: now - 4 * hour }, failure: null },
  reading: {
    withoutEnd: 5, unknown: 2, tooEarly: 1, releases: [], unreadable: [], unreadableReleases: [], runningAgain: { count: 1, first: [instance("again")] },
    instances: [
      { instance: instance("early"), unknownSinceEpochMs: now - hour, lastReadAtEpochMs: now - 2 * hour },
      { instance: instance("late"), unknownSinceEpochMs: now - 9 * hour, lastReadAtEpochMs: now - 3 * day },
    ],
  },
  retentionMs: day, failures: [],
};

function routes({ list = listed as List | Error, answer = { kind: "released", recordedAtEpochMs: now } as Answer | Error, permitted = true } = {}) {
  const internal = recordingInternalFailures();
  const calls: unknown[] = [];
  const damaged: unknown[] = [];
  const surfaces: string[] = [];
  const handled = new InstanceReleaseHttpRoutes({
    actors: { resolveActor: () => ({ id: "operator", groups: [] }) },
    authorization: { decide: (_actor, surface) => {
      surfaces.push(surface);
      return permitted ? OperationsAuthorizationDecision.Permitted : OperationsAuthorizationDecision.Forbidden;
    } },
    releases: {
      list: async () => { if (list instanceof Error) throw list; return list; },
      release: async (...of) => { calls.push(of); if (answer instanceof Error) throw answer; return answer; },
    },
    reportDamaged: ({ processInstanceId, entry }) => { damaged.push(processInstanceId ?? entry); },
    reportInternalFailure: internal.reporter,
  });
  const ask = async (path: string, init: RequestInit = {}) => {
    const response = await handled.handle(new Request(`http://platform.example${path}`, init));
    return response === null ? null : { status: response.status, body: await response.json() as Record<string, unknown> & { error?: { code: string } }, allow: response.headers.get("allow") };
  };
  const release = async (body = JSON.stringify({ processInstanceIds: ["early"] }), type = "application/json", id = releaseId(1)) =>
    await ask(instanceReleasePath(id), { method: "PUT", body, headers: { "content-type": type } });
  return { ask, release, calls, damaged, surfaces, reports: internal.reports };
}
const code = (answer: Awaited<ReturnType<ReturnType<typeof routes>["ask"]>>) => answer && [answer.status, answer.body.error?.code];

test("the list tells the cause of each unknown instance and from when on it can be released", async () => {
  const { ask, surfaces, reports } = routes();
  const answer = await ask(unknownInstancesPath());
  assert.equal(answer?.status, 200);
  assert.deepEqual(answer.body, {
    population: "same", olderSince: "2026-12-28T08:00:00.000Z", withoutEnd: 5, unknown: 2, tooEarly: 1, unreadable: 0, releases: [], unreadableReleases: 0, runningAgain: { count: 1, first: [instance("again")] },
    instances: [
      { instance: instance("early"), cause: "tooEarly", unknownSince: "2026-12-28T11:00:00.000Z", lastReadAt: "2026-12-28T10:00:00.000Z", releasableFrom: "2026-12-28T12:00:00.000Z" },
      { instance: instance("late"), cause: "expected", unknownSince: "2026-12-28T03:00:00.000Z", lastReadAt: "2026-12-25T12:00:00.000Z", releasableFrom: "2026-12-28T10:00:00.000Z" },
    ],
  });
  assert.deepEqual([surfaces, reports.length], [[OperationsAuthorizationSurface.UnknownInstanceList], 0]);
});

test("a released instance that runs again and whose record cannot be read is counted and told, and the unknown ones stay as they are", async () => {
  const runningAgain = { count: 2, first: [instance("again")], damaged: [new DiagnosedFailure(FailureDiagnosis.InstanceRecordDamaged, { processInstanceId: "cut" })] };
  const { ask, damaged, reports } = routes({ list: { ...listed, reading: { ...listed.reading, runningAgain } } });
  const answer = await ask(unknownInstancesPath());
  assert.deepEqual([answer?.status, answer?.body.runningAgain, (answer?.body.instances as unknown[]).length], [200, { count: 2, first: [instance("again")], unnamed: 1 }, 2]);
  assert.deepEqual([damaged, reports.length], [["cut"], 0]);
});

test("a past release whose record cannot be read is counted and told beside the others", async () => {
  const entry = { kind: DamagedEntryKind.InstanceRelease, releaseId: releaseId(7) };
  const unreadableReleases = [new DiagnosedFailure(FailureDiagnosis.InstanceReleaseDamaged, { entry })];
  const { ask, damaged, reports } = routes({ list: { ...listed, reading: { ...listed.reading, unreadableReleases } } });
  const answer = await ask(unknownInstancesPath());
  assert.deepEqual([answer?.status, answer?.body.unreadableReleases, answer?.body.releases], [200, 1, listed.reading.releases]);
  assert.deepEqual([damaged, reports.length], [[entry], 0]);
});

test("while the engine of the store is not found the list counts, names no instance and reports why", async () => {
  for (const look of ["other", "absent", "ended", "unanswered"] as const) {
    const { ask, reports } = routes({ list: { ...listed, finding: { ...listed.finding, look }, failures: look === "unanswered" ? [new Error("private address")] : [] } });
    const answer = await ask(unknownInstancesPath());
    assert.equal(answer?.status, 200);
    const { population, olderSince, instances, unknown } = answer.body;
    assert.deepEqual([population, olderSince, instances, unknown, reports.length], [look, null, [], 2, look === "unanswered" ? 1 : 0]);
  }
});

test("a release is handed over with the actor and the request, and answered with its time", async () => {
  const { release, calls, surfaces } = routes();
  const answer = await release(JSON.stringify({ processInstanceIds: ["early", "late"], temporalPutBack: true }), "Application/JSON; charset=utf-8");
  assert.deepEqual([answer?.status, answer?.body], [200, { releaseId: releaseId(1), recordedAt: "2026-12-28T12:00:00.000Z", released: 2 }]);
  assert.deepEqual(calls, [["operator", releaseId(1), { processInstanceIds: ["early", "late"], temporalPutBack: true }]]);
  assert.deepEqual(surfaces, [OperationsAuthorizationSurface.UnknownInstanceRelease]);
});

test("counts that a release could not read are reported, and the release is answered like any other", async () => {
  const damagedCounts = ["early", "late"].map((processInstanceId) => new DiagnosedFailure(FailureDiagnosis.StepCountsDamaged, { processInstanceId }));
  const { release, reports } = routes({ answer: { kind: "released", recordedAtEpochMs: now, damagedCounts } });
  assert.deepEqual((await release())?.body, { releaseId: releaseId(1), recordedAt: "2026-12-28T12:00:00.000Z", released: 1 });
  assert.equal(reports.length, 2);
});

test("each way in which nothing is released has its own answer", async () => {
  const refused = { reason: "unknownInstancesChanged", changed: [{ processInstanceId: "early", why: "known" }] } as const;
  const { release } = routes({ answer: { kind: "refused", refused } });
  const answer = await release();
  assert.deepEqual([answer?.status, answer?.body], [409, { refused }]);
  for (const [kind, status, name] of [["conflict", 409, "conflict"], ["forbidden", 403, "forbidden"]] as const) assert.deepEqual(code(await routes({ answer: { kind } }).release()), [status, name]);
  for (const [answer, reported] of [[{ kind: "unanswered", cause: undefined }, 0], [{ kind: "unanswered", cause: new Error("private address") }, 1]] as const) {
    const silent = routes({ answer });
    assert.deepEqual([code(await silent.release()), silent.reports.length], [[503, "engineUnanswered"], reported]);
  }
  const broken = routes({ answer: new Error("private store detail") });
  assert.deepEqual([code(await broken.release()), broken.reports.length], [[500, "internalFailure"], 1]);
});

test("only the exact requests of a permitted operator reach the store", async () => {
  const forbidden = routes({ permitted: false });
  assert.deepEqual([code(await forbidden.ask(unknownInstancesPath())), code(await forbidden.release()), forbidden.calls], [[403, "forbidden"], [403, "forbidden"], []]);
  const { ask, release, calls } = routes();
  const list = unknownInstancesPath();
  assert.deepEqual(code(await ask(`${list}?limit=1`)), [400, "invalidRequest"]);
  for (const [path, method, allow] of [[list, "PUT", "GET"], [instanceReleasePath(releaseId(1)), "GET", "PUT"], [instanceReleasePath(releaseId(1)), "DELETE", "PUT"]] as const) {
    const answer = await ask(path, { method });
    assert.deepEqual([code(answer), answer?.allow], [[405, "methodNotAllowed"], allow]);
  }
  assert.deepEqual(code(await release("{}", "text/plain")), [415, "unsupportedMediaType"]);
  assert.deepEqual(code(await release(" ".repeat(instanceReleaseBodyByteLimit + 1))), [413, "payloadTooLarge"]);
  for (const body of ["", "{", "{}", JSON.stringify({ processInstanceIds: ["early"], actorId: "somebody" }), JSON.stringify({ processInstanceIds: ["early", "early"] })]) {
    assert.deepEqual(code(await release(body)), [400, "invalidRequest"], body);
  }
  assert.deepEqual(calls, []);
  assert.equal(await ask("/api/v1/incidents"), null);
  assert.deepEqual(code(await routes({ list: new Error("private store detail") }).ask(list)), [500, "internalFailure"]);
});
