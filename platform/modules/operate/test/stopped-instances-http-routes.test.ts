import assert from "node:assert/strict";
import { test } from "node:test";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import { OperationsAuthorizationDecision } from "@bpmn-lean/platform-identity-policy";
import { StoppedInstancesHttpRoutes, type StoppedInstancesPosition, type StoppedInstancesReading } from "@bpmn-lean/platform-operate";

import { registration } from "./execution-publication-fixture.ts";

const address = "http://platform.example/api/v1/stopped-instances";
const reading: StoppedInstancesReading = { count: 2, named: [{ instance: registration.instance, stopped: "stoppedByEngine", stopReason: "earlierEntry", noticedAt: "2026-12-30T10:00:00.000Z" }], nextCursor: null };

function platform(read: (after: StoppedInstancesPosition | null) => Promise<StoppedInstancesReading>, permitted = true, everyInstance = true) {
  const internal = recordingInternalFailures();
  const damagedOnes: DiagnosedFailure[] = [];
  const routes = new StoppedInstancesHttpRoutes({
    actors: { resolveActor: () => ({ id: "someone", groups: [] }) },
    authorization: { decide: () => permitted ? OperationsAuthorizationDecision.Permitted : OperationsAuthorizationDecision.Forbidden },
    read, everyInstance, reportInternalFailure: internal.reporter, reportDamaged: (failure) => { damagedOnes.push(failure); },
  });
  const ask = async (init?: RequestInit, url = address) => {
    const response = await routes.handle(new Request(url, init));
    assert.ok(response !== null);
    return { status: response.status, body: await response.json() as unknown };
  };
  return { routes, ask, reports: internal.reports, damagedOnes };
}

test("the operations group reads how many instances stopped, which ones were found, and whether the platform follows each one", async () => {
  for (const everyInstance of [true, false]) {
    assert.deepEqual(await platform(async () => reading, true, everyInstance).ask(), { status: 200, body: { ...reading, everyInstance } });
  }
});

test("nobody else is told, and the store is not asked for them", async () => {
  const { ask } = platform(async () => assert.fail("the store was asked"), false);
  assert.equal((await ask()).status, 403);
});

test("a store that cannot be read is no empty list, and its cause goes to the internal report alone", async () => {
  const { ask, reports } = platform(async () => { throw new Error("private store detail"); });
  assert.deepEqual(await ask(), { status: 500, body: { error: { code: "internalFailure", message: "The stopped instances could not be read." } } });
  assert.equal(reports.length, 1);
});

test("the route takes a plain GET of its own path alone", async () => {
  const { routes, ask } = platform(async () => reading);
  assert.equal(await routes.handle(new Request(`${address}/one`)), null);
  assert.equal((await ask({ method: "POST" })).status, 405);
  assert.equal((await ask(undefined, `${address}?all=1`)).status, 400);
});

test("a cursor asks for the ones before a position, and one that no answer gave is refused before the store is asked", async () => {
  const asked: (StoppedInstancesPosition | null)[] = [];
  const { ask } = platform(async (after) => { asked.push(after); return reading; });
  const cursor = (value: unknown) => `${address}?cursor=v1.${Buffer.from(typeof value === "string" ? value : JSON.stringify(value)).toString("base64url")}`;
  assert.equal((await ask()).status, 200);
  assert.equal((await ask(undefined, cursor([5, "order\u0000 1"]))).status, 200);
  assert.deepEqual(asked, [null, { noticedAtEpochMs: 5, processInstanceId: "order\u0000 1" }]);
  for (const wrong of ["no JSON", [5], [5, ""], [-1, "a"], ["5", "a"], [5, "a", 1], [5.5, "a"], { 0: 5, 1: "a" }, "[5, \"a\"]", "[5,\"\\ud800\"]"]) {
    assert.equal((await ask(undefined, cursor(wrong))).status, 400, JSON.stringify(wrong));
  }
  assert.equal(asked.length, 2);
});

test("damaged ones are counted without their names, and each is named to whoever runs the platform", async () => {
  const damaged = ["a", "b"].map((processInstanceId) => new DiagnosedFailure(FailureDiagnosis.InstanceRecordDamaged, { processInstanceId }));
  const { ask, reports, damagedOnes } = platform(async () => ({ ...reading, count: 4, damaged }));
  assert.deepEqual(await ask(), { status: 200, body: { ...reading, count: 4, unnamed: 2, everyInstance: true } });
  assert.deepEqual([damagedOnes, reports], [damaged, []]);
});
