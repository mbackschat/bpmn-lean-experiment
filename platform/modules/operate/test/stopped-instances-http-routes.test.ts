import assert from "node:assert/strict";
import { test } from "node:test";

import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import { OperationsAuthorizationDecision } from "@bpmn-lean/platform-identity-policy";
import { StoppedInstancesHttpRoutes, type StoppedInstancesReading } from "@bpmn-lean/platform-operate";

import { registration } from "./execution-publication-fixture.ts";

const address = "http://platform.example/api/v1/stopped-instances";
const reading: StoppedInstancesReading = { count: 2, named: [{ instance: registration.instance, stopped: "stoppedByEngine", stopReason: "earlierEntry" }] };

function platform(read: () => Promise<StoppedInstancesReading>, permitted = true, everyInstance = true) {
  const internal = recordingInternalFailures();
  const routes = new StoppedInstancesHttpRoutes({
    actors: { resolveActor: () => ({ id: "someone", groups: [] }) },
    authorization: { decide: () => permitted ? OperationsAuthorizationDecision.Permitted : OperationsAuthorizationDecision.Forbidden },
    read, everyInstance, reportInternalFailure: internal.reporter,
  });
  const ask = async (init?: RequestInit, url = address) => {
    const response = await routes.handle(new Request(url, init));
    assert.ok(response !== null);
    return { status: response.status, body: await response.json() as unknown };
  };
  return { routes, ask, reports: internal.reports };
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
