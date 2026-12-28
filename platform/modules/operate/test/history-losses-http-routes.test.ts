import assert from "node:assert/strict";
import { test } from "node:test";

import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import { OperationsAuthorizationDecision } from "@bpmn-lean/platform-identity-policy";
import { HistoryLossesHttpRoutes, type HistoryLossesReading } from "@bpmn-lean/platform-operate";

const address = "http://platform.example/api/v1/history-losses";
const day = 86_400_000;

/** The routes over an engine with `retention` and a store that answers `reading`, with what the store was asked for. */
function platform(retention: () => Promise<number | null>, reading: () => Promise<HistoryLossesReading>, permitted = true) {
  const internal = recordingInternalFailures();
  const asked: number[] = [];
  const routes = new HistoryLossesHttpRoutes({
    actors: { resolveActor: () => ({ id: "someone", groups: [] }) },
    authorization: { decide: () => permitted ? OperationsAuthorizationDecision.Permitted : OperationsAuthorizationDecision.Forbidden },
    engine: { historyRetentionMs: retention },
    read: async (atRiskAfterMs) => { asked.push(atRiskAfterMs); return await reading(); },
    reportInternalFailure: internal.reporter,
  });
  const ask = async (init?: RequestInit, url = address) => {
    const response = await routes.handle(new Request(url, init));
    assert.ok(response !== null);
    return { status: response.status, body: await response.json() as unknown };
  };
  return { ask, asked, reports: internal.reports };
}
const none = async () => ({ withGap: 0, atRisk: { instances: 0, oldestReadAtEpochMs: null } });

test("a history is at risk from half the retention period on", async () => {
  const { ask, asked } = platform(async () => 7 * day, async () => ({ withGap: 2, atRisk: { instances: 3, oldestReadAtEpochMs: 1_000 } }));
  assert.deepEqual(await ask(), { status: 200, body: { withGap: 2, atRisk: { instances: 3, oldestReadAt: "1970-01-01T00:00:01.000Z" }, retentionMs: 7 * day } });
  assert.deepEqual(asked, [3.5 * day]);
});

test("where the period is not known a day is taken, and an engine that does not answer hides no loss", async () => {
  for (const [retention, reported] of [[async () => null, 0], [async () => { throw new Error("private engine detail"); }, 1]] as const) {
    const { ask, asked, reports } = platform(retention, async () => ({ withGap: 1, atRisk: null }));
    assert.deepEqual(await ask(), { status: 200, body: { withGap: 1, atRisk: null, retentionMs: null } });
    assert.deepEqual(asked, [day / 2]);
    assert.equal(reports.length, reported);
  }
});

test("a store that cannot be read is no zero", async () => {
  const { ask, reports } = platform(async () => day, async () => { throw new Error("private row detail"); });
  assert.deepEqual(await ask(), { status: 500, body: { error: { code: "internalFailure", message: "The history losses could not be read." } } });
  assert.equal(reports.length, 1);
});

test("the operations group alone is told, by a plain GET", async () => {
  const refused = platform(async () => day, none, false);
  assert.equal((await refused.ask()).status, 403);
  assert.deepEqual(refused.asked, []);
  const { ask } = platform(async () => day, none);
  assert.equal((await ask({ method: "POST" })).status, 405);
  assert.equal((await ask(undefined, `${address}?all=1`)).status, 400);
  assert.equal((await ask()).status, 200);
});
