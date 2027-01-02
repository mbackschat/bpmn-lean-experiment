import assert from "node:assert/strict";
import { test } from "node:test";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import { OperationsAuthorizationDecision } from "@bpmn-lean/platform-identity-policy";
import { HistoryLossesHttpRoutes, type HistoryLossesReading } from "@bpmn-lean/platform-operate";

import { registration } from "./execution-publication-fixture.ts";

const address = "http://platform.example/api/v1/history-losses";
const day = 86_400_000;
const settled = async () => { await new Promise(setImmediate); };

/** The routes over an engine with `retention` and a store that answers `reading`, with what the store was asked for. */
function platform(retention: () => Promise<number | null>, reading: () => Promise<HistoryLossesReading>, permitted = true) {
  const internal = recordingInternalFailures();
  const asked: number[] = [];
  const damaged: unknown[] = [];
  const routes = new HistoryLossesHttpRoutes({
    actors: { resolveActor: () => ({ id: "someone", groups: [] }) },
    authorization: { decide: () => permitted ? OperationsAuthorizationDecision.Permitted : OperationsAuthorizationDecision.Forbidden },
    engine: { historyRetentionMs: retention },
    read: async (atRiskAfterMs) => { asked.push(atRiskAfterMs); return await reading(); },
    reportDamaged: ({ processInstanceId }) => { damaged.push(processInstanceId); },
    reportInternalFailure: internal.reporter,
  });
  const ask = async (init?: RequestInit, url = address) => {
    const response = await routes.handle(new Request(url, init));
    assert.ok(response !== null);
    return { status: response.status, body: await response.json() as unknown };
  };
  return { ask, asked, damaged, reports: internal.reports };
}
const nobody = { count: 0, first: [] };
const recovery = { atRisk: { instances: 0, oldestReadAtEpochMs: null }, givenUp: nobody, actionHistory: { checkedAtEpochMs: null, isLate: true } };
const none = async () => ({ withGap: nobody, recovery });
const { instance } = registration;

test("a history is at risk from half the retention period on", async () => {
  const { ask, asked } = platform(async () => 7 * day, async () => ({
    withGap: { count: 1, first: [instance] }, recovery: { ...recovery, givenUp: { count: 1, first: [instance] }, atRisk: { instances: 3, oldestReadAtEpochMs: 1_000 },
      actionHistory: { checkedAtEpochMs: 2_000, isLate: false, isCompared: true, entries: 9, damaged: 1, missing: 0, unmarked: 1, indexLosses: [], uncountedTables: ["bpmn_platform.audit_work_events"] } },
  }));
  assert.deepEqual(await ask(), { status: 200, body: {
    withGap: { count: 1, first: [instance] }, retentionMs: 7 * day,
    recovery: { atRisk: { instances: 3, oldestReadAt: "1970-01-01T00:00:01.000Z" }, givenUp: { count: 1, first: [instance] },
      actionHistory: { checkedAt: "1970-01-01T00:00:02.000Z", isLate: false, isCompared: true, entries: 9, damaged: 1, missing: 0, unmarked: 1, indexLosses: [], uncountedTables: ["bpmn_platform.audit_work_events"] } },
  } });
  assert.deepEqual(asked, [3.5 * day]);
});

test("instances whose record cannot be read are counted in the answer without their names, and each is told", async () => {
  const failures = (...ids: readonly string[]) => ids.map((processInstanceId) => new DiagnosedFailure(FailureDiagnosis.InstanceRecordDamaged, { processInstanceId }));
  const { ask, damaged, reports } = platform(async () => day, async () => ({
    withGap: { count: 3, first: [instance], damaged: failures("a", "b") }, recovery: { ...recovery, givenUp: { count: 1, first: [], damaged: failures("c") } },
  }));
  const { status, body } = await ask();
  assert.deepEqual([status, body], [200, {
    withGap: { count: 3, first: [instance], unnamed: 2 }, retentionMs: day, recovery: { atRisk: { instances: 0, oldestReadAt: null }, givenUp: { count: 1, first: [], unnamed: 1 }, actionHistory: { checkedAt: null, isLate: true } },
  }]);
  assert.deepEqual([damaged, reports.length], [["a", "b", "c"], 0]);
});

test("where the period is not known a day is taken, and an engine that does not answer hides no loss", async () => {
  for (const [retention, reported] of [[async () => null, 0], [async () => { throw new Error("private engine detail"); }, 1]] as const) {
    const { ask, asked, reports } = platform(retention, async () => ({ withGap: nobody, recovery: null }));
    assert.deepEqual(await ask(), { status: 200, body: { withGap: nobody, recovery: null, retentionMs: null } });
    assert.deepEqual(asked, [day / 2]);
    assert.equal(reports.length, reported);
  }
});

test("an engine that never answers holds the numbers up for five seconds, and the period it told last is taken", async (context) => {
  context.mock.timers.enable({ apis: ["setTimeout"] });
  let answer = async (): Promise<number | null> => await new Promise<never>(() => undefined);
  const { ask, asked, reports } = platform(async () => await answer(), none);
  /** What comes of a request whose engine is silent, and whether it still waited just before the limit. */
  const waited = async () => {
    let ended = false;
    const asking = ask().then((answered) => { ended = true; return answered; });
    await settled();
    context.mock.timers.tick(4_999);
    await settled();
    assert.equal(ended, false);
    context.mock.timers.tick(1);
    return (await asking).body as { retentionMs: number | null };
  };
  assert.equal((await waited()).retentionMs, null);
  answer = async () => 7 * day;
  await ask();
  answer = async () => await new Promise<never>(() => undefined);
  assert.equal((await waited()).retentionMs, 7 * day);
  answer = async () => { throw new Error("private engine detail"); };
  await ask();
  answer = async () => null;
  await ask();
  assert.deepEqual(asked, [day / 2, 3.5 * day, 3.5 * day, 3.5 * day, 3.5 * day]);
  assert.equal(reports.length, 3);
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
