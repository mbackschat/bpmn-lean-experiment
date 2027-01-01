import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeHistoryLossesApiResponse, decodePublicHistoryLosses, historyLossesPath, matchHistoryLossesPath, maximumCountedHistories, maximumNamedHistories } from "@bpmn-lean/platform-contracts";

const instance = (processInstanceId: string) => ({ processInstanceId, definition: {
  processId: "Order", version: 1, source: { kind: "bpmnSource", id: "order.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: "UTF-8", decodedAs: "UTF-8" },
  semanticProfile: "bpmn-2.0.2", sourceOverlay: null, startCapabilities: { messageStarts: [], timerStarts: [] },
} });
const listed = (count: number) => ({ count, first: Array.from({ length: Math.min(count, maximumNamedHistories) }, (_, index) => instance(`order-${index}`)) });
const recovery = { atRisk: { instances: 3, oldestReadAt: "2026-12-28T00:00:00.000Z" }, givenUp: listed(51), actionHistory: { checkedAt: null, isLate: false } };
const check = { checkedAt: "2027-01-02T03:12:00.000Z", isLate: false, isCompared: true, entries: 1_200, damaged: 2, missing: 1, unmarked: 0, indexLosses: [], uncountedTables: ["bpmn_platform.audit_work_events"] };
const losses = { withGap: listed(2), recovery, retentionMs: 604_800_000 };

test("counts, the instances named, the oldest reading and the retention period are read as they are, and what is not known is null", () => {
  assert.deepEqual(decodePublicHistoryLosses(losses), losses);
  const unknown = { withGap: listed(0), recovery: null, retentionMs: null };
  assert.deepEqual(decodePublicHistoryLosses(unknown), unknown);
  assert.deepEqual(decodeHistoryLossesApiResponse({ error: { code: "forbidden", message: "no" } }), { error: { code: "forbidden", message: "no" } });
});

test("the last check of the action history is read as it is, and numbers that no check can find are refused", () => {
  const loss = { index: "bpmn_platform.audit_work_actor_ordinal_idx", table: "bpmn_platform.audit_work_events", entries: 2 };
  const withCheck = (actionHistory: unknown) => ({ ...losses, recovery: { ...recovery, actionHistory } });
  for (const actionHistory of [{ checkedAt: null, isLate: true }, check, { ...check, isLate: true, isCompared: false }, { ...check, entries: 0, damaged: 0, missing: 0 }, { ...check, unmarked: 3 }, { ...check, indexLosses: [loss, { ...loss, entries: null }] }]) {
    assert.deepEqual(decodePublicHistoryLosses(withCheck(actionHistory)), withCheck(actionHistory));
  }
  for (const wrong of [undefined, null, {}, [null], [{ ...loss, entries: 0 }], [{ ...loss, entries: undefined }], [{ ...loss, table: "audit; DROP" }], [{ ...loss, index: 1 }], [{ ...loss, more: 1 }]]) {
    assert.throws(() => decodePublicHistoryLosses(withCheck({ ...check, indexLosses: wrong })), TypeError, JSON.stringify(wrong));
  }
  for (const wrong of [undefined, null, "audit", [null], ["audit_work_events"], ["audit.events; DROP"]]) {
    assert.throws(() => decodePublicHistoryLosses(withCheck({ ...check, uncountedTables: wrong })), TypeError, JSON.stringify(wrong));
  }
  const { checkedAt: _, ...withoutTime } = check;
  for (const wrong of [undefined, null, withoutTime, { ...check, checkedAt: null }, { checkedAt: null }, { ...check, more: 1 }, { ...check, checkedAt: "today" }, { ...check, isLate: null }, { ...check, damaged: -1 }, { ...check, entries: 2 }, { ...check, unmarked: 4 }, { ...check, unmarked: undefined }]) {
    assert.throws(() => decodePublicHistoryLosses(withCheck(wrong)), TypeError);
  }
});

test("an answer that says something else is refused", () => {
  for (const wrong of [
    { ...losses, more: true }, { ...losses, retentionMs: 0 }, { withGap: listed(1), retentionMs: null },
    ...[-1, maximumCountedHistories + 1].map((count) => ({ ...losses, withGap: { ...listed(50), count } })),
    ...[{ count: 2, first: listed(1).first }, { count: 1, first: listed(2).first }, { count: 51, first: [...listed(50).first, instance("more")] }, { count: 1, first: ["order-0"] }]
      .map((withGap) => ({ ...losses, withGap })),
    ...[{ instances: 0, oldestReadAt: "2026-12-28T00:00:00.000Z" }, { instances: 1, oldestReadAt: "yesterday" }, null]
      .map((atRisk) => ({ ...losses, recovery: { ...recovery, atRisk } })),
    { ...losses, recovery: { atRisk: recovery.atRisk } }, { ...losses, recovery: { ...recovery, unknown: listed(0) } },
  ]) assert.throws(() => decodePublicHistoryLosses(wrong), TypeError);
});

test("a list says how many of the instances it counts it cannot name, exactly when there are any", () => {
  const [some, all] = [{ count: 60, first: listed(47).first, unnamed: 3 }, { count: 1, first: [], unnamed: 1 }];
  const answer = { ...losses, withGap: some, recovery: { ...recovery, givenUp: all } };
  assert.deepEqual(decodePublicHistoryLosses(answer), answer);
  for (const withGap of [{ ...some, unnamed: 2 }, { ...some, unnamed: 4 }, ...[0, -1, 1.5, "3", null, undefined].map((unnamed) => ({ ...listed(2), unnamed }))]) {
    assert.throws(() => decodePublicHistoryLosses({ ...losses, withGap }), TypeError);
  }
});

test("the path takes no query", () => {
  assert.equal(matchHistoryLossesPath(historyLossesPath()), true);
  assert.equal(matchHistoryLossesPath("/api/v1/incidents"), false);
  assert.throws(() => matchHistoryLossesPath(`${historyLossesPath()}?all=1`), TypeError);
});
