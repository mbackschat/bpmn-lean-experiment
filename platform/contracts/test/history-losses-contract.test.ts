import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeHistoryLossesApiResponse, decodePublicHistoryLosses, historyLossesPath, matchHistoryLossesPath, maximumCountedHistories, maximumNamedHistories } from "@bpmn-lean/platform-contracts";

const instance = (processInstanceId: string) => ({ processInstanceId, definition: {
  processId: "Order", version: 1, source: { kind: "bpmnSource", id: "order.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: "UTF-8", decodedAs: "UTF-8" },
  semanticProfile: "bpmn-2.0.2", sourceOverlay: null, startCapabilities: { messageStarts: [], timerStarts: [] },
} });
const listed = (count: number) => ({ count, first: Array.from({ length: Math.min(count, maximumNamedHistories) }, (_, index) => instance(`order-${index}`)) });
const recovery = { atRisk: { instances: 3, oldestReadAt: "2026-12-28T00:00:00.000Z" }, unknown: { ...listed(1), since: "2026-12-27T00:00:00.000Z" }, givenUp: listed(51) };
const losses = { withGap: listed(2), recovery, retentionMs: 604_800_000 };

test("counts, the instances named, the oldest reading and the retention period are read as they are, and what is not known is null", () => {
  assert.deepEqual(decodePublicHistoryLosses(losses), losses);
  const unknown = { withGap: listed(0), recovery: null, retentionMs: null };
  assert.deepEqual(decodePublicHistoryLosses(unknown), unknown);
  assert.deepEqual(decodeHistoryLossesApiResponse({ error: { code: "forbidden", message: "no" } }), { error: { code: "forbidden", message: "no" } });
});

test("an answer that says something else is refused", () => {
  for (const wrong of [
    { ...losses, more: true }, { ...losses, retentionMs: 0 }, { withGap: listed(1), retentionMs: null },
    ...[-1, maximumCountedHistories + 1].map((count) => ({ ...losses, withGap: { ...listed(50), count } })),
    ...[{ count: 2, first: listed(1).first }, { count: 1, first: listed(2).first }, { count: 51, first: [...listed(50).first, instance("more")] }, { count: 1, first: ["order-0"] }]
      .map((withGap) => ({ ...losses, withGap })),
    ...[{ instances: 0, oldestReadAt: "2026-12-28T00:00:00.000Z" }, { instances: 1, oldestReadAt: "yesterday" }, null]
      .map((atRisk) => ({ ...losses, recovery: { ...recovery, atRisk } })),
    { ...losses, recovery: { atRisk: recovery.atRisk, givenUp: listed(0) } },
    ...[listed(1), { ...listed(1), since: null }, { ...listed(0), since: "2026-12-27T00:00:00.000Z" }, { ...listed(1), since: "yesterday" }]
      .map((unknown) => ({ ...losses, recovery: { ...recovery, unknown } })),
  ]) assert.throws(() => decodePublicHistoryLosses(wrong), TypeError);
});

test("the path takes no query", () => {
  assert.equal(matchHistoryLossesPath(historyLossesPath()), true);
  assert.equal(matchHistoryLossesPath("/api/v1/incidents"), false);
  assert.throws(() => matchHistoryLossesPath(`${historyLossesPath()}?all=1`), TypeError);
});
