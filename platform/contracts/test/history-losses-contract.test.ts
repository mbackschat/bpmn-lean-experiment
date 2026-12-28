import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeHistoryLossesApiResponse, decodePublicHistoryLosses, historyLossesPath, matchHistoryLossesPath, maximumCountedHistories } from "@bpmn-lean/platform-contracts";

const losses = { withGap: 2, atRisk: { instances: 3, oldestReadAt: "2026-12-28T00:00:00.000Z" }, retentionMs: 604_800_000 };

test("counts, the oldest reading and the retention period are read as they are, and what is not known is null", () => {
  assert.deepEqual(decodePublicHistoryLosses(losses), losses);
  const unknown = { withGap: 0, atRisk: null, retentionMs: null };
  assert.deepEqual(decodePublicHistoryLosses(unknown), unknown);
  assert.deepEqual(decodeHistoryLossesApiResponse({ error: { code: "forbidden", message: "no" } }), { error: { code: "forbidden", message: "no" } });
});

test("an answer that says something else is refused", () => {
  for (const wrong of [
    { ...losses, more: true }, { ...losses, withGap: -1 }, { ...losses, withGap: maximumCountedHistories + 1 }, { ...losses, retentionMs: 0 },
    { ...losses, atRisk: { instances: 0, oldestReadAt: "2026-12-28T00:00:00.000Z" } }, { ...losses, atRisk: { instances: 1, oldestReadAt: "yesterday" } },
    { withGap: 1, retentionMs: null },
  ]) assert.throws(() => decodePublicHistoryLosses(wrong), TypeError);
});

test("the path takes no query", () => {
  assert.equal(matchHistoryLossesPath(historyLossesPath()), true);
  assert.equal(matchHistoryLossesPath("/api/v1/incidents"), false);
  assert.throws(() => matchHistoryLossesPath(`${historyLossesPath()}?all=1`), TypeError);
});
