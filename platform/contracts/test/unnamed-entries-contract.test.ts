import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeDefinitionListResponse, decodeDefinitionScheduleListResponse, decodeDefinitionVersionListResponse, decodeTimerStartListResponse } from "@bpmn-lean/platform-contracts";

const definition = {
  processId: "Order", version: 1, semanticProfile: "profile", sourceOverlay: null, startCapabilities: { messageStarts: [], timerStarts: [] },
  source: { kind: "bpmnSource", id: "order.bpmn", sha256: "a".repeat(64), byteLength: 42, declaredEncoding: null, decodedAs: "UTF-8" },
};

test("a list says how many entries it lacks exactly when it lacks any", () => {
  for (const [decode, whole] of [
    [decodeDefinitionListResponse, { definitions: [definition] }],
    [decodeDefinitionVersionListResponse, { processId: "Order", versions: [definition] }],
    [decodeDefinitionVersionListResponse, { processId: "Order", versions: [definition], pending: [1] }],
    [decodeDefinitionScheduleListResponse, { definition, schedules: [] }],
    [decodeTimerStartListResponse, { timerStarts: [], more: false }],
  ] as const) {
    assert.deepEqual(decode(whole), whole);
    assert.deepEqual(decode({ ...whole, unnamed: 3 }), { ...whole, unnamed: 3 });
    for (const unnamed of [0, -1, 1.5, "3", null, undefined]) assert.throws(() => decode({ ...whole, unnamed }), TypeError, `${decode.name} ${String(unnamed)}`);
  }
});
