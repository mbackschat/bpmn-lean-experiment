import assert from "node:assert/strict";
import test from "node:test";

import { decodeDefinitionCallsResponse } from "@bpmn-lean/platform-contracts";

const steps = { listed: [], more: 0, cycle: null };
const answer = {
  processId: "Check", version: 1, state: "registered", waitsFor: null, refusal: null, pendingCallers: { listed: [], more: 0 }, areProcessesKnown: true, numbers: [],
  calls: { listed: [], more: 0, changes: { listed: [], more: 0 }, steps },
  callersInForce: { listed: [], total: 0, behind: 0, nextCursor: null }, olderCallers: { listed: [], more: 0 },
};

test("an answer about calls counts the callers it lacks, exactly where it lacks any", () => {
  assert.deepEqual(decodeDefinitionCallsResponse(answer), answer);
  const lacking = { ...answer, callersInForce: { ...answer.callersInForce, total: 2, unnamed: 2 }, olderCallers: { ...answer.olderCallers, unnamed: 1 } };
  assert.deepEqual(decodeDefinitionCallsResponse(lacking), lacking);
  for (const unnamed of [0, -1, 1.5, "1", null]) {
    assert.throws(() => decodeDefinitionCallsResponse({ ...answer, callersInForce: { ...answer.callersInForce, unnamed } }), TypeError, String(unnamed));
    assert.throws(() => decodeDefinitionCallsResponse({ ...answer, olderCallers: { ...answer.olderCallers, unnamed } }), TypeError, String(unnamed));
  }
});

test("only a version that waits can need an operator to come into use", () => {
  const waits = { ...answer, state: "pending" };
  assert.deepEqual(decodeDefinitionCallsResponse({ ...waits, needsOperator: true }), { ...waits, needsOperator: true });
  for (const wrong of [{ ...waits, needsOperator: false }, { ...answer, needsOperator: true }]) assert.throws(() => decodeDefinitionCallsResponse(wrong), TypeError);
});

test("steps that nobody can tell are no steps at all", () => {
  const withSteps = (changed: object) => ({ ...answer, calls: { ...answer.calls, steps: { ...steps, ...changed } } });
  assert.deepEqual(decodeDefinitionCallsResponse(withSteps({ isUnknown: true })), withSteps({ isUnknown: true }));
  for (const changed of [{ isUnknown: false }, { isUnknown: true, more: 1 }, { isUnknown: true, listed: [{ processId: "Check", file: "Check" }] },
    { isUnknown: true, cycle: { processId: "Check", file: "Order", calledFrom: "Check" } }]) {
    assert.throws(() => decodeDefinitionCallsResponse(withSteps(changed)), TypeError, JSON.stringify(changed));
  }
});
