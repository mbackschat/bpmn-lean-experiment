/** The contract of a task that asks for no entries: its completion carries none, and its detail says when the model expects some. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodePublicTaskDetail, decodeWorkCompletionRequest, decodeWorkCompletionResult } from "@bpmn-lean/platform-contracts";

const taskId = { processInstanceId: "I", elementId: "Review", activation: 1 };
const request = { taskId, expectedClaimGeneration: 1, submittedValues: [] };
const workTask = (form: object = {}) => ({
  hostingInstance: {
    processInstanceId: "I",
    definition: {
      processId: "P", version: 1, semanticProfile: "bpmn-2.0.2", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
      source: { kind: "bpmnSource", id: "p.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" },
    },
  },
  task: { id: taskId, name: "Review", state: "active", metadata: { assignment: { candidates: [{ kind: "group", id: "reviewers" }] }, ...form } },
  claimGeneration: 1,
  claim: { actorId: "demo-user", generation: 1 },
  claimableByCurrentActor: false,
});

test("a completion without entries has an empty list, and nothing beside it", () => {
  assert.deepEqual(decodeWorkCompletionRequest(request), request);
  assert.deepEqual(decodeWorkCompletionRequest({ ...request, shownVersion: "v" }), { ...request, shownVersion: "v" });
  const value = { key: "approved", value: { kind: "boolean", value: true } };
  for (const refused of [
    { ...request, submittedValues: [value, value] }, { ...request, submittedValues: null }, { ...request, submittedValues: undefined },
    { ...request, shownVersions: [] }, { ...request, shownVersion: "" }, { ...request, shownVersion: 1 }, { ...request, expectedClaimGeneration: 0 },
  ]) assert.throws(() => decodeWorkCompletionRequest(refused), TypeError, JSON.stringify(refused));
});

test("only the detail of a task without a form says what its completion means", () => {
  const detail = { workTask: workTask(), form: null };
  assert.deepEqual(decodePublicTaskDetail(detail), detail);
  const taken = { from: "Out", value: { kind: "string", value: "old" }, to: "Result", replaced: { kind: "absent" } };
  const takesOver = { kind: "takesOver", values: [taken], computed: [], copiedNowhere: [], version: "v" };
  for (const emptyCompletion of [{ kind: "refused" }, { kind: "missing", names: ["Out", "Note"] }, { kind: "notKnown" }, takesOver, { ...takesOver, copiedNowhere: ["Note"] }, { ...takesOver, values: [], copiedNowhere: ["Note"] }, { ...takesOver, values: [], computed: ["Far"] }]) {
    assert.deepEqual(decodePublicTaskDetail({ ...detail, emptyCompletion }), { ...detail, emptyCompletion });
  }
  for (const emptyCompletion of [
    undefined, true, {}, { kind: "other" }, { kind: "refused", values: [] }, { kind: "missing" }, { kind: "missing", names: [] }, { kind: "missing", names: [""] }, { ...takesOver, values: [] }, { ...takesOver, version: "" },
    { ...takesOver, copiedNowhere: [""] }, { ...takesOver, copiedNowhere: undefined }, { ...takesOver, computed: undefined }, { ...takesOver, computed: [""] },
    { ...takesOver, values: [{ ...taken, to: "" }] }, { ...takesOver, values: [{ from: "Out", value: taken.value, to: "Result" }] },
  ]) assert.throws(() => decodePublicTaskDetail({ ...detail, emptyCompletion }), TypeError, JSON.stringify(emptyCompletion));
  assert.throws(() => decodePublicTaskDetail({
    workTask: workTask({ form: { fields: [{ key: "approved", type: "boolean" }] } }), emptyCompletion: { kind: "refused" },
    form: { fields: [{ key: "approved", type: "boolean", currentValue: { kind: "absent" }, compatibility: "compatible" }] },
  }), /public fields/u);
});

test("a completion refused because the model expects entries says so, and for which names where they are known", () => {
  const result = { state: "rejected", actionId: "a", taskId, engineResult: { kind: "semantic", outcome: "rejected", reason: "entriesExpected" } };
  assert.deepEqual(decodeWorkCompletionResult(result), result);
  const withNames = (names: unknown, reason = "entriesExpected") => ({ ...result, engineResult: { ...result.engineResult, reason, names } });
  assert.deepEqual(decodeWorkCompletionResult(withNames(["Out"])), withNames(["Out"]));
  for (const wrong of [withNames([]), withNames("Out"), withNames([""]), withNames(["Out"], "taskNotOpen")]) assert.throws(() => decodeWorkCompletionResult(wrong), TypeError);
});
