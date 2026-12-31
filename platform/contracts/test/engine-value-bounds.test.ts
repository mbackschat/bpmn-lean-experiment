/** What fits a text field: the engine counts bytes and the form characters, and the person is told characters. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodePublicTaskDetail, engineTextMaximumBytes, textFieldRoom } from "@bpmn-lean/platform-contracts";

test("a text field tells how many characters still fit, by the field's own maximum or by the engine's bytes", () => {
  assert.equal(engineTextMaximumBytes, 8_192);
  assert.equal(textFieldRoom("", 200), 200);
  assert.equal(textFieldRoom("a".repeat(150), 200), 50);
  assert.equal(textFieldRoom("", 10_000), 8_192);
  assert.equal(textFieldRoom("a".repeat(8_192), 10_000), 0);
  assert.equal(textFieldRoom("ä".repeat(4_084), 10_000), 24);
  assert.equal(textFieldRoom("ä".repeat(4_096)), 0);
});

test("a text that does not fit tells how many characters at its end have to go", () => {
  assert.equal(textFieldRoom("a".repeat(8_193), 10_000), -1);
  assert.equal(textFieldRoom("a".repeat(9_000)), -808);
  assert.equal(textFieldRoom("ä".repeat(4_097), 10_000), -1);
  assert.equal(textFieldRoom(`${"a".repeat(8_190)}€`), -1, "one sign of three bytes does not fit into the last two");
  assert.equal(textFieldRoom("😀".repeat(2_049)), -1, "a sign of two UTF-16 units is one character");
  assert.equal(textFieldRoom("😀".repeat(21), 20), -1);
  assert.equal(textFieldRoom("a".repeat(8_300), 8_200), -108);
});

test("the task detail calls no current text compatible that a completion would refuse", () => {
  const definition = {
    processId: "Order", version: 1, semanticProfile: "bpmn-2.0.2", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
    source: { kind: "bpmnSource", id: "order.bpmn", sha256: "a".repeat(64), byteLength: 42, declaredEncoding: null, decodedAs: "UTF-8" },
  };
  const detail = (value: string, compatibility: string) => ({
    workTask: {
      task: { id: { processInstanceId: "order-1", elementId: "Review", activation: 1 }, name: null, state: "active", metadata: { assignment: { candidates: [{ kind: "group", id: "reviewers" }] } } },
      hostingInstance: { processInstanceId: "order-1", definition }, claimGeneration: 0, claim: null, claimableByCurrentActor: true,
      catalogPresentation: { worklistPriority: 50 },
    },
    form: {
      schemaVersion: "bpmn-lean-structured-task-form/v1",
      catalogIdentity: { processId: "Order", version: 1, sourceSha256: "a".repeat(64), semanticProfile: "bpmn-2.0.2" },
      taskDefinition: {
        elementId: "Review", description: "Review the order.", worklistPriority: 50,
        form: {
          schemaVersion: "bpmn-lean-structured-form/v1", resolutionVariable: "resolution",
          fields: [{ key: "reason", label: "Reason", helpText: null, defaultValue: null, visibleForActions: "all", requiredForActions: [], kind: "text", multiline: true, minLength: 0, maxLength: 8_192 }],
          actions: [{ id: "yes", label: "Yes", intent: "primary", resolutionValue: "yes" }, { id: "no", label: "No", intent: "neutral", resolutionValue: "no" }],
        },
      },
      fields: [{ key: "reason", currentValue: { kind: "string", value }, compatibility }],
      valueVersions: ["RBNvo1WzZ4oRRq0W9-hkng"],
    },
  });
  assert.doesNotThrow(() => decodePublicTaskDetail(detail("ä".repeat(4_096), "compatible")));
  assert.throws(() => decodePublicTaskDetail(detail("ä".repeat(4_097), "compatible")), /catalog\/value relationship/u);
});
