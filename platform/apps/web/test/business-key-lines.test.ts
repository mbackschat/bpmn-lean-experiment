import assert from "node:assert/strict";
import { test } from "node:test";

import { businessKeyLines } from "../src/business-key-lines.ts";

const order = { processId: "Order", businessKey: "4711" };
const credit = { processId: "Check credit", businessKey: "K-88" };

test("a task shows its own process's key first and then the original one's", () => {
  assert.deepEqual(businessKeyLines({ thisProcess: credit, originalProcess: order }), ["This process · Check credit · K-88", "Original process · Order · 4711"]);
});

test("a called process without a key shows only the original one, so that its key is never taken for the own", () => {
  assert.deepEqual(businessKeyLines({ originalProcess: order }), ["Original process · Order · 4711"]);
});

test("a task directly in the started instance has one line, and equal keys are shown once", () => {
  assert.deepEqual(businessKeyLines({ thisProcess: order }), ["This process · Order · 4711"]);
  assert.deepEqual(businessKeyLines({ thisProcess: { ...credit, businessKey: "4711" }, originalProcess: order }), ["This process · Check credit · 4711"]);
});

test("a key of a process in between stands between the two, even where the other two are equal", () => {
  const payment = { processId: "Payment", businessKey: "PAY-22" };
  assert.deepEqual(businessKeyLines({ thisProcess: credit, between: [payment], originalProcess: order }),
    ["This process · Check credit · K-88", "Process in between · Payment · PAY-22", "Original process · Order · 4711"]);
  assert.deepEqual(businessKeyLines({ between: [payment] }), ["Process in between · Payment · PAY-22"]);
});

test("a task whose instances have no known key shows nothing of it", () => {
  assert.deepEqual(businessKeyLines(undefined), []);
});
