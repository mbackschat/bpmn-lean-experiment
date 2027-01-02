/** The instances that a called one was reached through, read from the identity that the kernel gave it. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { engineCallersOf, engineCallersWithin, engineCallsWithin } from "@bpmn-lean/engine-api";
import { instanceText } from "@bpmn-lean/kernel";

const called = (caller: string, call: string, activation = 1) => instanceText({ caller, call, activation });

test("a called instance names those that called it, the nearest first and the started one last", () => {
  for (const started of ["order-1", "Prüfung 4711:\u{1F680}", "call:1:x"]) {
    const second = called(started, "Bezahlen_ü");
    const third = called(second, "Check:Credit", 12);
    assert.deepEqual(engineCallersWithin(started, third), [second, started]);
    assert.deepEqual(engineCallersWithin(started, second), [started]);
    assert.deepEqual([engineCallersOf(third), engineCallersOf(started)], [[second, started], []]);
    assert.deepEqual(engineCallersWithin(second, third), [second]);
    assert.deepEqual(engineCallersWithin(started, started), []);
    assert.deepEqual([started, second, third].map((own) => engineCallsWithin(started, own)), [[], ["Bezahlen_ü"], ["Bezahlen_ü", "Check:Credit"]], "the way, the first call first");
  }
});

test("an identity that does not lead to the hosting instance names nobody", () => {
  const third = called(called("order-1", "Pay"), "Check");
  for (const own of [called("order-2", "Pay"), "order-1-copy", "call:", "call:7", "call:7:order-1", "call:7:order-1:3:Pay", "call:9:order-1:3:Pay:1", "call:7:order-1:3:Pay:0", "call:7:order-1:3:Pay:1x",
    "call:07:order-1:3:Pay:1", "call:7:order-1:0::1", `${third}:1`, "call:99999999999999999999:order-1:3:Pay:1"]) {
    assert.deepEqual(engineCallersWithin("order-1", own), [], own);
    assert.equal(engineCallsWithin("order-1", own), null, own);
  }
});
