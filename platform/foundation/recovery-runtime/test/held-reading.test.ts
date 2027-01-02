import assert from "node:assert/strict";
import { test } from "node:test";

import { HeldReading } from "@bpmn-lean/platform-recovery-runtime";

/** A reading whose end the test decides. */
function held() {
  let now = 0;
  const begun: PromiseWithResolvers<number>[] = [];
  const failures: unknown[] = [];
  const reading = new HeldReading<number>({
    read: async () => { const next = Promise.withResolvers<number>(); begun.push(next); return await next.promise; }, heldForMs: 100, now: () => now, reportFailure: (error) => { failures.push(error); },
  });
  return { reading, begun, failures, pass: (ms: number) => { now += ms; } };
}

test("nobody who looks waits, and one reading at a time is made for all", async () => {
  const { reading, begun, pass } = held();
  assert.deepEqual([reading.look(), reading.look(), begun.length], [null, null, 1]);
  const needed = reading.need();
  begun[0]!.resolve(7);
  assert.equal(await needed, 7, "who cannot do without waits for the one that runs");
  await reading.settled();
  pass(99);
  assert.deepEqual([reading.look(), begun.length], [7, 1]);
  pass(1);
  assert.deepEqual([reading.look(), await reading.need(), begun.length], [7, 7, 2], "the last value stands while the next one is read");
  begun[1]!.resolve(8);
  await reading.settled();
  assert.deepEqual([reading.look(), begun.length], [8, 2]);
});

test("a reading that fails is told once, keeps the last value and is begun again by the next look", async () => {
  const { reading, begun, failures, pass } = held();
  const needed = reading.need();
  begun[0]!.reject(new Error("first"));
  await assert.rejects(needed, /first/u);
  assert.equal(reading.look(), null);
  begun[1]!.reject(new Error("second"));
  await reading.settled();
  assert.equal(failures.length, 1);
  assert.equal(reading.look(), null);
  begun[2]!.resolve(7);
  await reading.settled();
  pass(100);
  assert.equal(reading.look(), 7);
  begun[3]!.reject(new Error("third"));
  await reading.settled();
  assert.deepEqual([reading.look(), begun.length, failures.length], [7, 5, 2], "told again after one came through");
});

test("a reading that fails is begun again only after a pause of three times what it took, but at once for who cannot do without", async () => {
  const { reading, begun, pass } = held();
  assert.equal(reading.look(), null);
  pass(5_000);
  begun[0]!.reject(new Error("the time of the statement is over"));
  await reading.settled();
  pass(14_999);
  assert.deepEqual([reading.look(), begun.length], [null, 1]);
  const needed = reading.need();
  assert.equal(begun.length, 2);
  begun[1]!.reject(new Error("again, and at once"));
  await assert.rejects(needed, /again/u);
  assert.deepEqual([reading.look(), begun.length], [null, 3], "one that took no time costs nothing to repeat");
  begun[2]!.resolve(7);
  await reading.settled();
  assert.equal(reading.look(), 7);
});
