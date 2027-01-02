import assert from "node:assert/strict";
import { test } from "node:test";

import { SharedReading } from "@bpmn-lean/platform-postgresql-runtime/shared-reading";

/** Readings that end when the test says so, each with its number as its value. */
function readings(sharedForMs: number | ((tookMs: number) => number) = 2_000, meanwhileForMs?: number) {
  const begun: PromiseWithResolvers<number>[] = [];
  const clock = { ms: 0 };
  const shared = new SharedReading<number>(async () => {
    const reading = Promise.withResolvers<number>();
    begun.push(reading);
    return await reading.promise;
  }, sharedForMs, () => clock.ms, meanwhileForMs);
  return { begun, clock, shared, end: (number: number) => { begun[number - 1]!.resolve(number); } };
}
const earlier = (value: number) => ({ value, isEarlier: true });

test("everybody who looks while a reading runs or soon after it gets that one, and is told that it began before", async () => {
  const { begun, clock, shared, end } = readings();
  const looks = [shared.look(), shared.look(), shared.look()];
  assert.equal(begun.length, 1);
  end(1);
  assert.deepEqual(await Promise.all(looks), [{ value: 1, isEarlier: false }, earlier(1), earlier(1)]);
  clock.ms = 1_999;
  assert.deepEqual(await shared.look(), earlier(1));
  clock.ms = 2_000;
  const later = shared.look();
  end(2);
  assert.deepEqual(await later, { value: 2, isEarlier: false });
  assert.equal(begun.length, 2);
});

test("a reading can be shared for the longer the longer it took", async () => {
  const { begun, clock, shared, end } = readings((tookMs) => Math.min(2_000, 10 * tookMs));
  for (const [number, tookMs, sharedForMs] of [[1, 0, 0], [2, 15, 150], [3, 600, 2_000]] as const) {
    const look = shared.look();
    clock.ms += tookMs;
    end(number);
    assert.deepEqual(await look, { value: number, isEarlier: false });
    clock.ms += sharedForMs - 1;
    if (sharedForMs > 0) assert.deepEqual(await shared.look(), earlier(number));
    clock.ms += 1;
    assert.equal(begun.length, number);
  }
});

test("a failed reading reaches those who waited for it, and the next look reads again", async () => {
  const { begun, shared, end } = readings();
  const waiting = [shared.look(), shared.look()];
  begun[0]!.reject(new Error("the store is away"));
  for (const look of waiting) await assert.rejects(look, /the store is away/u);
  const next = shared.look();
  end(2);
  assert.deepEqual(await next, { value: 2, isEarlier: false });
});

test("who needs a newer reading gets one that begins after the running one, together with all who need one by then", async () => {
  for (const fails of [false, true]) {
    const { begun, shared, end } = readings();
    const first = shared.look();
    const renewed = [shared.renew(), shared.renew()];
    await new Promise(setImmediate);
    assert.equal(begun.length, 1, "never two at once");
    if (fails) {
      begun[0]!.reject(new Error("away"));
      await assert.rejects(first);
    } else {
      end(1);
      await first;
    }
    await new Promise(setImmediate);
    assert.equal(begun.length, 2);
    const tooLate = shared.renew();
    end(2);
    assert.deepEqual(await Promise.all(renewed), [2, 2]);
    await new Promise(setImmediate);
    end(3);
    assert.equal(await tooLate, 3, "the second one had begun before");
    assert.deepEqual(await shared.look(), earlier(3));
  }
});

test("each one who needs a newer reading while none runs gets one of its own time", async () => {
  const { begun, shared, end } = readings();
  for (const number of [1, 2, 3]) {
    const renewed = shared.renew();
    await new Promise(setImmediate);
    assert.equal(begun.length, number);
    end(number);
    assert.equal(await renewed, number);
  }
});

test("nobody waits for a reading that only replaces another, but whoever looks after a pause gets no old one", async () => {
  const { begun, clock, shared, end } = readings(2_000, 1_000);
  const first = shared.look();
  end(1);
  assert.deepEqual(await first, { value: 1, isEarlier: false }, "the very first look has nothing to get meanwhile");
  clock.ms = 2_000;
  assert.deepEqual([await shared.look(), await shared.look(), begun.length], [earlier(1), earlier(1), 2], "one reading runs for both of them");
  end(2);
  await new Promise(setImmediate);
  assert.deepEqual([await shared.look(), begun.length], [earlier(2), 2]);
  clock.ms = 4_999;
  assert.deepEqual([await shared.look(), begun.length], [earlier(2), 3]);
  begun[2]!.reject(new Error("the store is away"));
  await new Promise(setImmediate);
  assert.deepEqual([await shared.look(), begun.length], [earlier(2), 4], "a failed one is begun again by the next look");
  begun[3]!.reject(new Error("the store is away"));
  await new Promise(setImmediate);
  clock.ms = 5_000;
  const waiting = shared.look();
  begun[4]!.reject(new Error("the store is away"));
  await assert.rejects(waiting, /the store is away/u, "and is told once there is nothing to give meanwhile");
  const last = shared.look();
  end(6);
  assert.deepEqual(await last, { value: 6, isEarlier: false });
});

test("refuses to share for no time", () => {
  for (const time of [0, -1, 0.5, Number.NaN]) assert.throws(() => new SharedReading(async () => 1, time), TypeError);
});
