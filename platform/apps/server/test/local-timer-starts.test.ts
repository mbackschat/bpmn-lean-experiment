/** Local mode's rounds over the timers: how much one takes up, in which order, and what a process that fails does to the others. */
import assert from "node:assert/strict";
import { mock, test } from "node:test";

import { startTimerRounds } from "../src/local-timer-starts.ts";

/** Rounds over `count` timers of which each is due until it was read; `settle` may take time on the clock or fail. */
async function withRounds(count: number, settle: (processId: string, clock: { nowMs: number }) => void, use: (rounds: Readonly<{
  read: string[]; failures: unknown[]; clock: { nowMs: number }; pass: (ms: number) => Promise<void>; close: () => void | Promise<void>;
}>) => Promise<void>): Promise<void> {
  mock.timers.enable({ apis: ["setTimeout"] });
  const clock = { nowMs: 1_000_000 };
  const readAt = new Map(Array.from({ length: count }, (_none, index) => [String(index), index - count]));
  const read: string[] = [];
  const failures: unknown[] = [];
  const rounds = startTimerRounds({
    now: () => clock.nowMs, reportFailure: (error) => { failures.push(error); },
    due: { listDue: async (nowMs, limit) => [...readAt].filter(([, at]) => at <= nowMs - 300_000).sort(([, left], [, right]) => left - right).slice(0, limit).map(([processId]) => processId) },
    timers: { settle: async (processId) => {
      read.push(processId);
      settle(processId, clock);
      readAt.set(processId, clock.nowMs);
    } },
  });
  const quiet = async (): Promise<void> => { for (let turn = 0; turn < 20_000 && !(turn > 50 && turn % 1_000 === 0); turn += 1) await Promise.resolve(); };
  try {
    await quiet();
    await use({ read, failures, clock, close: () => rounds.close(), pass: async (ms) => { clock.nowMs += ms; mock.timers.tick(ms); await quiet(); } });
  } finally {
    await rounds.close();
    mock.timers.reset();
  }
}

test("one round takes up a hundred processes, those read longest ago first, and the next one goes on ten seconds later", async () => {
  await withRounds(250, () => undefined, async ({ read, pass }) => {
    assert.deepEqual([read.length, read[0], read[99]], [100, "0", "99"]);
    await pass(9_999);
    assert.equal(read.length, 100);
    await pass(1);
    await pass(10_000);
    assert.deepEqual([read.length, read[249]], [250, "249"]);
    await pass(10_000);
    assert.equal(read.length, 250);
  });
});

test("1,500 timers are each read again within five minutes where a reading takes a tenth of a second", async () => {
  await withRounds(1_500, (_processId, clock) => { clock.nowMs += 100; }, async ({ read, pass, clock }) => {
    const beganMs = clock.nowMs - 10_000;
    while (read.length < 1_500) await pass(10_000);
    assert.ok(clock.nowMs - beganMs <= 300_000, String(clock.nowMs - beganMs));
    assert.equal(new Set(read).size, 1_500);
  });
});

test("a round takes up no further process once ten seconds are over", async () => {
  await withRounds(50, (_processId, clock) => { clock.nowMs += 4_000; }, async ({ read, pass }) => {
    assert.deepEqual(read, ["0", "1", "2"]);
    await pass(10_000);
    assert.deepEqual(read, ["0", "1", "2", "3", "4", "5"]);
  });
});

test("processes that fail are told and take no other's place", async () => {
  const failing = (processId: string): void => { if (Number(processId) < 100) throw new Error(processId); };
  await withRounds(150, failing, async ({ read, failures, pass }) => {
    assert.deepEqual([read.length, failures.length], [100, 100]);
    await pass(10_000);
    assert.deepEqual([read.length, read[100]], [150, "100"]);
    await pass(10_000);
    assert.equal(read.length, 150);
  });
});

test("a process rests longer after each failure, five minutes at most, and once it succeeds it begins with a minute again", async () => {
  let isBroken = true;
  await withRounds(1, () => { if (isBroken) throw new Error("no answer"); }, async ({ read, pass, clock }) => {
    const rests = async (count: number): Promise<number[]> => {
      const minutes: number[] = [];
      for (let triedMs = clock.nowMs, tries = read.length; minutes.length < count;) {
        await pass(10_000);
        if (read.length > tries) {
          minutes.push(Math.round((clock.nowMs - triedMs) / 60_000));
          [triedMs, tries] = [clock.nowMs, read.length];
        }
      }
      return minutes;
    };
    assert.deepEqual(await rests(5), [1, 2, 4, 5, 5]);
    isBroken = false;
    await rests(1);
    isBroken = true;
    await rests(1);
    assert.deepEqual(await rests(2), [1, 2]);
  });
});

test("processes whose failure takes ten seconds each keep no other timer from its reading every five minutes", async () => {
  for (const slow of [1, 4, 6, 12]) {
    const healthyReadAt = new Map<string, number>();
    let longestMs = 0;
    const settle = (processId: string, clock: { nowMs: number }): void => {
      if (Number(processId) < slow) {
        clock.nowMs += 10_000;
        throw new Error("no answer");
      }
      longestMs = Math.max(longestMs, clock.nowMs - (healthyReadAt.get(processId) ?? clock.nowMs));
      healthyReadAt.set(processId, clock.nowMs);
    };
    await withRounds(slow + 5, settle, async ({ pass, clock }) => {
      const beganMs = clock.nowMs;
      while (clock.nowMs < beganMs + 3_600_000) await pass(10_000);
      assert.equal(healthyReadAt.size, 5);
      for (const atMs of healthyReadAt.values()) longestMs = Math.max(longestMs, clock.nowMs - atMs);
      assert.ok(longestMs <= 330_000, `${slow} slow failures: ${longestMs}`);
    });
  }
});

test("closing begins no further process", async () => {
  await withRounds(10, () => undefined, async ({ read, pass, close }) => {
    await close();
    await pass(600_000);
    assert.equal(read.length, 10);
  });
});
