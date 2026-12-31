/** When local mode asks for business keys by itself, and how that ends. */
import assert from "node:assert/strict";
import { mock, test } from "node:test";

import { startBusinessKeyRounds } from "../src/local-business-keys.ts";

const settle = async (): Promise<void> => { for (let turn = 0; turn < 20; turn += 1) await Promise.resolve(); };

test("a round comes after every pause and not at the start, one that fails is told, and none follows a closing", async () => {
  mock.timers.enable({ apis: ["setTimeout"] });
  try {
    const broken = new Error("the store is busy");
    const failures: unknown[] = [];
    let rounds = 0;
    const running = Promise.withResolvers<void>();
    let isClosing = () => false;
    const resource = startBusinessKeyRounds({ round: async (closing) => {
      rounds += 1;
      isClosing = closing;
      if (rounds === 1) throw broken;
      if (rounds === 2) await running.promise;
    } }, 1_000, (error) => { failures.push(error); });
    await settle();
    assert.equal(rounds, 0);
    const pass = async (ms: number) => { mock.timers.tick(ms); await settle(); };
    await pass(999);
    assert.equal(rounds, 0);
    await pass(1);
    assert.deepEqual([rounds, failures], [1, [broken]]);
    await pass(1_000);
    await pass(5_000);
    assert.deepEqual([rounds, isClosing()], [2, false], "a round waits for the one before it");
    let closed = false;
    const closing = Promise.resolve(resource.close()).then(() => { closed = true; });
    await settle();
    assert.deepEqual([closed, isClosing()], [false, true]);
    running.resolve();
    await closing;
    await pass(60_000);
    assert.equal(rounds, 2);
  } finally {
    mock.timers.reset();
  }
});
