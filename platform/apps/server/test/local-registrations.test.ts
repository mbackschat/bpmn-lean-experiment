import assert from "node:assert/strict";
import { test } from "node:test";

import { startRegistrationRounds } from "../src/local-registrations.ts";

test("a round follows each round, and closing waits for the running one and begins no further", async () => {
  const due: (() => void)[] = [];
  const answers: (() => void)[] = [];
  let rounds = 0;
  const registrations = startRegistrationRounds({
    service: { reconcileAll: async () => { rounds += 1; await new Promise<void>((resolve) => { answers.push(resolve); }); } },
    reportFailure: (error) => { throw error; },
    wait: (run) => { due.push(run); return undefined as never; },
  });
  assert.deepEqual([rounds, due.length], [0, 1], "the server's start made the first recovery itself");
  due[0]!();
  answers[0]!();
  await new Promise((resolve) => { setImmediate(resolve); });
  assert.deepEqual([rounds, due.length], [1, 2]);
  due[1]!();
  let closed = false;
  const closing = Promise.resolve(registrations.close()).then(() => { closed = true; });
  await new Promise((resolve) => { setImmediate(resolve); });
  assert.equal(closed, false);
  answers[1]!();
  await closing;
  assert.deepEqual([rounds, due.length], [2, 2]);
});
