import assert from "node:assert/strict";
import { test } from "node:test";

import { UnsentStarts } from "@bpmn-lean/platform-definitions";

import { startRegistrationRounds } from "../src/local-registrations.ts";

test("a round follows each round, and closing waits for the running one and begins no further", async () => {
  const due: (() => void)[] = [];
  const answers: (() => void)[] = [];
  let rounds = 0;
  const registrations = startRegistrationRounds({
    service: { reconcileAll: async () => { rounds += 1; await new Promise<void>((resolve) => { answers.push(resolve); }); } },
    direct: { unsent: new UnsentStarts(), service: { sendReserved: async () => undefined } },
    message: { unsent: new UnsentStarts(), service: { sendReserved: async () => undefined } },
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

test("a round sends each unsent start once, keeps every one that failed, and reports a failure once, but not that one still cannot be sent", async () => {
  const due: (() => void)[] = [];
  const reported: unknown[] = [];
  const asked: string[] = [];
  const unsent = new UnsentStarts();
  for (const id of ["goes", "stays", "fails"]) unsent.add(id);
  const failure = new Error("the database is locked");
  let isLocked = true;
  let nowMs = 0;
  const rounds = startRegistrationRounds({
    service: { reconcileAll: async () => { asked.push("versions"); } },
    direct: { unsent, service: { sendReserved: async (id) => {
      asked.push(id);
      if (id === "goes" || (id === "fails" && !isLocked)) return;
      if (id === "stays") unsent.add(id);
      throw id === "stays" ? new Error("the engine still takes no start") : failure;
    } } },
    message: { unsent: new UnsentStarts(), service: { sendReserved: async () => undefined } },
    reportFailure: (error) => { reported.push(error); },
    now: () => nowMs,
    wait: (run) => { due.push(run); return undefined as never; },
  });
  // Asked again after 10 seconds, then after 20: the round between them leaves both alone.
  for (const [round, atMs] of [[0, 0], [1, 10_000], [2, 20_000], [3, 30_000]] as const) {
    if (round === 3) isLocked = false;
    nowMs = atMs;
    due[round]!();
    await new Promise((resolve) => { setImmediate(resolve); });
  }
  await rounds.close();
  assert.deepEqual(asked, ["versions", "goes", "stays", "fails", "versions", "stays", "fails", "versions", "versions", "stays", "fails"], "a start waits for its version's registration");
  assert.deepEqual(reported, [failure]);
});
