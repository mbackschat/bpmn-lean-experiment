/** Shared mode's way for the timers: a recovery Worker takes up one process and carries its timers on. */
import assert from "node:assert/strict";
import test from "node:test";

import { TimerStartWish } from "@bpmn-lean/platform-contracts";
import {
  DefinitionsRecoveryFamily, PostgresqlDefinitionsRecoveryStepKind, PostgresqlTimerStartRecoveryStep, encodeDefinitionsRecoveryCandidateKey,
} from "@bpmn-lean/platform-definitions";

import { hourMs, nightly, processId, timerEngine, timerInstallation } from "./support/timer-start-platform.ts";

test("a recovery Worker carries on a hold that the server could not, and an item the engine cannot answer for is tried again", async (context) => {
  const clock = { nowMs: Date.parse("2027-01-01T00:00:00.000Z") };
  const engine = timerEngine(clock);
  const installation = await timerInstallation(context, clock);
  const server = installation.open(installation.file, engine);
  await server.deploy(nightly("one"), TimerStartWish.Active);
  await engine.run();
  engine.silent = true;
  await server.change(1, TimerStartWish.Held, 1);
  const worker = installation.open(installation.file, engine);
  const step = new PostgresqlTimerStartRecoveryStep(worker.service);
  const item = encodeDefinitionsRecoveryCandidateKey({ family: DefinitionsRecoveryFamily.TimerStart, processId });
  const retried = await step.prepare(item);
  assert.equal(retried.kind, PostgresqlDefinitionsRecoveryStepKind.Retry);
  assert.ok(retried.cause !== null && "error" in retried.cause);
  assert.match(String(retried.cause.error), /silent/u);
  assert.equal((await server.timer(1)).pending, true);
  engine.silent = false;
  assert.equal((await step.prepare(item)).kind, PostgresqlDefinitionsRecoveryStepKind.Complete);
  assert.deepEqual([(await server.timer(1)).state, (await server.timer(1)).pending], ["held", false]);
  clock.nowMs += 2 * hourMs;
  assert.equal(await engine.run(), 0);
});
