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
  assert.equal(retried.kind, PostgresqlDefinitionsRecoveryStepKind.Undecided, "its pause grows");
  assert.ok("cause" in retried && retried.cause !== null);
  assert.match(String(retried.cause.error), /silent/u);
  assert.equal((await server.timer(1)).pending, true);
  engine.silent = false;
  assert.equal((await step.prepare(item)).kind, PostgresqlDefinitionsRecoveryStepKind.Complete);
  assert.deepEqual([(await server.timer(1)).state, (await server.timer(1)).pending], ["held", false]);
  clock.nowMs += 2 * hourMs;
  assert.equal(await engine.run(), 0);
});

test("a version that the engine lost is reported once and tried again without another line in the log", async (context) => {
  const clock = { nowMs: Date.parse("2027-01-01T00:00:00.000Z") };
  const installation = await timerInstallation(context, clock);
  await installation.open(installation.file, timerEngine(clock)).deploy(nightly("one"));
  const step = new PostgresqlTimerStartRecoveryStep(installation.open(installation.file, timerEngine(clock)).service);
  const item = encodeDefinitionsRecoveryCandidateKey({ family: DefinitionsRecoveryFamily.TimerStart, processId });
  const told = async (): Promise<readonly unknown[]> => {
    const result = await step.prepare(item);
    return [result.kind, "cause" in result && result.cause !== null];
  };
  assert.deepEqual([await told(), await told()], [[PostgresqlDefinitionsRecoveryStepKind.Undecided, true], [PostgresqlDefinitionsRecoveryStepKind.Undecided, false]]);
});

test("a timer tells the date by which the engine needs its hold, and one that waits for its registration the date it begins on", async (context) => {
  const clock = { nowMs: Date.parse("2027-01-01T00:00:00.000Z") };
  const engine = timerEngine(clock);
  const installation = await timerInstallation(context, clock);
  const server = installation.open(installation.file, engine);
  await server.deploy(nightly("one"), TimerStartWish.Active);
  const step = new PostgresqlTimerStartRecoveryStep(installation.open(installation.file, engine).service);
  const neededBy = async (family: DefinitionsRecoveryFamily, id = processId): Promise<number | null> =>
    await step.neededBy(encodeDefinitionsRecoveryCandidateKey({ family, processId: id } as Parameters<typeof encodeDefinitionsRecoveryCandidateKey>[0]));
  await engine.run();
  await step.prepare(encodeDefinitionsRecoveryCandidateKey({ family: DefinitionsRecoveryFamily.TimerStart, processId }));
  assert.equal(await neededBy(DefinitionsRecoveryFamily.TimerStart), null, "the engine stands on what is wanted");
  engine.silent = true;
  await server.change(1, TimerStartWish.Held, 1);
  assert.equal(await neededBy(DefinitionsRecoveryFamily.TimerStart), clock.nowMs + hourMs, "or the date starts what nobody wants");
  clock.nowMs += hourMs;
  assert.equal(await neededBy(DefinitionsRecoveryFamily.TimerStart), null, "no later date is worked out, so nothing hurries for ever");

  const at = clock.nowMs + 2 * hourMs;
  const once = nightly("once", `<timeDate>${new Date(at).toISOString()}</timeDate>`, "Once");
  await server.deploy(once, TimerStartWish.Active);
  assert.equal(await neededBy(DefinitionsRecoveryFamily.EngineRegistration, "Once"), at);
});
