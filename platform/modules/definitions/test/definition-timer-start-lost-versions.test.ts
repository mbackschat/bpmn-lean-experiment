/** Timers of versions that the platform lost, deployed to a platform that was put back to an older database, over the engine that has them all. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { hourMs, nightly, processId, timerEngine, timerInstallation } from "./support/timer-start-platform.ts";

const beganMs = Date.parse("2027-01-01T00:00:00.000Z");

test("a lost version that comes back under its number takes the state that its timer has, and says so", async (context) => {
  for (const state of ["active", "held"] as const) {
    const clock = { nowMs: beganMs };
    const engine = timerEngine(clock);
    const installation = await timerInstallation(context, clock);
    const before = installation.open(installation.file, engine);
    await before.deploy(nightly("one"));
    const backup = installation.backup(installation.file);
    await before.deploy(nightly("two"), state);
    const restored = installation.open(backup, engine);
    const { state: told, setBy, pending, version } = (await restored.deploy(nightly("two"), "active"))!;
    assert.deepEqual([version, told, setBy.by, pending], [2, state, "recovered", false], "an explicit active is not taken, since its dates may be long past");
  }
});

test("an explicit held of a lost version that comes back is kept", async (context) => {
  const clock = { nowMs: beganMs };
  const engine = timerEngine(clock);
  const installation = await timerInstallation(context, clock);
  const before = installation.open(installation.file, engine);
  await before.deploy(nightly("one"));
  const backup = installation.backup(installation.file);
  await before.deploy(nightly("two"));
  const timer = (await installation.open(backup, engine).deploy(nightly("two"), "held"))!;
  assert.deepEqual([timer.version, timer.state, timer.setBy.by, timer.pending], [2, "held", "deployment", false]);
  await engine.run();
  clock.nowMs += 3 * hourMs;
  await engine.run();
  assert.equal((await installation.open(backup, engine).timer(2)).lastStart, null);
});

test("a new version after a lost one is held unless its deployment says active, and the lost one's timer starts nothing beside it", async (context) => {
  for (const choice of [null, "active"] as const) {
    const clock = { nowMs: beganMs };
    const engine = timerEngine(clock);
    const installation = await timerInstallation(context, clock);
    const before = installation.open(installation.file, engine);
    await before.deploy(nightly("one"));
    const backup = installation.backup(installation.file);
    await before.deploy(nightly("two"));
    const restored = installation.open(backup, engine);
    const timer = (await restored.deploy(nightly("three"), choice))!;
    assert.deepEqual([timer.version, timer.state, timer.setBy.by, timer.pending], choice === null ? [3, "held", "recovered", false] : [3, "active", "deployment", false]);
    for (let hours = 0; hours < 3; hours += 1) {
      await engine.run();
      clock.nowMs += hourMs;
    }
    await engine.run();
    await restored.service.settle(processId);
    const { chains } = await engine.host.processes.instancesSince("timers", null, null);
    assert.equal(chains.length, choice === null ? 0 : 3, "the later version alone starts instances");
    assert.equal((await restored.timer(3)).lastStart?.dueAt, choice === null ? undefined : new Date(beganMs + 3 * hourMs).toISOString());
  }
});

test("a version that comes back below the running one ends its timer and leaves the running one's alone", async (context) => {
  const clock = { nowMs: beganMs };
  const engine = timerEngine(clock);
  const installation = await timerInstallation(context, clock);
  const before = installation.open(installation.file, engine);
  await before.deploy(nightly("zero", ""));
  const backup = installation.backup(installation.file);
  await before.deploy(nightly("one"));
  const restored = installation.open(backup, engine);
  await restored.deploy(nightly("two"), "active");
  const answer = (await restored.deploy(nightly("one"), null, 2))!;
  assert.deepEqual([answer.version, answer.state, answer.pending], [2, "replaced", false]);
  assert.deepEqual((await restored.list()).map(({ version, state }) => [version, state]), [[3, "active"]]);
  assert.equal(processId, answer.processId);
});
