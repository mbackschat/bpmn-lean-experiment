/**
 * The timer of a version that begins instances by itself, through the engine API over the in-memory host: `run` is what a
 * Worker does once the clock has moved, so a test that moves the clock far at once has no Worker in between.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineTimerStatus, changeEngineTimer, engineProcessLocatorForCanonicalProcess, readEngineTimer,
  type EngineDefinitionIdentity, type EngineDeploymentRequest, type EngineTimer, type EngineTimerChangeRequest, type EngineTimerResult,
} from "@bpmn-lean/engine-api";

import { cibProfile, deployed, limits, scenarioBytes, sha256, testHost, testPopulation } from "./support.ts";

const rows = "open-rows/timer-start-population";
const minuteMs = 60_000;
const deployedAtMs = 1_000;

/** A version of `model` registered at `deployedAtMs`, with its timer not set. */
async function timed(model: string, processId: string, startEventId: string, version = 1, host = clocked()) {
  const bytes = await scenarioBytes(`${rows}/${model}.bpmn`);
  const profile = await cibProfile();
  const expectedSha256 = await sha256(bytes);
  const request = { host, bytes, sourceId: model, expectedSha256, profile, expectedProcessId: processId, version, limits };
  await deployed(request as unknown as EngineDeploymentRequest);
  const definition: EngineDefinitionIdentity = { ref: { definitionKey: processId, version, sha256: expectedSha256 }, profile: profile.id, sourceOverlay: null };
  const named = { host, definition, startEventId };
  const change = (state: `${EngineTimerChangeRequest["state"]}`, revision: number) =>
    changeEngineTimer({ ...named, state: state as EngineTimerChangeRequest["state"], revision });
  return { host, change, read: async () => timerOf(await readEngineTimer(named)), result: () => readEngineTimer(named) };
}

function clocked() {
  const clock = { nowMs: deployedAtMs };
  return Object.assign(testHost(undefined, () => clock.nowMs), { clock });
}

function timerOf(result: EngineTimerResult): EngineTimer {
  if (result.status !== EngineTimerStatus.Known) throw new Error(`no timer: ${result.status}`);
  return result.timer;
}

const cycle = () => timed("bounded-cycle-start", "Process_BoundedCycleBatch", "StartEveryTenMinutes");
const cron = () => timed("cron-start", "Process_CronBatch", "StartEveryHalfHour");
const due = (timer: EngineTimer) => [timer.state, timer.lastStart?.dueAtEpochMs ?? null, timer.nextDueAtEpochMs];
const nth = (period: number) => deployedAtMs + period * 10 * minuteMs;

test("a timer never set begins nothing and is told as missing", async () => {
  const { host, result } = await cycle();
  host.clock.nowMs = nth(2);
  assert.equal(await host.timers.run(), 0);
  assert.deepEqual(await result(), { status: "missing" });
});

test("an active counted cycle starts at each of its dates, once, and is finished after the last", async () => {
  const { host, change, read } = await cycle();
  assert.equal((await change("active", 0)).status, "known");
  assert.equal(await host.timers.run(), 0);
  assert.deepEqual(due(await read()), ["active", null, nth(1)]);
  for (const period of [1, 2, 3]) {
    host.clock.nowMs = nth(period) - 1;
    assert.equal(await host.timers.run(), 0);
    host.clock.nowMs = nth(period);
    assert.equal(await host.timers.run(), 1);
    assert.equal(await host.timers.run(), 0);
  }
  const timer = await read();
  assert.deepEqual([due(timer), timer.notMade], [["finished", nth(3), null], []]);
  assert.deepEqual(timer.lastStart?.locator, engineProcessLocatorForCanonicalProcess(testPopulation, timer.lastStart!.processInstanceId));
});

test("three periods without a Worker make one late start, and the dates passed over count towards the cycle", async () => {
  const { host, change, read } = await cycle();
  await change("active", 0);
  host.clock.nowMs = nth(3) + minuteMs;
  assert.equal(await host.timers.run(), 1);
  const timer = await read();
  assert.deepEqual(due(timer), ["finished", nth(1), null]);
  assert.deepEqual(timer.notMade, [{ reason: "skipped", refusal: null, count: 2, atLeast: false, firstDueAtEpochMs: nth(2), lastDueAtEpochMs: nth(3) }]);
});

test("a cron goes on after an outage with its next date in the future", async () => {
  const { host, change, read } = await cron();
  await change("active", 0);
  host.clock.nowMs = 200 * minuteMs;
  assert.equal(await host.timers.run(), 1);
  assert.deepEqual(due(await read()), ["active", 30 * minuteMs, 210 * minuteMs]);
  host.clock.nowMs = 210 * minuteMs;
  assert.equal(await host.timers.run(), 1);
  assert.deepEqual((await read()).notMade.map(({ reason, count }) => [reason, count]), [["skipped", 5]]);
});

test("a cron that rested for ten years is asked for once and counted no further than a look counts, and its last date is exact", async () => {
  const { host, change, read } = await cron();
  await change("active", 0);
  host.clock.nowMs = 3_650 * 24 * 60 * minuteMs + minuteMs;
  assert.equal(await host.timers.run(), 1);
  const timer = await read();
  assert.deepEqual(timer.notMade.map(({ count, atLeast, lastDueAtEpochMs }) => [count, atLeast, lastDueAtEpochMs]), [[1_000, true, host.clock.nowMs - minuteMs]]);
  assert.equal(timer.nextDueAtEpochMs, host.clock.nowMs + 29 * minuteMs);
});

test("a date before the deployment is due at once", async () => {
  const host = clocked();
  host.clock.nowMs = 60 * minuteMs;
  const { change, read } = await timed("date-start-early", "Process_EarlyDateBatch", "StartOnEarlyDate", 1, host);
  await change("active", 0);
  assert.equal(await host.timers.run(), 1);
  assert.deepEqual(due(await read()), ["finished", 5 * minuteMs, null]);
});

test("a start that fails is counted with its code", async () => {
  const { host, change, read } = await timed("failing-duration-start", "Process_DurationAudit", "StartAfterDuration");
  await change("active", 0);
  host.clock.nowMs = deployedAtMs + 60 * minuteMs;
  assert.equal(await host.timers.run(), 1);
  const timer = await read();
  assert.deepEqual([timer.state, timer.lastStart, timer.notMade.length], ["finished", null, 1]);
  const [entry] = timer.notMade;
  assert.deepEqual([entry?.reason, typeof entry?.refusal, entry?.count], ["refused", "string", 1]);
});

test("a held timer begins nothing, and its release goes on with the first date after it and makes up none", async () => {
  const { host, change, read } = await cron();
  await change("held", 0);
  host.clock.nowMs = 45 * minuteMs;
  assert.equal(await host.timers.run(), 0);
  assert.deepEqual(due(await read()), ["held", null, 60 * minuteMs]);
  host.clock.nowMs = 100 * minuteMs;
  assert.equal((await change("active", 1)).status, "known");
  assert.equal(await host.timers.run(), 0);
  const released = await read();
  assert.deepEqual([due(released), released.revision, released.notMade], [["active", null, 120 * minuteMs], 2, []]);
  host.clock.nowMs = 120 * minuteMs;
  assert.equal(await host.timers.run(), 1);
});

test("dates that passed before a hold are counted at the release, and those of the hold are not", async () => {
  const { host, change, read } = await cron();
  await change("active", 0);
  host.clock.nowMs = 30 * minuteMs;
  assert.equal(await host.timers.run(), 1);
  host.clock.nowMs = 200 * minuteMs;
  await change("held", 1);
  host.clock.nowMs = 250 * minuteMs;
  await change("active", 2);
  assert.equal(await host.timers.run(), 0);
  const timer = await read();
  assert.deepEqual(due(timer), ["active", 30 * minuteMs, 270 * minuteMs]);
  assert.deepEqual(timer.notMade, [{ reason: "skipped", refusal: null, count: 5, atLeast: false, firstDueAtEpochMs: 60 * minuteMs, lastDueAtEpochMs: 180 * minuteMs }]);
});

test("a second hold before the engine looked again loses none of the dates that passed while the timer was active", async () => {
  const { host, change, read } = await cron();
  await change("active", 0);
  // Active until 70, from 100 to 160 and from 200 on, held between: 30, 60, 120 and 150 passed while it was active.
  for (const [minute, state, revision] of [[70, "held", 1], [100, "active", 2], [160, "held", 3], [200, "active", 4]] as const) {
    host.clock.nowMs = minute * minuteMs;
    assert.equal((await change(state, revision)).status, "known");
  }
  assert.equal(await host.timers.run(), 0);
  const timer = await read();
  assert.deepEqual(due(timer), ["active", null, 210 * minuteMs]);
  assert.deepEqual(timer.notMade.map(({ count, firstDueAtEpochMs, lastDueAtEpochMs }) => [count, firstDueAtEpochMs, lastDueAtEpochMs]), [[4, 30 * minuteMs, 150 * minuteMs]]);
  host.clock.nowMs = 205 * minuteMs;
  await change("held", 5);
  await change("active", 6);
  assert.equal(await host.timers.run(), 0);
  assert.equal((await read()).notMade[0]?.count, 4, "what was counted is not counted again");
});

test("a held duration that has passed names no next date and is finished once released", async () => {
  const { host, change, read } = await timed("hourly-start-v2", "Process_DurationBatch", "StartAfterDuration");
  await change("held", 0);
  host.clock.nowMs = 120 * minuteMs;
  assert.deepEqual(due(await read()), ["held", null, null]);
  await change("active", 1);
  assert.equal(await host.timers.run(), 0);
  assert.deepEqual(due(await read()), ["finished", null, null]);
});

test("a change made on another revision changes nothing and tells how the timer stands", async () => {
  const { change, read } = await cron();
  await change("active", 0);
  await change("held", 1);
  const restored = await change("active", 0);
  assert.equal(restored.status, "conflict");
  assert.deepEqual("timer" in restored && [restored.timer.state, restored.timer.revision], ["held", 2]);
  assert.equal((await change("held", 5)).status, "conflict");
  assert.equal((await read()).revision, 2);
});

test("a change sent again after its answer was lost is the same change", async () => {
  const { change, read } = await cron();
  for (const _sending of [1, 2]) assert.equal((await change("active", 0)).status, "known");
  for (const _sending of [1, 2]) assert.equal((await change("held", 1)).status, "known");
  assert.equal((await read()).revision, 2);
});

test("a timer that was never set takes no later change", async () => {
  const { change } = await cron();
  assert.deepEqual(await change("held", 3), { status: "missing" });
  assert.deepEqual(await change("replaced", 0), { status: "missing" });
});

test("a later version ends the timer at its next date, and at once when the caller tells of it", async () => {
  const host = clocked();
  const first = await timed("hourly-start-v2", "Process_DurationBatch", "StartAfterDuration", 1, host);
  await first.change("active", 0);
  await timed("hourly-start-v2", "Process_DurationBatch", "StartAfterDuration", 2, host);
  host.clock.nowMs = deployedAtMs + 60 * minuteMs;
  await host.timers.run();
  const ended = await first.read();
  assert.deepEqual([ended.state, ended.lastStart, ended.notMade], ["replaced", null, []]);
  assert.equal((await first.change("replaced", 1)).status, "known", "it ended by itself as the change wants it");
  const told = await cron();
  await told.change("active", 0);
  assert.equal((await told.change("replaced", 1)).status, "known");
  assert.equal((await told.change("active", 2)).status, "conflict");
  told.host.clock.nowMs = 45 * minuteMs;
  assert.equal(await told.host.timers.run(), 0);
});

test("a timer of a start Event the version does not have stops and says why", async () => {
  const { host, change, read } = await timed("cron-start", "Process_CronBatch", "ReviewCronBatch");
  await change("active", 0);
  await host.timers.run();
  const timer = await read();
  assert.deepEqual([timer.state, timer.stoppedBy, timer.notMade], ["stopped", "no-start-event", []]);
});

test("a version that is not registered has no timer to set", async () => {
  const host = clocked();
  const definition = { ref: { definitionKey: "Process_CronBatch", version: 1, sha256: "0".repeat(64) }, profile: "p", sourceOverlay: null };
  const request = { host, definition, startEventId: "StartEveryHalfHour" };
  assert.equal((await readEngineTimer(request)).status, "rejected");
  assert.equal((await changeEngineTimer({ ...request, state: "active" as EngineTimerChangeRequest["state"], revision: 0 })).status, "rejected");
});
