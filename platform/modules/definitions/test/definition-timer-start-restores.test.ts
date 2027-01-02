/** What the timers do after Temporal or the platform's database was put back to an older state. */
import assert from "node:assert/strict";
import test from "node:test";
import type { TestContext } from "node:test";

import { TimerStartState, TimerStartWish } from "@bpmn-lean/platform-contracts";

import type { DefinitionTimerRejectedError } from "@bpmn-lean/platform-definitions";

import { hourMs, nightly, processId, timerEngine, timerInstallation } from "./support/timer-start-platform.ts";

const { Active, Held } = TimerStartWish;
const readAgainMs = 5 * 60_000;

async function begin(context: TestContext) {
  const clock = { nowMs: Date.parse("2027-01-01T00:00:00.000Z") };
  const engine = timerEngine(clock);
  const installation = await timerInstallation(context, clock);
  return { clock, engine, installation, platform: installation.open(installation.file, engine) };
}

type Begun = Awaited<ReturnType<typeof begin>>;

let backups = 0;

/** The platform on an engine put back to a state in which it has the first version only, with an active timer. */
async function onOlderEngine({ clock, installation }: Pick<Begun, "clock" | "installation">) {
  const older = timerEngine(clock);
  backups += 1;
  await installation.open(`${installation.file}.older-${backups}`, older).deploy(nightly("one"), Active);
  await older.run();
  return { older, platform: installation.open(installation.file, older) };
}

const told = async (platform: Begun["platform"]) => (await platform.list()).map(({ version, state, pending, engineLacks }) => [version, state, pending, engineLacks]);

test("a held version that the engine lost does not leave the one before it running, however often the engine is put back", async (context) => {
  const begun = await begin(context);
  await begun.platform.deploy(nightly("one"));
  await begun.platform.deploy(nightly("two"), Held);
  for (let times = 0; times < 2; times += 1) {
    const { older, platform } = await onOlderEngine(begun);
    begun.clock.nowMs += readAgainMs;
    assert.deepEqual(await platform.repository.listDue(begun.clock.nowMs, 10), [processId]);
    await assert.rejects(platform.service.settle(processId), /took no order.*Nightly\/2/u);
    begun.clock.nowMs += 2 * hourMs;
    assert.equal(await older.run(), 0);
    assert.deepEqual(await told(platform), [[1, "held", false, "laterVersion"], [2, "held", true, "version"]]);
  }
});

test("where the lost version was active, nothing starts until the process is deployed again, and that version goes on as wanted", async (context) => {
  const begun = await begin(context);
  await begun.platform.deploy(nightly("one"));
  await begun.platform.deploy(nightly("two"));
  const { older, platform } = await onOlderEngine(begun);
  begun.clock.nowMs += readAgainMs;
  await assert.rejects(platform.service.settle(processId), /Nightly\/2/u);
  assert.deepEqual(await told(platform), [[1, "held", false, "laterVersion"], [2, "active", true, "version"]]);
  assert.deepEqual(await platform.change(1, Active, 1), { kind: "lost", isLater: true });
  begun.clock.nowMs += 2 * hourMs;
  assert.equal(await older.run(), 0);
  assert.equal((await platform.change(2, Held, 1)).kind, "changed");
  assert.deepEqual(await platform.change(2, Active, 2), { kind: "lost", isLater: false });
  assert.deepEqual([(await platform.deploy(nightly("three"), Active))?.state, await told(platform)], ["active", [[3, "active", false, null]]]);
  await older.run();
  begun.clock.nowMs += hourMs;
  assert.equal(await older.run(), 1);
});

test("a version deployed after such a loss takes over the state that was wanted, not the hold that stood in for it", async (context) => {
  const begun = await begin(context);
  await begun.platform.deploy(nightly("one"));
  await begun.platform.deploy(nightly("two"));
  const { platform } = await onOlderEngine(begun);
  begun.clock.nowMs += readAgainMs;
  await assert.rejects(platform.service.settle(processId));
  assert.deepEqual([(await platform.deploy(nightly("three")))?.state, await told(platform)], ["active", [[3, "active", false, null]]]);
});

test("an engine that has the lost version again ends the timer of the one before it", async (context) => {
  const begun = await begin(context);
  await begun.platform.deploy(nightly("one"));
  await begun.platform.deploy(nightly("two"));
  const { platform } = await onOlderEngine(begun);
  begun.clock.nowMs += readAgainMs;
  await assert.rejects(platform.service.settle(processId));
  await begun.platform.service.settle(processId);
  assert.deepEqual(await told(begun.platform), [[2, "active", false, null]]);
});

test("a version without a Timer start does not leave the timer of the one before it running in an engine that was put back", async (context) => {
  const begun = await begin(context);
  await begun.platform.deploy(nightly("one"));
  await begun.platform.deploy(nightly("two", ""));
  const { older, platform } = await onOlderEngine(begun);
  assert.deepEqual(await platform.repository.listDue(begun.clock.nowMs, 10), []);
  begun.clock.nowMs += readAgainMs;
  assert.deepEqual(await platform.repository.listDue(begun.clock.nowMs, 10), [processId]);
  await platform.service.settle(processId);
  begun.clock.nowMs += 2 * hourMs;
  assert.equal(await older.run(), 0);
  assert.deepEqual(await told(platform), []);
});

test("a timer that ended is read again, and found alive it follows the wish and can be held", async (context) => {
  for (const wish of [Active, Held]) {
    const { clock, engine, platform } = await begin(context);
    await platform.deploy(nightly("one"), Active);
    const row = async () => (await platform.repository.ofProcess(processId)).timers[0]!;
    const known = await row();
    assert.ok(await platform.repository.replace(known, {
      ...known, wanted: wish, confirmed: true, engine: { ...known.engine!, state: TimerStartState.Stopped, stoppedBy: "test.gone" },
    }));
    assert.equal((await platform.timer(1)).state, "stopped");
    clock.nowMs += readAgainMs;
    assert.deepEqual(await platform.repository.listDue(clock.nowMs, 10), [processId]);
    await platform.service.settle(processId);
    assert.deepEqual(await told(platform), [[1, wish, false, null]]);
    if (wish === Active) assert.equal((await platform.change(1, Held, 1)).kind, "changed");
    clock.nowMs += 2 * hourMs;
    assert.equal(await engine.run(), 0);
  }
});

test("a hold of a timer that is told as ended asks the engine first", async (context) => {
  const { platform } = await begin(context);
  await platform.deploy(nightly("one"));
  const known = (await platform.repository.ofProcess(processId)).timers[0]!;
  await platform.repository.replace(known, { ...known, engine: { ...known.engine!, state: TimerStartState.Stopped, stoppedBy: "test.gone" } });
  assert.equal((await platform.change(1, Held, 1)).kind, "changed");
  assert.deepEqual(await told(platform), [[1, "held", false, null]]);
});

test("a timer that ended and that the engine has forgotten since is not begun anew", async (context) => {
  const { clock, engine, installation, platform } = await begin(context);
  await platform.deploy(nightly("one", "<timeDuration>PT1M</timeDuration>"));
  clock.nowMs += 60_000;
  await engine.run();
  await platform.service.settle(processId);
  const ended = await platform.timer(1);
  assert.equal(ended.state, "finished");
  const forgetful = { ...engine, calls: [] as string[], timers: { ...engine.timers, read: async () => ({ kind: "missing" }) as const } };
  const later = installation.open(installation.file, forgetful);
  clock.nowMs += readAgainMs;
  await later.service.settle(processId);
  const { state, lastStart, pending } = await later.timer(1);
  assert.deepEqual([state, lastStart, pending], ["finished", ended.lastStart, false]);
});

test("a version is held where the platform learned that the one before it was held, though that one has ended meanwhile", async (context) => {
  const { clock, engine, installation, platform } = await begin(context);
  await platform.deploy(nightly("one"));
  const { source, semanticProfile, startCapabilities } = (await platform.definitions.listVersions(processId))[0]!;
  const backup = installation.backup(installation.file);
  await platform.change(1, Held, 1);
  const restored = installation.open(backup, engine);
  engine.silent = true;
  await restored.deploy(nightly("two", ""));
  await restored.definitions.allocateNext({ processId, source, semanticProfile, startCapabilities, sourceOverlay: null }, null, [], 0, restored.service.ofNewVersion(null, null));
  engine.silent = false;
  await restored.service.settle(processId);
  await restored.deployment.reconcileAll({ reportFailure: (error) => { throw error; } });
  await restored.service.settle(processId);
  assert.deepEqual(await told(restored), [[3, "held", false, null]]);
  clock.nowMs += 2 * hourMs;
  assert.equal(await engine.run(), 0);
});

test("a timer tells when it was last read, and readings that fail do not move that", async (context) => {
  const { clock, engine, platform } = await begin(context);
  await platform.deploy(nightly("one"));
  const readAt = new Date(clock.nowMs).toISOString();
  engine.silent = true;
  clock.nowMs += 3 * readAgainMs;
  await assert.rejects(platform.service.settle(processId), /silent/u);
  const { readAt: last, state, pending } = await platform.timer(1);
  assert.deepEqual([last, state, pending], [readAt, "active", false]);
});

test("an engine put back by several versions runs no timer, though the running version has none", async (context) => {
  const begun = await begin(context);
  await begun.platform.deploy(nightly("one"));
  await begun.platform.deploy(nightly("two"));
  await begun.platform.deploy(nightly("three", ""));
  const { older, platform } = await onOlderEngine(begun);
  for (let times = 0; times < 2; times += 1) {
    begun.clock.nowMs += readAgainMs;
    assert.deepEqual(await platform.repository.listDue(begun.clock.nowMs, 10), [processId]);
    await platform.service.settle(processId);
  }
  begun.clock.nowMs += 2 * hourMs;
  assert.equal(await older.run(), 0);
});

test("a lost version is told as a failure once, and once more after the engine had it again", async (context) => {
  const begun = await begin(context);
  await begun.platform.deploy(nightly("one"));
  await begun.platform.deploy(nightly("two"));
  const { platform } = await onOlderEngine(begun);
  const isKnown = async (): Promise<boolean> => await platform.service.settle(processId)
    .then(() => assert.fail("the version is not lost"), (error: unknown) => (error as DefinitionTimerRejectedError).isKnown);
  assert.deepEqual([await isKnown(), await isKnown()], [false, true]);
  await begun.platform.service.settle(processId);
  assert.deepEqual([await isKnown(), await isKnown()], [false, true]);
});

test("a lost version is told as a failure also where the engine does not answer for the one that runs in its place", async (context) => {
  const begun = await begin(context);
  await begun.platform.deploy(nightly("one"));
  await begun.platform.deploy(nightly("two"));
  const { older, platform } = await onOlderEngine(begun);
  const { read } = older.timers;
  older.timers.read = async (definition, startEventId) => {
    if (definition.ref.version === 1) throw new Error("the engine is silent");
    return await read(definition, startEventId);
  };
  for (let readings = 0; readings < 2; readings += 1) await assert.rejects(platform.service.settle(processId), /the engine is silent/u);
  assert.equal(platform.failures.length, 1);
  assert.match(platform.failures[0]!, /took no order.*Nightly\/2/u);
});
