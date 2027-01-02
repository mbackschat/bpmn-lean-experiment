import assert from "node:assert/strict";
import test from "node:test";
import type { TestContext } from "node:test";

import { TimerStartSetter, TimerStartState, TimerStartWish } from "@bpmn-lean/platform-contracts";

import { hourMs, nightly, processId, timerEngine, timerInstallation } from "./support/timer-start-platform.ts";

const { Active, Held } = TimerStartWish;
const beganMs = Date.parse("2027-01-01T00:00:00.000Z");

async function begin(context: TestContext) {
  const clock = { nowMs: beganMs };
  const engine = timerEngine(clock);
  const installation = await timerInstallation(context, clock);
  return { clock, engine, installation, platform: installation.open(installation.file, engine) };
}

test("a deployed version starts instances by its timer, and the answer to the deployment tells its state and why", async (context) => {
  const { clock, engine, platform } = await begin(context);
  const answered = await platform.deploy(nightly("one"));
  assert.deepEqual(answered, {
    processId, version: 1, startEventId: "S", schedule: { kind: "cycle", periodMs: hourMs, repetitions: null }, state: "active", revision: 1, pending: false,
    engineLacks: null, readAt: new Date(beganMs).toISOString(), setBy: { by: "default", actorId: null, fromVersion: null, at: new Date(beganMs).toISOString() },
    nextDueAt: null, startingDueAt: null, lastStart: null, lastStartByHand: null, notMade: [],
  });
  await engine.run();
  await platform.service.settle(processId);
  assert.equal((await platform.timer(1)).nextDueAt, new Date(beganMs + hourMs).toISOString());
  clock.nowMs += hourMs;
  await engine.run();
  await platform.service.settle(processId);
  const { lastStart, nextDueAt } = await platform.timer(1);
  assert.equal(lastStart?.dueAt, new Date(beganMs + hourMs).toISOString());
  assert.equal(nextDueAt, new Date(beganMs + 2 * hourMs).toISOString());
});

test("a version without a Timer start has no timer", async (context) => {
  const { engine, platform } = await begin(context);
  assert.equal(await platform.deploy(nightly("one", "")), null);
  assert.deepEqual(await platform.list(), []);
  assert.deepEqual(engine.calls, []);
});

test("a new version takes over the state of the one before it, names it and ends its timer; a choice of the deployment goes first", async (context) => {
  const { engine, platform } = await begin(context);
  assert.equal((await platform.deploy(nightly("one"), Held))?.setBy.by, TimerStartSetter.Deployment);
  const second = await platform.deploy(nightly("two"));
  assert.deepEqual([second?.state, second?.setBy.by, second?.setBy.fromVersion], ["held", "inherited", 1]);
  assert.ok(engine.calls.includes(`replaced ${processId}/1@1`));
  const third = await platform.deploy(nightly("three"), Active);
  assert.deepEqual([third?.state, third?.pending, third?.setBy.by], ["active", false, "deployment"]);
  assert.deepEqual((await platform.list()).map(({ version }) => version), [3]);
});

test("the installation's setting decides for a process deployed for the first time only", async (context) => {
  const { engine, installation } = await begin(context);
  const held = installation.open(installation.file, engine, Held);
  assert.deepEqual([(await held.deploy(nightly("one")))?.state, (await held.timer(1)).setBy.by], ["held", "default"]);
  assert.equal((await held.deploy(nightly("two"), Active))?.state, "active");
  assert.equal((await held.deploy(nightly("three")))?.setBy.by, "inherited");
});

test("a hold stops the timer and its dates are not made up after the release", async (context) => {
  const { clock, engine, platform } = await begin(context);
  await platform.deploy(nightly("one"));
  await engine.run();
  const held = await platform.change(1, Held, 1);
  assert.ok(held.kind === "changed");
  assert.deepEqual([held.timer.state, held.timer.pending, held.timer.revision, held.timer.setBy.by, held.timer.setBy.actorId, held.alsoHeld], ["held", false, 2, "operator", "olga", []]);
  clock.nowMs += 5 * hourMs + 1;
  assert.equal(await engine.run(), 0);
  const released = await platform.change(1, Active, 2);
  assert.ok(released.kind === "changed");
  assert.equal(released.timer.state, "active");
  assert.equal(await engine.run(), 0);
  clock.nowMs += hourMs;
  assert.equal(await engine.run(), 1);
});

test("a change names the revision it was made on; the same one sent again is answered as before", async (context) => {
  const { platform } = await begin(context);
  await platform.deploy(nightly("one"));
  assert.equal((await platform.change(1, Held, 1)).kind, "changed");
  assert.equal((await platform.change(1, Held, 1)).kind, "changed");
  assert.equal((await platform.timer(1)).revision, 2);
  assert.equal((await platform.change(1, Held, 1, "otto")).kind, "otherRevision");
  assert.equal((await platform.change(1, Active, 1)).kind, "otherRevision");
  assert.equal((await platform.change(2, Held, 1)).kind, "notFound");
  await platform.deploy(nightly("two"));
  assert.deepEqual(await platform.change(1, Active, 2), { kind: "superseded", version: 2 });
});

test("a hold the engine did not answer stays pending, cannot be released yet and is confirmed once the engine answers", async (context) => {
  const { clock, engine, platform } = await begin(context);
  await platform.deploy(nightly("one"));
  await engine.run();
  engine.silent = true;
  const held = await platform.change(1, Held, 1);
  assert.ok(held.kind === "changed");
  assert.deepEqual([held.timer.state, held.timer.pending], ["held", true]);
  assert.deepEqual(await platform.change(1, Active, 2), { kind: "unconfirmed", isRegistered: true });
  engine.silent = false;
  assert.deepEqual(await platform.repository.listDue(clock.nowMs, 10), [processId]);
  await platform.service.settle(processId);
  assert.equal((await platform.timer(1)).pending, false);
  assert.equal((await platform.change(1, Active, 2)).kind, "changed");
});

test("a hold that waits for the engine is asked for again at once by the same wish, whoever sends it", async (context) => {
  const { engine, platform } = await begin(context);
  await platform.deploy(nightly("one"));
  engine.silent = true;
  await platform.change(1, Held, 1);
  await storePending(platform, Active);
  engine.silent = false;
  const { revision, setBy: { at } } = await platform.timer(1);
  const again = await platform.change(1, Held, revision, "otto");
  assert.ok(again.kind === "changed");
  assert.deepEqual([again.alsoHeld, (await platform.timer(2)).state], [[], "active"], "a version deployed since keeps what its deployment asked for");
  const { state, pending, setBy } = again.timer;
  assert.deepEqual([state, pending, again.timer.revision, setBy.actorId, setBy.at], ["held", false, revision, "olga", at], "it is no change of its own");
});

test("an order whose answer was lost is made again without a second effect", async (context) => {
  const { engine, platform } = await begin(context);
  engine.lost = true;
  assert.equal((await platform.deploy(nightly("one")))?.pending, true);
  engine.lost = false;
  await platform.service.settle(processId);
  assert.deepEqual([(await platform.timer(1)).state, (await platform.timer(1)).pending], ["active", false]);
  engine.lost = true;
  await platform.change(1, Held, 1);
  engine.lost = false;
  await platform.service.settle(processId);
  const timer = await platform.timer(1);
  assert.deepEqual([timer.state, timer.pending, timer.revision, timer.setBy.by], ["held", false, 2, "operator"]);
});

/** Stores versions while the engine registers none, as after a server died between the two steps. */
async function storePending(platform: Awaited<ReturnType<typeof begin>>["platform"], choice: TimerStartWish | null) {
  const metadata = (await platform.definitions.listVersions(processId)).at(-1)!;
  return await platform.definitions.allocateNext({
    processId, source: metadata.source, semanticProfile: metadata.semanticProfile, startCapabilities: metadata.startCapabilities, sourceOverlay: null,
  }, null, [], 0, platform.service.ofNewVersion(choice, null));
}

test("a version that waits for its registration leaves the running timer alone, and a hold on that one holds it as well", async (context) => {
  const { engine, platform } = await begin(context);
  await platform.deploy(nightly("one"));
  await storePending(platform, null);
  await storePending(platform, Active);
  engine.calls.length = 0;
  await platform.service.settle(processId);
  assert.deepEqual(engine.calls, [`read ${processId}/1`]);
  assert.deepEqual(await platform.change(2, Held, 9), { kind: "otherRevision" });
  const held = await platform.change(1, Held, 1);
  assert.ok(held.kind === "changed");
  assert.deepEqual(held.alsoHeld, [2, 3]);
  const again = await platform.change(1, Held, 1);
  assert.deepEqual(again.kind === "changed" && again.alsoHeld, [2, 3]);
  assert.deepEqual(await platform.change(3, Active, 2), { kind: "unconfirmed", isRegistered: false });
  await platform.deployment.reconcileAll({ reportFailure: (error) => { throw error; } });
  await platform.service.settle(processId);
  assert.deepEqual((await platform.list()).map(({ version, state, pending }) => [version, state, pending]), [[3, "held", false]]);
  assert.equal((await platform.change(3, Active, 2)).kind, "changed");
});

test("a refused version decides nothing for the next one", async (context) => {
  const { platform } = await begin(context);
  await platform.deploy(nightly("one"));
  const refused = await storePending(platform, Held);
  await platform.definitions.recordEngineRegistration(refused, { state: "refused", code: "test.refused" });
  assert.equal((await platform.change(refused.version, Held, 1)).kind, "notFound");
  const third = await platform.deploy(nightly("three"));
  assert.deepEqual([third?.state, third?.setBy.fromVersion], ["active", 1]);
});

test("two servers and a recovery Worker that settle at once order one timer and agree on it", async (context) => {
  const { clock, engine, installation, platform } = await begin(context);
  const other = installation.open(installation.file, engine);
  await platform.deploy(nightly("one"));
  await Promise.all([platform.service.settle(processId), other.service.settle(processId), platform.change(1, Held, 1), other.service.settle(processId)]);
  await Promise.all([platform.service.settle(processId), other.service.settle(processId)]);
  assert.deepEqual([(await other.timer(1)).state, (await other.timer(1)).pending], ["held", false]);
  clock.nowMs += 2 * hourMs;
  assert.equal(await engine.run(), 0);
});

test("a database put back to a state from before a hold wakes no timer", async (context) => {
  const { clock, engine, installation, platform } = await begin(context);
  await platform.deploy(nightly("one"));
  const backup = installation.backup(installation.file);
  await platform.change(1, Held, 1);
  const restored = installation.open(backup, engine);
  await restored.service.settle(processId);
  const { state, pending, setBy } = await restored.timer(1);
  assert.deepEqual([state, pending, setBy.by, setBy.fromVersion], ["held", false, "engine", null]);
  clock.nowMs += 2 * hourMs;
  assert.equal(await engine.run(), 0);
});

test("a version deployed after such a restore asks for the timer before it, and is not active before that is answered", async (context) => {
  const { clock, engine, installation, platform } = await begin(context);
  await platform.deploy(nightly("one"));
  const backup = installation.backup(installation.file);
  await platform.change(1, Held, 1);
  const restored = installation.open(backup, engine);
  engine.silent = true;
  const waiting = await restored.deploy(nightly("two"));
  assert.deepEqual([waiting?.state, waiting?.pending], ["active", true]);
  await assert.rejects(restored.service.settle(processId), /silent/u);
  engine.silent = false;
  await restored.service.settle(processId);
  const { state, pending, setBy } = await restored.timer(2);
  assert.deepEqual([state, pending, setBy.by, setBy.fromVersion], ["held", false, "engine", 1]);
  clock.nowMs += 2 * hourMs;
  assert.equal(await engine.run(), 0);
});

test("the question goes on to an earlier version where the ones between never had a timer in the engine", async (context) => {
  const { engine, installation, platform } = await begin(context);
  await platform.deploy(nightly("one"));
  const backup = installation.backup(installation.file);
  await platform.change(1, Held, 1);
  const restored = installation.open(backup, engine);
  await storePending(restored, null);
  assert.equal((await restored.deploy(nightly("three")))?.state, "held");
});

test("an explicit choice asks nothing of the timer before", async (context) => {
  const { engine, platform } = await begin(context);
  await platform.deploy(nightly("one"), Held);
  engine.calls.length = 0;
  await platform.deploy(nightly("two"), Active);
  assert.deepEqual(engine.calls, [`active ${processId}/2@0`, `replaced ${processId}/1@1`]);
});

test("an engine put back to a state from before a hold of its only version is held again at the next reading", async (context) => {
  const { clock, installation, platform, engine } = await begin(context);
  const before = timerEngine(clock);
  await platform.deploy(nightly("one"));
  await platform.change(1, Held, 1);
  await platform.change(1, Active, 2);
  await platform.change(1, Held, 3);
  // The older engine has the version and its timer as they were on the day of the deployment.
  const { file } = installation;
  await installation.open(`${file}.older`, before).deploy(nightly("one"));
  await before.run();
  const onOlder = installation.open(file, before);
  assert.deepEqual(await onOlder.repository.listDue(clock.nowMs, 10), []);
  clock.nowMs += 5 * 60_000;
  assert.deepEqual(await onOlder.repository.listDue(clock.nowMs, 10), [processId]);
  await onOlder.service.settle(processId);
  const { state, pending, setBy } = await onOlder.timer(1);
  assert.deepEqual([state, pending, setBy.by], ["held", false, "operator"]);
  clock.nowMs += 2 * hourMs;
  assert.equal(await before.run(), 0);
  assert.equal(await engine.run(), 0);
});

test("a timer the engine lost begins anew held and then goes on, so that no passed date is made up", async (context) => {
  const { clock, installation, platform } = await begin(context);
  await platform.deploy(nightly("one"));
  const empty = timerEngine(clock);
  await installation.open(`${installation.file}.other`, empty).deploy(nightly("one"), Held);
  const onEmpty = installation.open(installation.file, {
    ...empty, timers: { order: async (definition, startEventId, order) => await lostOnce(definition, startEventId, order), read: async () => ({ kind: "missing" }) },
  });
  let isLost = true;
  const lostOnce: typeof empty.timers.order = async (definition, startEventId, order) => {
    empty.calls.push(`${order.state}@${order.revision}`);
    if (isLost && order.revision === 0) {
      isLost = false;
      return { kind: "known", timer: heldTimer(1) };
    }
    return { kind: "known", timer: { ...heldTimer(order.revision + 1), state: order.state } };
  };
  empty.calls.length = 0;
  await onEmpty.service.settle(processId);
  assert.deepEqual(empty.calls, ["held@0", "active@1"]);
  assert.deepEqual([(await onEmpty.timer(1)).state, (await onEmpty.timer(1)).pending], [TimerStartState.Active, false]);
});

const heldTimer = (revision: number) => ({ state: TimerStartState.Held, revision, nextDueAt: null, startingDueAt: null, lastStart: null, notMade: [], stoppedBy: null }) as const;

/** Stores the version that the platform lost under its number again, as its deployment does; the engine has no timer of it where `engineWish` is `null`. */
async function comesBack(context: TestContext, engineWish: TimerStartWish | null, choice: TimerStartWish | null) {
  const { clock, engine, installation, platform } = await begin(context);
  engine.silent = engineWish === null;
  await platform.deploy(nightly("one"));
  engine.silent = false;
  if (engineWish === Held) await platform.change(1, Held, 1);
  const metadata = (await platform.definitions.listVersions(processId))[0]!;
  const emptied = installation.open(`${installation.file}.emptied`, engine);
  await emptied.definitions.allocateNext({
    processId, source: metadata.source, semanticProfile: metadata.semanticProfile, startCapabilities: metadata.startCapabilities, sourceOverlay: null,
  }, null, [], 0, emptied.service.ofNewVersion(choice, null, true));
  await emptied.definitions.recordEngineRegistration({ processId, version: 1 }, { state: "registered" });
  return { clock, engine, platform: emptied };
}

test("a version that comes back after the platform lost it takes the state that the engine's timer has", async (context) => {
  for (const wish of [Active, Held]) {
    for (const choice of [null, Active]) {
      const { platform } = await comesBack(context, wish, choice);
      await platform.service.settle(processId);
      const { state, pending, setBy } = await platform.timer(1);
      assert.deepEqual([state, pending, setBy.by], [wish, false, "recovered"]);
    }
  }
});

test("such a version is held where the deployment or an operator says so before the engine answered", async (context) => {
  const chosen = await comesBack(context, Active, Held);
  await chosen.platform.service.settle(processId);
  assert.deepEqual([(await chosen.platform.timer(1)).state, (await chosen.platform.timer(1)).setBy.by], ["held", "deployment"]);
  const operated = await comesBack(context, Active, null);
  assert.equal((await operated.platform.change(1, Held, 1)).kind, "changed");
  const { state, pending, setBy } = await operated.platform.timer(1);
  assert.deepEqual([state, pending, setBy.by], ["held", false, "operator"]);
});

test("such a version is held where the engine has no timer for it, and an operator can release it", async (context) => {
  const { clock, engine, platform } = await comesBack(context, null, Active);
  await platform.service.settle(processId);
  const { state, pending, setBy, revision } = await platform.timer(1);
  assert.deepEqual([state, pending, setBy.by], ["held", false, "recovered"]);
  clock.nowMs += 3 * hourMs;
  assert.equal(await engine.run(), 0);
  assert.equal((await platform.change(1, Active, revision)).kind, "changed");
  assert.equal(await engine.run(), 0, "the dates before the release are not made up");
  clock.nowMs += hourMs;
  assert.equal(await engine.run(), 1);
});
