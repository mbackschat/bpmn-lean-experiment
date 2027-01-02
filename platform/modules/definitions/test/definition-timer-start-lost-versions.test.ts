/** Timers of versions that the platform lost, deployed to a platform that was put back to an older database, over the engine that has them all. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { DefinitionEngineRegistrationError } from "@bpmn-lean/platform-definitions";

import { text } from "./support/decision-file-platform.ts";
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

/** A process that a message `order` starts, and `Nightly` a timer as well; the engine refuses the second process with that message. */
const byMessage = (id: string, timer = ""): Uint8Array => text(new TextDecoder().decode(nightly("message", timer, id))
  .replace(/<process /u, `<message id="M" name="order"/><interface id="I" name="I"><operation id="O" name="receive"><inMessageRef>M</inMessageRef></operation></interface><process `)
  .replace("</process>", `<startEvent id="S2"><messageEventDefinition id="MD" messageRef="M"><operationRef>O</operationRef></messageEventDefinition></startEvent><sequenceFlow id="F2" sourceRef="S2" targetRef="E"/></process>`));

for (const { way, asVersion } of [{ way: "under the number its sender names", asVersion: 2 }, { way: "as the highest one, past a number that the engine refused", asVersion: null }]) {
  test(`a lost version that comes back ${way} takes the state that its timer has, and is held where the engine has no timer of it`, async (context) => {
    for (const state of ["active", "held", null] as const) {
      const clock = { nowMs: beganMs };
      const engine = timerEngine(clock);
      const installation = await timerInstallation(context, clock);
      const before = installation.open(installation.file, engine);
      await before.deploy(nightly("one"));
      const backup = installation.backup(installation.file);
      await before.deploy(byMessage("Other"));
      engine.silent = state === null;
      await before.deploy(nightly("two"), state);
      engine.silent = false;
      const restored = installation.open(backup, engine);
      if (asVersion === null) {
        await assert.rejects(restored.deploy(byMessage(processId, "<timeCycle>R/PT1H</timeCycle>"), "active"), DefinitionEngineRegistrationError);
        assert.deepEqual([...(await restored.definitions.storedNumbers(processId)).refused], [3]);
      }
      const { state: told, setBy, pending, version } = (await restored.deploy(nightly("two"), null, asVersion))!;
      assert.deepEqual([version, told, setBy.by, pending], [2, state ?? "held", "recovered", false]);
      await restored.service.settle(processId);
      assert.deepEqual((await restored.list()).map((timer) => [timer.version, timer.state, timer.pending]), [[2, state ?? "held", false]]);
      await engine.run();
      clock.nowMs += hourMs;
      assert.equal(await engine.run(), state === "active" ? 1 : 0);
    }
  });
}

test("a new version whose number is passed over for an unreadable deployment gets the timer that its deployment asks for", async (context) => {
  const clock = { nowMs: beganMs };
  const engine = timerEngine(clock);
  const installation = await timerInstallation(context, clock);
  const platform = installation.open(installation.file, engine);
  await platform.deploy(nightly("one"), "held");
  engine.host.population.labelled = async () => null;
  const { state, setBy, pending, schedule, version } = (await platform.deploy(nightly("two"), "active"))!;
  assert.deepEqual([version, state, setBy.by, pending], [2, "active", "deployment", false]);
  assert.notEqual(schedule, null);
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

test("a version deployed after a lost one that nobody can read is held, since only the engine shows that the version before was replaced", async (context) => {
  for (const isReadBefore of [false, true]) {
    const clock = { nowMs: beganMs };
    const engine = timerEngine(clock);
    const installation = await timerInstallation(context, clock);
    const before = installation.open(installation.file, engine);
    await before.deploy(nightly("one"));
    const backup = installation.backup(installation.file);
    await before.deploy(nightly("two"), "held");
    const { labelled } = engine.host.population;
    engine.host.population.labelled = async (deploymentId) => deploymentId === 2 ? null : await labelled.call(engine.host.population, deploymentId);
    const restored = installation.open(backup, engine);
    if (isReadBefore) {
      for (let readings = 0; readings < 2; readings += 1) await restored.service.settle(processId);
      const { state, setBy, pending, revision } = await restored.timer(1);
      assert.deepEqual([state, setBy.by, pending, revision], ["replaced", "recovered", false, 2], "the first reading alone finds the loss");
      assert.deepEqual(await restored.change(1, "active", revision), { kind: "ended" }, "it cannot be released");
    }
    const { state, setBy, pending, version, revision } = (await restored.deploy(nightly("three")))!;
    assert.deepEqual([state, setBy.by, pending], ["held", isReadBefore ? "inherited" : "recovered", false]);
    clock.nowMs += 2 * hourMs;
    assert.equal(await engine.run(), 0);
    await restored.change(version, "active", revision);
    clock.nowMs += hourMs;
    assert.equal(await engine.run(), 1, "the new version can be released");
  }
});

test("no ordinary deployment is taken for one after a loss", async (context) => {
  const begin = async () => {
    const clock = { nowMs: beganMs };
    const engine = timerEngine(clock);
    const installation = await timerInstallation(context, clock);
    const platform = installation.open(installation.file, engine);
    await platform.deploy(nightly("one"));
    return { clock, engine, installation, platform };
  };
  const inherits = async ({ platform }: Pick<Awaited<ReturnType<typeof begin>>, "platform">, version: number, name: string) => {
    await platform.service.settle(processId);
    const { state, setBy, pending } = await platform.timer(version);
    assert.deepEqual([state, setBy.by, setBy.fromVersion, pending], ["active", "inherited", 1, false], name);
  };

  const late = await begin();
  late.engine.silent = true;
  await late.platform.deploy(nightly("two"));
  late.clock.nowMs += 2 * hourMs;
  assert.equal(await late.engine.run(), 1);
  late.engine.silent = false;
  await inherits(late, 2, "the engine ended the timer before by itself, as its next date came after the registration");

  const timerless = await begin();
  timerless.engine.lost = true;
  await timerless.platform.deploy(nightly("two", ""));
  timerless.engine.lost = false;
  await timerless.platform.deploy(nightly("three"));
  await inherits(timerless, 3, "a stored version without a timer replaced it, and the answer to that was lost");

  const refused = await begin();
  await refused.platform.deploy(byMessage("Other"));
  await assert.rejects(refused.platform.deploy(byMessage(processId, "<timeCycle>R/PT1H</timeCycle>")), DefinitionEngineRegistrationError);
  await refused.platform.deploy(nightly("three"));
  await inherits(refused, 3, "the engine refused a version in between");

  const two = await begin();
  const other = two.installation.open(two.installation.file, two.engine);
  two.engine.silent = true;
  await two.platform.deploy(nightly("two"));
  two.engine.silent = false;
  await Promise.all([two.platform.service.settle(processId), other.service.settle(processId), two.platform.service.settle(processId)]);
  await inherits(two, 2, "two servers settle the process at the same moment");
});
