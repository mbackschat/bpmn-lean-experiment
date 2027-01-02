/**
 * A Signal that an instance threw passes over the instances that do not answer
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress), CIB-INT-0033): its step committed, so
 * nobody can refuse it, and everything behind it waits. Whether they waited for it nobody knows, so the population tells of
 * them among the Signals that failed. The compiled Workflows, Activities and clients run on the stand-in for Temporal, whose
 * Queries of a broken chain fail at once.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { PopulationStandCause } from "@bpmn-lean/temporal-host/host";

import type { FailedSignal } from "../src/signal-notices.ts";
import { listener, quiet } from "./fixtures/closed-receiver.ts";
import { config, hosted, ingressId } from "./fixtures/standing-host.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { Rounds, awaitedLimitMs, silenceGapMs, silenceLimit } = await load("population-silent") as typeof import("../src/population-silent.ts");
const { RebuildGate } = await load("rebuild-gate") as typeof import("../src/rebuild-gate.ts");
const { PopulationClient } = await load("client") as typeof import("../src/client.ts");
const { registryShardWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");

const code = "host.population.receiverUnanswered";
const minute = 60_000;

/** The instances `listening`, each waiting for the Signal that every instance throws which the Message `N` starts. */
async function listened(...listening: readonly string[]) {
  const host = await hosted();
  const { temporal, settled, calling, population, publishing } = host;
  for (const [name, program] of [["throws", await quiet("message")], ["listens", listener]] as const) {
    assert.ok("deploymentId" in await settled(host.deploying(name, program), true));
  }
  for (const name of listening) assert.equal((await settled(host.starting(name, listener, 2), true)).outcome, "committed");
  /** The Signal that the Message `commandId` causes: whom it reached, after how many minutes, and what the population then tells of failed ones. */
  const thrown = async (commandId: string): Promise<readonly [readonly unknown[], number]> => {
    const [began, told] = [temporal.now, publishing(commandId, "N")];
    assert.ok(await temporal.settle(() => told.settled, { limit: 20_000 }), "no answer");
    if (told.error !== undefined) throw told.error;
    const answer = told.answer!;
    if ("refused" in answer) return assert.fail(answer.refused);
    const { entries } = answer.resolution as unknown as { readonly entries: readonly { readonly kind: string; readonly target?: { readonly processInstanceId: string } }[] };
    return [entries.flatMap(({ kind, target }) => kind === "delivered" ? [target?.processInstanceId] : []), (temporal.now - began) / minute];
  };
  const failed = async (): Promise<readonly FailedSignal[]> => (await settled(calling(() => population.standing()))).notices.failed;
  const waitsAt = (name: string): readonly string[] => (JSON.parse((temporal.peek(name, "hostView", 0) as { readonly text: string }).text) as
    { readonly view: { readonly openWaits: readonly { readonly id: { readonly elementId: string } }[] } }).view.openWaits.map(({ id }) => id.elementId);
  const passes = async (minutes: number): Promise<void> => {
    let over = false;
    temporal.after(minutes * minute, "clock", `${String(minutes)} minutes`, () => { over = true; });
    await temporal.settle(() => over, { limit: 50_000 });
  };
  const stands = async () => (await settled(calling(() => population.standing()))).stands;
  return { ...host, thrown, failed, waitsAt, passes, stands };
}

test("a thrown Signal reaches everybody else after ten minutes, tells of the silent one, and is not sent to it later", async () => {
  const { temporal, thrown, failed, waitsAt } = await listened("A", "B", "C");
  temporal.breaks("B");
  const [reached, minutes] = await thrown("first");
  assert.deepEqual(reached, ["A", "C"]);
  assert.ok(minutes >= 10 && minutes < 13, String(minutes));
  const [line, ...more] = await failed();
  assert.deepEqual([line?.deploymentId, line?.elementId, line?.code, line?.count, line?.receiver, more], [null, null, code, 1, { kind: "mayWait", processInstanceId: "B" }, []]);
  assert.equal(typeof line?.senderId, "string");

  temporal.mends("B");
  await temporal.settle();
  assert.deepEqual([waitsAt("A"), waitsAt("B")], [["Last"], ["Heard"]], "it waits on, for the next one");
  const [later, atOnce] = await thrown("second");
  assert.deepEqual([later, atOnce < 0.1, waitsAt("B")], [["B"], true, ["Last"]]);
  assert.equal((await failed())[0]?.count, 1);
});

test("while a thrown Signal's look waits, an operator hears after two minutes for which instance and how many more, with the beginning of the wait, and nothing once it is over", async () => {
  const { temporal, publishing, passes, stands } = await listened("A", "B", "C", "D");
  temporal.breaks("B");
  temporal.breaks("C");
  const began = temporal.now;
  const told = publishing("first", "N");
  await passes(1);
  assert.deepEqual(await stands(), []);
  await passes(2);
  const [stand, ...more] = await stands();
  assert.ok(stand?.cause === PopulationStandCause.InstanceSilent);
  assert.deepEqual([stand.chain.workflowId, stand.others, more], ["B", 1, []]);
  assert.ok(stand.sinceMs >= began && stand.sinceMs < began + minute, String(stand.sinceMs - began));
  temporal.mends("B");
  await passes(2);
  const [other] = await stands();
  assert.deepEqual(other?.cause === PopulationStandCause.InstanceSilent && [other.chain.workflowId, other.others], ["C", 0], "one that answers is named no more");
  assert.ok(await temporal.settle(() => told.settled, { limit: 20_000 }));
  assert.deepEqual(await stands(), []);
});

test("the population tells all the rest of itself where the server does not describe the ingress or the instance it waits for", async () => {
  const { temporal, settled, calling, publishing, passes } = await listened("A", "B");
  temporal.breaks("B");
  publishing("first", "N");
  await passes(3);
  const client = temporal.client();
  const away = () => Promise.reject(new Error("the server is away"));
  const told = (over: object) => settled(calling(() => new PopulationClient({ ...client, ...over } as never, "P", config).standing()));
  const ofIngress = await told({ workflowService: { ...client.workflowService, describeWorkflowExecution: away } });
  assert.deepEqual([ofIngress.stands, ofIngress.waiting === null], [[], false]);
  const ofInstance = await told({ workflow: { ...client.workflow, getHandle: (...of: Parameters<typeof client.workflow.getHandle>) => {
    const handle = client.workflow.getHandle(...of);
    return of[0] === "B" ? { ...handle, describe: away } : handle;
  } } });
  assert.deepEqual([ofInstance.stands.map((stand) => stand.cause === PopulationStandCause.InstanceSilent ? stand.chain : stand.cause), ofInstance.waiting],
    [[{ workflowId: "B", memo: null }], ofIngress.waiting]);
});

test("once an instance was passed over, others are after two failed attempts, one failure alone passes nobody over, and the count goes on", async () => {
  const { temporal, publishing, thrown, failed, waitsAt } = await listened("A", "B", "C", "D");
  temporal.breaks("A");
  temporal.breaks("B");
  temporal.breaks("C");
  assert.deepEqual((await thrown("first"))[0], ["D"]);
  assert.deepEqual((await failed()).map(({ count, receiver }) => [count, receiver]), [[3, { kind: "mayWait", processInstanceId: "C" }]]);
  const [reached, minutes] = await thrown("second");
  assert.deepEqual([reached, minutes < 0.1], [[], true]);
  assert.equal((await failed())[0]?.count, 6);

  // Of those passed over the last alone was named, and that there were others is remembered as well.
  temporal.mends("C");
  temporal.mends("B");
  const told = publishing("third", "N");
  await temporal.settle(undefined, { patient: false });
  temporal.mends("A");
  assert.ok(await temporal.settle(() => told.settled, { limit: 5_000 }));
  assert.deepEqual([waitsAt("A"), (await failed())[0]?.count], [["Last"], 6], "it failed once");
});

test("the ingress's next Run does not begin the ten minutes anew, for an hour after the last wait that ended", async () => {
  const { temporal, thrown, failed, waitsAt, passes } = await listened("A", "B", "C");
  /** The minutes the Signal of `commandId` takes, which the ingress performs in its next Run. */
  const inNextRun = async (commandId: string): Promise<number> => {
    const { info } = temporal.run(ingressId)!;
    info.continueAsNewSuggested = true;
    const [, minutes] = await thrown(commandId);
    assert.notEqual(temporal.run(ingressId)!.info.runId, info.runId);
    return minutes;
  };
  temporal.breaks("A");
  assert.deepEqual((await thrown("first"))[0], ["B", "C"]);
  const lately = await inNextRun("second");
  assert.ok(lately < 0.1, String(lately));
  assert.deepEqual([(await failed())[0]?.count, waitsAt("B")], [2, ["Last"]]);
  await passes(61);
  const anew = await inNextRun("third");
  assert.ok(anew >= 10, String(anew));
});

test("a wait that ended by a clock a day ahead counts for an hour from now on, in this Run and in the next", async () => {
  for (const continues of [false, true]) {
    const { temporal, thrown, passes } = await listened("A", "B", "C");
    temporal.now += 24 * 60 * minute;
    temporal.breaks("A");
    temporal.breaks("B");
    assert.deepEqual((await thrown("first"))[0], ["C"]);
    // Only that there was another one besides B keeps the time of then: B answers, and A is found silent anew.
    temporal.mends("B");
    temporal.now -= 24 * 60 * minute;
    if (continues) temporal.run(ingressId)!.info.continueAsNewSuggested = true;
    const [, lately] = await thrown("second");
    assert.ok(lately < 0.1, String(lately));
    await passes(61);
    const [, anew] = await thrown("third");
    assert.ok(anew >= 10, `${String(anew)} minutes, ${continues ? "the next Run" : "the same Run"}`);
  }
});

test("time in which the registry shard did not answer either passes nobody over", async () => {
  const { temporal, publishing, waitsAt, passes, failed } = await listened("A");
  const shard = registryShardWorkflowId("P", 0);
  temporal.breaks("A");
  const told = publishing("first", "N");
  await passes(5);
  temporal.breaks(shard);
  await passes(30);
  assert.ok(!told.settled || told.error !== undefined);
  temporal.mends(shard);
  await passes(8);
  assert.deepEqual(await failed(), [], "the ten minutes began anew");
  temporal.mends("A");
  await temporal.settle(() => waitsAt("A")[0] === "Last", { limit: 5_000 });
  assert.deepEqual(waitsAt("A"), ["Last"]);
  assert.equal(temporal.run(ingressId)!.status, "RUNNING");
});

test("a silence counts from the second round, over any number of attempts, and begins anew once nobody asked for too long", () => {
  const nobody = { silent: [] };
  const first = new Rounds(nobody, 1_000, null);
  first.asks(0);
  assert.deepEqual([first.left, first.over(1, 1, false)], [{ sinceMs: null, seenMs: 1_000, heard: [], awaitedMs: 0, awaits: false }, false], "one round alone passes nobody over");
  const second = new Rounds(nobody, 5_000, first.left);
  second.asks(1);
  assert.deepEqual([second.left.sinceMs, second.over(1, 0, false), second.over(1, 1, false)], [5_000, false, true]);
  assert.deepEqual([second.over(3, 3, false), second.over(4, 3, false)], [true, false], "one more than a wait ended for may be healthy");
  // A round of a hundred that never answer takes several attempts, and more time than the gap.
  let last = second;
  for (let at = 5_000 + 2 * minute; at < 5_000 + silenceLimit.ms; at += 2 * minute) {
    last = new Rounds(nobody, at, last.left);
    assert.equal(last.interrupted, false);
    last.asks(2);
    assert.deepEqual([last.left.sinceMs, last.over(1, 0, false)], [5_000, false]);
  }
  const over = new Rounds(nobody, 5_000 + silenceLimit.ms, last.left);
  over.asks(3);
  assert.equal(over.over(1, 0, false), true);
  assert.equal(new Rounds(nobody, last.left.seenMs + silenceGapMs + 1, last.left).interrupted, true);
  assert.equal(new Rounds(nobody, last.left.seenMs - 1, last.left).interrupted, true, "the clock was set back");

  const told = new Rounds({ silent: ["X", "Y"] }, 5_000, first.left);
  told.asks(1);
  assert.deepEqual([told.isKnown("X"), told.isKnown("Z"), told.over(2, 0, false), told.over(3, 0, false)], [true, false, true, false]);
  told.answered("X");
  assert.deepEqual([told.left.heard, told.over(1, 0, false), told.over(2, 0, false)], [[0], true, false]);
  told.answered("Y");
  assert.deepEqual([told.left.heard, told.over(1, 0, false)], [[0, 1], false], "all of them run again");
  const others = new Rounds({ silent: ["X"], lately: 2 }, 5_000, first.left);
  others.asks(1);
  assert.deepEqual([others.over(3, 0, false), others.over(4, 0, false)], [true, false]);
});

test("a look waits for those that await their turn to be rebuilt, for half an hour in all, in which a time without any attempt does not count", () => {
  const lately = { silent: [], lately: 9 };
  /** How a look goes on from `left` with a round every minute, of which one that stands in the line stays silent, and for how many. */
  const waits = (from: number, left: import("../src/population-silent.ts").RoundsLeft | null, told: import("../src/population-silent.ts").Silent = lately) => {
    for (let round = 0; ; round += 1) {
      const rounds: InstanceType<typeof Rounds> = new Rounds(told, from + round * minute, left);
      rounds.asks(round);
      if (rounds.over(1, 0, true)) return { rounds: round, left: rounds.left };
      left = rounds.left;
      assert.ok(round < 100, "it has no end");
    }
  };
  const whole = waits(0, null);
  assert.deepEqual([whole.rounds * minute, whole.left.awaitedMs, whole.left.awaits], [awaitedLimitMs, awaitedLimitMs, false], "two failed attempts are not enough for it, half an hour is");
  const page = waits(0, null, { ...lately, awaitedMs: awaitedLimitMs - 5 * minute });
  assert.equal(page.rounds, 5, "what the pages before it waited counts");
  const left = { sinceMs: 0, seenMs: 0, heard: [], awaitedMs: 7 * minute, awaits: true };
  const back = new Rounds(lately, silenceGapMs + 1, left);
  back.asks(0);
  assert.equal(back.left.awaitedMs, 7 * minute, "the Worker was away");
  const others = new Rounds(lately, minute, { ...left, awaits: false });
  others.asks(1);
  assert.equal(others.left.awaitedMs, 7 * minute, "nobody awaited a turn");
});

test("a thrown Signal waits twenty minutes for an instance in its Worker's line, though another one was passed over, and for half an hour in all with the Signals behind it", async () => {
  const { temporal, publishing, settled, starting, thrown, waitsAt, passes, failed } = await listened("B");
  temporal.breaks("B");
  assert.deepEqual((await thrown("first"))[0], []);
  for (const name of ["A", "C"]) assert.equal((await settled(starting(name, listener, 2), true)).outcome, "committed");
  const stopping = new AbortController();
  const gate = new RebuildGate(stopping.signal, () => undefined);
  // Longer than the test may take, since the gate opens by the time of this process.
  const waiting = (workflowId: string) => gate.enter({ workflowId, runId: workflowId, taskMs: 1_800_000, attempt: async () => null });
  const leave = await waiting("nobody");
  const missed = async () => (await failed())[0]?.count;
  try {
    temporal.breaks("C");
    waiting("A").catch(() => undefined);
    temporal.breaks("A");
    publishing("second", "N");
    await passes(20);
    assert.deepEqual([waitsAt("A"), await missed()], [["Heard"], 1], "nobody was passed over");
    temporal.mends("A");
    await passes(2);
    assert.deepEqual([waitsAt("A"), await missed()], [["Last"], 3], "B and C were passed over once A answered");
    waiting("C").catch(() => undefined);
    const { info } = temporal.run(ingressId)!;
    info.continueAsNewSuggested = true;
    const [, third] = await thrown("third");
    assert.notEqual(temporal.run(ingressId)!.info.runId, info.runId);
    assert.ok(third > 7 && third < 13, `${String(third)} minutes of the half hour were left, in the next Run`);
    const [, fourth] = await thrown("fourth");
    assert.ok(fourth < 1, `${String(fourth)} minutes`);
    assert.equal(await missed(), 7);
    await passes(61);
    publishing("fifth", "N");
    await passes(20);
    assert.equal(await missed(), 7, "an hour later the half hour begins anew");
  } finally {
    stopping.abort();
    leave(false);
  }
});

test("a Signal that everybody answered in the end leaves the whole half hour to those behind it", async () => {
  const { temporal, publishing, settled, starting, waitsAt, passes, failed } = await listened();
  const stopping = new AbortController();
  const gate = new RebuildGate(stopping.signal, () => undefined);
  const waiting = (workflowId: string) => gate.enter({ workflowId, runId: workflowId, taskMs: 1_800_000, attempt: async () => null });
  const leave = await waiting("nobody");
  try {
    for (const [name, commandId] of [["A", "first"], ["B", "second"]] as const) {
      assert.equal((await settled(starting(name, listener, 2), true)).outcome, "committed");
      waiting(name).catch(() => undefined);
      temporal.breaks(name);
      publishing(commandId, "N");
      await passes(25);
      assert.deepEqual([waitsAt(name), await failed()], [["Heard"], []], `${commandId}: nobody was passed over in 25 minutes`);
      temporal.mends(name);
      await passes(2);
      assert.deepEqual([waitsAt(name), await failed()], [["Last"], []]);
    }
  } finally {
    stopping.abort();
    leave(false);
  }
});
