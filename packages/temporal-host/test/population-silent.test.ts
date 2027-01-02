/**
 * An instance that runs and does not answer, as one whose Worker cannot replay it, stops nobody for good
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)): a command that asks it is refused once
 * it was silent for ten minutes and nobody was reached, and where a wait has no end the caller hears that the population
 * stands. A Signal that an instance threw passes it over instead (`passed-over.test.ts`). The compiled Workflows, Activities and clients run on the stand-in for Temporal, whose Queries of a
 * broken chain fail at once.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { PopulationStandCause } from "@bpmn-lean/temporal-host/host";

import type { CommandAnswer, PopulationRefusal } from "../src/population-contract.ts";
import type { EndedFor, Silence, Silent } from "../src/population-silent.ts";
import { chainOf, hosted as roles, reached, waitsAt } from "./fixtures/hosted-population.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { flows } from "./fixtures/service-tasks.ts";
import { hosted, ingressId, withInstance } from "./fixtures/standing-host.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { PopulationStandsError } = await load("population-gone") as typeof import("../src/population-gone.ts");
const { Silences, carriedSilence, endedForOf, heldAt, lineWaitAt, remembered, silenceGapMs, silenceKeptMs, silencesKept, silencesOf, stillSilent } = await load("population-silent") as typeof import("../src/population-silent.ts");
const { registryShardWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");

const code = "host.population.receiverUnanswered";
const minute = 60_000;
const resolutionOf = (answer: CommandAnswer | PopulationRefusal): unknown => "resolution" in answer ? answer.resolution : answer;
const stands = (error: unknown): boolean => error instanceof PopulationStandsError && error.code === code;

type Host = Awaited<ReturnType<typeof withInstance>>;
/** What a call comes to and after how many minutes. */
const timed = async <T>(host: Host, told: ReturnType<typeof host.calling<T>>): Promise<readonly [T, number]> => {
  const began = host.temporal.now;
  assert.ok(await host.temporal.settle(() => told.settled, { limit: 20_000 }), "no answer");
  if (told.error !== undefined) throw told.error;
  return [told.answer as T, (host.temporal.now - began) / minute];
};
const passes = async ({ temporal }: Pick<Host, "temporal">, minutes: number): Promise<void> => {
  const until = temporal.now + minutes * minute;
  await temporal.settle(() => temporal.now >= until, { limit: 50_000 });
};

test("a Message whose scan meets an instance that does not answer is refused after ten minutes, and one behind it goes on", async () => {
  const host = await withInstance();
  const { temporal, publishing, run, population, calling, settled, took } = host;
  temporal.breaks("One");
  const events = run().info.historyLength;
  const first = publishing("m1");
  const other = publishing("other", "nobody waits for this");
  const began = temporal.now;
  const stands = async () => (await settled(calling(() => population.standing()))).stands;
  await passes(host, 1);
  assert.deepEqual(await stands(), []);
  await passes(host, 2);
  const [stand, ...more] = await stands();
  assert.deepEqual([stand?.cause === PopulationStandCause.InstanceSilent && [stand.chain.workflowId, stand.others, stand.sinceMs - began < minute], more], [["One", 0, true], []]);
  const [refused, sinceThen] = await timed(host, first);
  const minutes = sinceThen + 3;
  assert.deepEqual(resolutionOf(refused), { kind: "rejected", code });
  assert.ok(minutes >= 10 && minutes < 12, String(minutes));
  assert.deepEqual(resolutionOf((await timed(host, other))[0]), { kind: "noMatch" });
  assert.ok(run().info.historyLength - events < 60, "an attempt is no Event");
  assert.deepEqual(await settled(calling(() => population.result("m1"))), { kind: "settled", answer: refused }, "the refusal is recorded");

  const [again, atOnce] = await timed(host, publishing("m2"));
  assert.deepEqual([resolutionOf(again), atOnce < 1], [{ kind: "rejected", code }, true], "the Run remembers the silence");
  temporal.mends("One");
  const [taken] = await timed(host, publishing("m3"));
  assert.deepEqual([(resolutionOf(taken) as { readonly kind: string }).kind, took()], ["committed", 1], "it is still registered");
  temporal.breaks("One");
  const [anew, later] = await timed(host, publishing("m4"));
  assert.deepEqual([resolutionOf(anew), later >= 10], [{ kind: "rejected", code }, true], "its answer ended the silence");
});

test("an instance that did anything else since its silence, as an input of its own caller, is waited for anew", async () => {
  const { temporal, publish, deliver, answer } = await roles();
  const refusedAfter = async (commandId: string, name: string): Promise<number> => {
    const [began, told] = [temporal.now, publish(commandId, name)];
    assert.ok(await temporal.settle(() => told.answer !== undefined, { limit: 20_000 }));
    assert.deepEqual(resolutionOf(told.answer!), { kind: "rejected", code });
    return (temporal.now - began) / minute;
  };
  temporal.breaks(chainOf("R"));
  assert.ok(await refusedAfter("first", "N") >= 10);
  temporal.mends(chainOf("R"));
  assert.equal((await answer(deliver("R", "First", "N"))).outcome, "committed");
  await temporal.settle(undefined, { patient: false });
  temporal.breaks(chainOf("R"));
  assert.ok(await refusedAfter("second", "Q") >= 10);
});

/** Processes that each wait for a Message of their own. */
const names = ["M0", "M1", "M2"] as const;
const waitsFor = (name: string) => wireProgram("message", [name],
  [`<bpmn:intermediateCatchEvent id="C"><bpmn:messageEventDefinition id="CD" messageRef="${name}"/></bpmn:intermediateCatchEvent>`,
    flows(["Start", "C"], ["C", "End"])].join(""), null, { key: `K${name}` });
/** A population with `each` instances that wait for each name. */
async function crowded(each: number) {
  const host = await hosted();
  for (const [index, name] of names.entries()) {
    const program = await waitsFor(name);
    assert.ok("deploymentId" in await host.settled(host.deploying(name, program), true));
    for (let instance = 0; instance < each; instance += 1) {
      assert.equal((await host.settled(host.starting(`${name}-${String(instance)}`, program, index + 1), true)).outcome, "committed");
    }
  }
  return host;
}

test("many silent instances at several Messages cost the population ten minutes once, however rarely a command comes", async () => {
  const host = await crowded(8);
  for (const name of names) for (let instance = 0; instance < 8; instance += 1) host.temporal.breaks(`${name}-${String(instance)}`);
  const took: number[] = [];
  for (let command = 0; command < 9; command += 1) {
    const [refused, minutes] = await timed(host, host.publishing(`m${String(command)}`, names[command % names.length]));
    assert.deepEqual(resolutionOf(refused), { kind: "rejected", code });
    took.push(minutes);
    if (command === 5) host.temporal.now += 30 * minute;
  }
  assert.ok(took[0]! >= 10 && took.slice(1).every((minutes) => minutes < 0.1), took.join());
  assert.equal(host.run().info.runId, host.temporal.run(ingressId)!.info.runId);
});

test("an instance that fails once is asked again and takes its Message, also after another one was silent", async () => {
  const host = await crowded(1);
  const { temporal, publishing } = host;
  temporal.breaks("M0-0");
  await timed(host, publishing("m0", "M0"));
  temporal.breaks("M1-0");
  const told = publishing("m1", "M1");
  await temporal.settle(undefined, { patient: false });
  temporal.mends("M1-0");
  assert.equal((resolutionOf((await timed(host, told))[0]) as { readonly kind: string }).kind, "committed");
  // The one that answered since had been asked, so the mark of the first is still there.
  temporal.breaks("M2-0");
  assert.ok((await timed(host, publishing("m2", "M2")))[1] < 0.1);
});

for (const [what, becomes] of [["was repaired", (host: Host) => { host.temporal.mends("M0-0"); }],
  ["was terminated", (host: Host) => { host.temporal.terminate("M0-0"); }]] as const) {
  test(`an instance is refused for a short failure within an hour of the last silent one, and no longer, though that ${what} and nobody asked it since`, async () => {
    const host = await crowded(1);
    const { temporal, publishing } = host;
    /** Whether a Message to `M1` is refused, whose instance fails for six seconds. */
    const refusedAfter = async (commandId: string, minutes: number): Promise<boolean> => {
      temporal.now += minutes * minute;
      temporal.breaks("M1-0");
      const told = publishing(commandId, "M1");
      await passes(host, 0.1);
      temporal.mends("M1-0");
      return JSON.stringify(resolutionOf((await timed(host, told))[0])) === JSON.stringify({ kind: "rejected", code });
    };
    temporal.breaks("M0-0");
    await timed(host, publishing("m0", "M0"));
    becomes(host);
    assert.deepEqual([await refusedAfter("within", 50), await refusedAfter("within that one's hour", 50), await refusedAfter("later", 61)], [true, true, false]);
  });
}

test("time in which every Worker was away counts for no silence", async () => {
  const host = await withInstance();
  const { temporal, publishing } = host;
  temporal.breaks("One");
  const began = temporal.now;
  const told = publishing("m1");
  await passes(host, 0.1);
  temporal.now += 4 * minute;
  const back = temporal.now;
  assert.deepEqual(resolutionOf((await timed(host, told))[0]), { kind: "rejected", code });
  assert.ok(temporal.now - back >= 10 * minute, `${String((temporal.now - began) / minute)} minutes in all`);
});

test("a silence interrupted by one answer, or by a registry shard that does not answer either, begins anew", async () => {
  const host = await withInstance();
  const { temporal, publishing } = host;
  const shard = registryShardWorkflowId("P", 0);
  temporal.breaks("One");
  const first = publishing("m1");
  await passes(host, 8);
  temporal.breaks(shard);
  await passes(host, 30);
  assert.ok(!first.settled || first.error !== undefined, "nobody is refused for a Worker or a server that is away");
  temporal.mends(shard);
  await passes(host, 9);
  const held = await host.settled(host.calling(() => host.population.result("m1")));
  assert.equal(held.kind, "pending", JSON.stringify(held));
  await passes(host, 3);
  const refused = await host.settled(host.calling(() => host.population.result("m1")));
  assert.deepEqual(refused.kind === "settled" && resolutionOf(refused.answer), { kind: "rejected", code });
});

test("a broadcast that reached nobody yet is refused for a silent instance, though others would take it", async () => {
  const { temporal, broadcast, start } = await roles();
  await start("L1", "L");
  temporal.breaks(chainOf("L"));
  const told = broadcast("b", "S");
  assert.ok(await temporal.settle(() => told.answer !== undefined, { limit: 20_000 }));
  assert.deepEqual(resolutionOf(told.answer!), { kind: "rejected", code });
  assert.ok(waitsAt(temporal, "L1", "Heard"), "nobody was reached");
});

test("a Message that did its own part is told so while the Signal it caused waits for a silent instance", async () => {
  const { temporal, publish, population, calling, answer } = await roles();
  temporal.breaks(chainOf("L"));
  const sent = publish("m", "N");
  const until = temporal.now + minute;
  await temporal.settle(() => temporal.now >= until, { limit: 20_000 });
  const { kind, reached: own } = await answer(calling(() => population.result("m"))) as { readonly kind: string; readonly reached?: unknown };
  assert.deepEqual([sent.answer, kind, own], [undefined, "pending",
    { resolution: { kind: "committed", target: { processInstanceId: "R", elementId: "First", activation: 1 } }, chain: chainOf("R") }]);
  assert.ok(await temporal.settle(() => sent.answer !== undefined, { limit: 20_000 }));
  assert.equal((resolutionOf(sent.answer!) as { readonly kind: string }).kind, "committed");
});

test("a caller whose command waits as pending hears that the population stands as well, and one of a command under way in time hears nothing", async () => {
  const host = await withInstance();
  const { temporal, publishing, before, population, calling, settled } = host;
  // The instance falls silent once it was asked, so its delivery is under way.
  before("deliverInOrder", () => { temporal.breaks("One"); });
  const commands = Array.from({ length: 6 }, (_, index) => publishing(`m${String(index)}`));
  await passes(host, 14);
  assert.ok(commands.every((told) => !told.settled));
  assert.deepEqual(await settled(calling(() => population.result("m5"))), { kind: "pending" });
  await passes(host, 3);
  assert.ok(commands.every((told) => stands(told.error)), commands.map(({ error }) => String(error)).join("; "));
  assert.deepEqual(await settled(calling(() => population.result("m5"))), { kind: "pending", standing: code });
  temporal.mends("One");
  await temporal.settle();
  assert.equal((await settled(calling(() => population.result("m5")))).kind, "settled");
  assert.equal(temporal.run(ingressId)!.status, "RUNNING");
});

test("a silence counts from the second attempt that found it, and only while attempts find it without a gap", () => {
  const limit = 10 * minute;
  /** What an attempt at `at` finds of `X` after the one that left `left`. */
  const finds = (left: Silence | null, at: number, told: Silent = { silent: [] }, heard: readonly number[] = []) => {
    const silences = new Silences(told, heard, left, at);
    const silence = silences.found("X");
    assert.deepEqual(silences.found("X"), silence, "an attempt that asks twice counts once");
    return { silence, refuses: silences.refuses(silence) };
  };
  const one = finds(null, 1_000);
  assert.deepEqual(one, { silence: { workflowId: "X", sinceMs: null, seenMs: 1_000 }, refuses: false });
  const two = finds(one.silence, 5_000);
  assert.deepEqual<unknown>(two, { silence: { workflowId: "X", sinceMs: 5_000, seenMs: 5_000 }, refuses: false });
  let last: ReturnType<typeof finds> = two;
  for (let at = 5_000 + 2 * minute; at < 5_000 + limit; at += 2 * minute) last = finds(last.silence, at);
  assert.equal(last.refuses, false);
  assert.equal(finds(last.silence, 5_000 + limit).refuses, true);
  assert.equal(finds(last.silence, last.silence.seenMs + silenceGapMs + 1).silence.sinceMs, null, "nobody asked for so long");
  assert.equal(finds(last.silence, last.silence.seenMs - 1).silence.sinceMs, null, "the clock was set back");
  assert.equal(finds({ workflowId: "Y", sinceMs: 0, seenMs: 5_000 }, 6_000).silence.sinceMs, null, "another one's");

  const another = { silent: ["Y"] };
  assert.equal(finds(null, 1_000, another).refuses, false, "one failure alone never refuses");
  assert.equal(finds(one.silence, 5_000, another).refuses, true, "another instance was silent for the whole time");
  assert.equal(finds(one.silence, 5_000, another, [0]).refuses, false, "which answered since");
  assert.equal(finds(one.silence, 5_000, { ...another, lately: 1 }, [0]).refuses, true, "there were others, of which nobody knows the names");

  const inLine = (left: Silence, at: number): boolean => {
    const silences = new Silences(another, [], left, at, (workflowId) => workflowId === "X");
    return silences.refuses(silences.found("X"));
  };
  assert.deepEqual([inLine(one.silence, 5_000), inLine(last.silence, 5_000 + limit)], [false, true], "one that awaits its turn to be rebuilt gets the whole time and no more");
});

test("a silent instance is asked alone, those before it together, and the ingress hears which of them answered", () => {
  const silences = new Silences({ silent: ["c", "e", "f"] }, [2], { workflowId: "d", sinceMs: 0, seenMs: 0 }, 1);
  assert.deepEqual(silences.together(["a", "b", "c", "d"]), ["a", "b"]);
  assert.deepEqual(silences.together(["c", "d", "e"]), ["c"]);
  assert.deepEqual(silences.together(["f", "g", "d"]), ["f", "g"]);
  assert.deepEqual(silences.heard, [2]);
  for (const workflowId of ["a", "e", "d"]) silences.answered(workflowId);
  assert.deepEqual([silences.heard, silences.together(["d", "e"]), silences.found("d").sinceMs], [[2, 1], ["d", "e"], null]);
});

test("a Run remembers the newest instances it refused commands for, each for an hour after the last of those", () => {
  const refused = (workflowId: string | null, atMs = 0): EndedFor => ({ workflowId, atMs });
  const many = Array.from({ length: silencesKept + 1 }, (_, index) => refused(String(index))).reduce(remembered, [] as readonly EndedFor[]);
  assert.deepEqual(stillSilent(heldAt(many, 0)), { silent: Array.from({ length: silencesKept }, (_, index) => String(silencesKept - index)) });
  const again = remembered(many, refused("5", minute));
  assert.deepEqual([again.length, stillSilent(heldAt(again, silenceKeptMs - 1)).silent.length], [silencesKept, silencesKept]);
  assert.deepEqual([stillSilent(heldAt(again, silenceKeptMs)), stillSilent(heldAt(again, silenceKeptMs + minute))], [{ silent: ["5"] }, { silent: [] }]);
  const others = remembered(remembered(again, refused(null, minute)), refused(null, 2 * minute));
  assert.deepEqual(stillSilent(heldAt(others, silenceKeptMs + minute)), { silent: [], lately: 1 }, "others, whom nobody named, count once and by the last of them");
  const of = (count: number, atMs: number): EndedFor => ({ workflowId: null, atMs, count });
  const fewer = remembered(remembered([of(99, 0)], of(2, minute)), of(1, 2 * minute));
  assert.deepEqual([minute, silenceKeptMs, silenceKeptMs + minute, silenceKeptMs + 2 * minute].map((at) => stillSilent(heldAt(fewer, at)).lately), [99, 2, 1, undefined],
    "a look that passes few over does not forget that there were many, for their hour");
  const run = [...many.slice(0, 2), { ...refused(null), count: 3 }];
  assert.deepEqual([stillSilent(run).lately, stillSilent(silencesOf(carriedSilence(run, null)))], [3, { silent: [], lately: 5 }], "the next Run knows for how many a wait ended");
  const early = [refused("1", 3 * minute), of(2, 2 * minute), refused("2", minute), of(99, 0)];
  const next = silencesOf(carriedSilence(early, null));
  for (const at of [3 * minute, ...[0, 1, 2, 3].map((later) => silenceKeptMs + later * minute)]) {
    const [here, there] = [early, next].map((kept) => endedForOf(stillSilent(heldAt(kept, at))));
    assert.equal(there, here, `the next Run counts as many after ${String(at / minute)} minutes`);
  }
  assert.deepEqual(next.map(({ count }) => count), [1, 3, 4, 101]);
  const spread = Array.from({ length: 6 }, (_, index) => refused(String(index), (6 - index) * minute));
  assert.deepEqual(carriedSilence(spread, null).silences, [6, 3, 2, 1].map((at) => ({ atMs: at * minute, count: 7 - at })), "of more than four numbers the newest and the largest go along");
  assert.deepEqual(heldAt([refused("5", 24 * 60 * minute), refused("6")], minute), [refused("5", minute), refused("6")], "a time to come counts as now");
  const lineWait = { ms: 7 * minute, atMs: minute };
  assert.deepEqual([lineWaitAt(lineWait, silenceKeptMs), lineWaitAt(lineWait, silenceKeptMs + minute), lineWaitAt(lineWait, 0)], [lineWait, null, { ...lineWait, atMs: 0 }], "how long looks waited for a line lapses likewise");
  assert.deepEqual([carriedSilence([], lineWait), carriedSilence([], null)], [{ lineWait }, {}]);
});
