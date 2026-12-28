/**
 * An instance that runs and does not answer, as one whose Worker cannot replay it, stops nobody for good
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)): a command that asks it is refused once
 * it was silent for ten minutes and nobody was reached, and where nothing may be refused the caller hears that the
 * population stands. The compiled Workflows, Activities and clients run on the stand-in for Temporal, whose Queries of a
 * broken chain fail at once.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { CommandAnswer, PopulationRefusal } from "../src/population-contract.ts";
import { chainOf, hosted as roles, reached, waitsAt } from "./fixtures/hosted-population.ts";
import { ingressId, withInstance } from "./fixtures/standing-host.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { PopulationStandsError } = await load("population-gone") as typeof import("../src/population-gone.ts");
const { Silences, isUnanswered, remembered, silencesKept } = await load("population-silent") as typeof import("../src/population-silent.ts");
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
  const [refused, minutes] = await timed(host, first);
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
  temporal.now += 10 * minute;
  const [anew, later] = await timed(host, publishing("m4"));
  assert.deepEqual([resolutionOf(anew), later >= 10], [{ kind: "rejected", code }, true], "a silence nobody found for ten minutes counts anew");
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

test("a Signal thrown to a silent instance is not refused: its caller hears that the population stands, and it is delivered once that answers", async () => {
  const { temporal, publish } = await roles();
  temporal.breaks(chainOf("L"));
  const began = temporal.now;
  const told = publish("first", "N");
  assert.ok(await temporal.settle(() => told.error !== undefined || told.answer !== undefined, { limit: 20_000 }));
  assert.ok(stands(told.error), String(told.error));
  const minutes = (temporal.now - began) / minute;
  assert.ok(minutes >= 15 && minutes < 17, String(minutes));
  temporal.mends(chainOf("L"));
  await temporal.settle();
  assert.ok(waitsAt(temporal, "L", "Last"), "its Signal arrived");
});

test("a caller whose command waits as pending hears that the population stands as well, and one of a command under way in time hears nothing", async () => {
  const host = await withInstance();
  const { temporal, publishing, before, population, calling, settled } = host;
  // The instance falls silent once it was asked, so its delivery is under way.
  before("deliverPopulation", () => { temporal.breaks("One"); });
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

test("a silence counts from the second attempt that found it, and only while it is found again within its limit", () => {
  const limit = 10 * minute;
  const one = new Silences([], 1_000).found("X");
  assert.deepEqual(one, { workflowId: "X", sinceMs: null, seenMs: 1_000 });
  const attempt = new Silences([one], 5_000);
  const two = attempt.found("X");
  assert.deepEqual([two.sinceMs, attempt.found("X")], [5_000, two], "an attempt that asks twice counts once");
  assert.equal(isUnanswered(new Silences([two], 5_000 + limit - 1).found("X")), false);
  assert.equal(new Silences([two], 5_000 + limit).found("X").sinceMs, null);
  const kept = new Silences([two], 5_000 + limit - 1).found("X");
  assert.equal(isUnanswered(new Silences([kept], 5_000 + limit).found("X")), true);
  attempt.answered("X");
  assert.equal(attempt.found("X").sinceMs, null);
});

test("a silent instance is asked alone, those before it together, and a Run remembers the newest silences", () => {
  const silence = (workflowId: string, seenMs = 0) => ({ workflowId, sinceMs: 0, seenMs });
  const silences = new Silences([silence("c"), silence("e")], 1);
  assert.deepEqual(silences.together(["a", "b", "c", "d"]), ["a", "b"]);
  assert.deepEqual(silences.together(["c", "d", "e"]), ["c"]);
  assert.deepEqual(silences.together(["d"]), ["d"]);
  const many = Array.from({ length: silencesKept + 1 }, (_, index) => silence(String(index))).reduce(remembered, []);
  assert.deepEqual([many.length, many[0]?.workflowId, many.some(({ workflowId }) => workflowId === "0")], [silencesKept, String(silencesKept), false]);
  assert.deepEqual(remembered(many, silence("5", 9)).filter(({ workflowId }) => workflowId === "5"), [silence("5", 9)]);
});
