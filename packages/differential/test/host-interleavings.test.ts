/**
 * The host under other orders of events than the one it usually sees: Workflows, Activities and clients take turns as a
 * seed decides, answers are lost and Runs continue as new, while several clients send at once. The kernel's population
 * runner must explain what came of it by some order of the steps (`interleaving-oracle.ts`). A push runs a fixed set of
 * seeds, of which only those `excused` names may need an excuse; `BPMN_INTERLEAVING_SEEDS=<first>-<last>` runs others,
 * whose excuses it prints, and one seed alone is how a failure is looked at.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { boundarySequence, boundarySequenceThrowing } from "../../temporal-host/test/fixtures/boundary-sequence.ts";
import { exploring, following, nothing, numbers, run, seedsOf } from "./host-interleavings.ts";
import { cured } from "./interleaving-cured.ts";
import { known } from "./interleaving-known.ts";
import { Verdict, judge } from "./interleaving-oracle.ts";
import { replay, shrink, told, type Failing } from "./interleaving-shrink.ts";
import { anyWorkload, broadcast, cancel, complete, corpusWorkloads, drawn, ownWorkload, publish, reachedWithinItsOwn, start, throwingToEachOther } from "./interleaving-workloads.ts";

/** What fails the test: no order explains the run, or the judge or the run came to a bound counted in work. */
const failingVerdicts: ReadonlySet<Verdict> = new Set([Verdict.Unexplained, Verdict.Undecided, Verdict.Unfinished, Verdict.Stuck]);

const chosen = process.env["BPMN_INTERLEAVING_SEEDS"];
const [first, last] = seedsOf(chosen ?? "1-300");
/**
 * The seeds of a push whose run needs an excuse, each looked at and its verdict found right; one that needs none any more
 * fails.
 */
const excused: ReadonlyMap<number, Verdict> = new Map([
  // A Message finds an instance waiting that its next completions end, so it waits no more when the delivery comes (CIB-LIM-0206).
  [216, Verdict.ReceiverGone],
  [257, Verdict.ReceiverGone],
]);

for (const { id, what, shows } of known) {
  test(`known ${id}: ${what}`, async () => {
    assert.ok(await shows(), `${id} shows no more: take its entry out of interleaving-known.ts`);
  });
}

for (const { what, failing } of cured) {
  test(`an order that once failed: ${what}`, async () => {
    const { verdict, why, unmet } = await replay(await failing());
    assert.deepEqual(unmet, [], "the order still happens: every move its plan decides about came");
    assert.equal(verdict, Verdict.Serial, why);
  });
}

test("a scenario added to the corpus changes only the runs that take it", async () => {
  const corpus = await corpusWorkloads();
  const random = numbers(1);
  const draws = Array.from({ length: 400 }, random);
  const added = drawn(corpus, draws[0]!);
  const without = corpus.filter((workload) => workload !== added);
  const moved = draws.filter((draw) => drawn(corpus, draw) !== drawn(without, draw));
  assert.ok(moved.length > 0 && moved.every((draw) => drawn(corpus, draw) === added));
  assert.ok(new Set(draws.map((draw) => drawn(corpus, draw).id)).size > corpus.length / 2, "most scenarios are drawn");
});

test("a range of seeds that holds none is refused", () => {
  assert.deepEqual(seedsOf("3-3"), [3, 3]);
  for (const text of ["5-1", "5", "", "1-2-3"]) assert.throws(() => seedsOf(text), /names no seeds/u);
});

test("a call whose answer does not arrive is made again under the same Update ID, and its input acts once", async () => {
  const workload = ownWorkload("repeated", { moving: await boundarySequence("message", true, ["H1", ["M"]], ["H2", []]) }, [start("moving", "One"), complete("moving", "One", "H1")], 0, 0);
  const { verdict, why, history } = await replay({ workload, plan: { ...nothing, repeated: ["answer of command Process One"] } });
  assert.equal(verdict, Verdict.Serial, why);
  assert.ok(history.includes("  repeated: answer of command Process One"));
  assert.ok(history.includes("command Process One #2"));
});

test("a command made again after its ingress continued as new is judged where it was performed, not under the number it is answered with", async () => {
  const { verdict, why, unmet } = await replay({
    workload: ownWorkload("numbered again", { moving: await boundarySequence("message", true, ["H1", ["M"]], ["H2", []]) }, [start("moving", "One"), publish("send 1"), publish("send 2")], 1, 3),
    plan: { ...nothing, repeated: ["answer of command Ingress"], suggested: ["task Ingress #19"] } });
  assert.deepEqual(unmet, []);
  assert.equal(verdict, Verdict.Serial, why);
});

test("a later step under the identifier of an earlier command keeps its own place, whether its content is the same or another", async () => {
  const moving = await boundarySequence("message", true, ["H1", ["M"]], ["H2", []]);
  for (const again of [publish("send 1"), { ...publish("send 1"), address: { name: "Other" } }]) {
    const steps = [start("moving", "One"), start("moving", "Two"), publish("send 1"), publish("send 2"), complete("moving", "Two", "H1"), again];
    const { verdict, why } = await replay({ workload: ownWorkload("sent under an earlier identifier", { moving }, steps, 0, 0), plan: nothing });
    assert.equal(verdict, Verdict.Serial, why);
  }
});

test("a delivery that throws nothing is taken at once, though its instance owes a hand-off", async () => {
  const programs = { throws: await boundarySequenceThrowing("Z", ["T1", []], ["T2", ["M"]]), waits: await boundarySequence("signal", true, ["W", ["Z"]]) };
  const { verdict, why, history } = await replay({ workload: ownWorkload("throws nothing", programs,
    [start("throws", "One"), start("waits", "Two"), complete("throws", "One", "T1"), publish("send")], 2, 4), plan: nothing });
  assert.equal(verdict, Verdict.Serial, why);
  const at = (label: string): number => history.indexOf(label);
  assert.ok(at("populationDeliver Process One") > 0 && at("populationDeliver Process One") < at("settlePopulationEmit of Ingress begins"), "it owes one");
  assert.equal(at("populationDeliver Process One #2"), -1);
});

test("two instances that wait for each other's Signal both go on whoever is first, where each waits before it throws", async () => {
  const instances = [["one", "A"], ["other", "B"]] as const;
  for (const beside of [false, true]) {
    const programs = await throwingToEachOther(beside);
    for (const order of [instances, instances.toReversed()]) {
      for (const from of [2, 4]) {
        // Together the form without the parallel branch is CIB-LIM-0212 (`interleaving-known.ts`).
        if (!beside && from === 2) continue;
        const workload = ownWorkload("each other", programs, [...instances.map(([ref, id]) => start(ref, id)), ...order.map(([ref, id]) => complete(ref, id, "T"))], from, 4);
        const outcome = await run(workload, following(nothing).scheduler);
        assert.equal(judge(workload, outcome).verdict, Verdict.Serial);
        const waits = new Map((outcome.states as readonly { readonly instanceId: string; readonly openWaits: readonly { readonly id: { readonly elementId: string } }[] }[])
          .map(({ instanceId, openWaits }) => [instanceId, openWaits.map(({ id }) => id.elementId)]));
        assert.deepEqual(order.map(([, id]) => waits.get(id)), [["Done"], [beside ? "Done" : "C"]]);
      }
    }
  }
});

// The kernel's runner has no such order, since it finishes what one input throws before it takes the next.
test("an instance reached inside its own hand-offs has each of its Signals performed once, in the order it threw them", async () => {
  const instances = [["throws", "A"], ["hearsFirst", "B"], ["hearsSecond", "C"], ["hearsInOrder", "D"], ["answersFirst", "E"], ["answersSecond", "F"]] as const;
  const steps = [...instances.map(([ref, id]) => start(ref, id)), ...["T1", "T2", "T3"].map((task) => complete("throws", "A", task))];
  const workload = ownWorkload("reached within its own", await reachedWithinItsOwn(), steps, instances.length, steps.length,
    { callers: steps.map(() => 0), registry: { shards: 1, pageEntries: 1 } });
  const { states, history } = await run(workload, following(nothing).scheduler);
  const read = history.filter((event) => /^readPopulationIntents of Ingress.* begins$/u.test(event)).length;
  const refused = history.filter((event) => /^populationDeliver Process A(?: #\d+)?$/u.test(event)).length;
  assert.deepEqual([read, refused], [3, 4], "it owes one inside each of its first two, for which it refuses a delivery");
  const waits = new Map((states as readonly { readonly instanceId: string; readonly openWaits: readonly { readonly id: { readonly elementId: string } }[] }[])
    .map(({ instanceId, openWaits }) => [instanceId, openWaits.map(({ id }) => id.elementId)]));
  // Whoever waits for one Signal twice heard it once, and whoever waits for two heard them in their order.
  assert.deepEqual(["A", "B", "C", "D", "E", "F"].map((id) => waits.get(id)), [[], ["C2"], ["C2"], ["Done"], [], []]);
});

test("some order explains a cancellation that meets a completion, a Signal its instance waits for and another cancellation", async () => {
  const moving = await boundarySequence("signal", true, ["H1", ["M"]], ["H2", []]);
  const workload = ownWorkload("cancelled", { moving }, [start("moving", "One"), start("moving", "Two"),
    complete("moving", "One", "H1"), broadcast("send 1"), cancel("moving", "One", "cancel 1"), cancel("moving", "One", "cancel 2"), complete("moving", "Two", "H1"),
    broadcast("send 2")], 2, 7);
  for (let seed = first; seed <= Math.min(last, first + 19); seed += 1) {
    const { scheduler, atOnce } = exploring(numbers(seed));
    const { verdict, why } = judge(workload, await run(workload, scheduler, atOnce));
    assert.equal(verdict, Verdict.Serial, `seed ${String(seed)}: ${why}`);
  }
});

test("some order of the steps explains what came of every interleaving", async (context) => {
  const corpus = await corpusWorkloads();
  const counts = new Map<Verdict, number>(Object.values(Verdict).map((verdict) => [verdict, 0]));
  const happened = new Map<string, number>();
  const most = { moves: [0, 0], kernelRuns: [0, 0] };
  const failures: { readonly seed: number; readonly verdict: Verdict; readonly failing: Failing }[] = [];
  const startedAt = performance.now();
  for (let seed = first; seed <= last; seed += 1) {
    const random = numbers(seed);
    const workload = await anyWorkload(corpus, random);
    const { scheduler, atOnce, plan } = exploring(random);
    const outcome = await run(workload, scheduler, atOnce);
    const { verdict, why, kernelRuns } = judge(workload, outcome);
    counts.set(verdict, counts.get(verdict)! + 1);
    for (const event of outcome.happened) happened.set(event, (happened.get(event) ?? 0) + 1);
    if (outcome.history.length > most.moves[0]!) most.moves = [outcome.history.length, seed];
    if (kernelRuns > most.kernelRuns[0]!) most.kernelRuns = [kernelRuns, seed];
    // At once, so that the log names the seed though the process should die in a later one.
    if (verdict !== Verdict.Serial) console.log(`seed ${String(seed)} ${verdict}: ${workload.id}: ${why.split("\n")[0]!.slice(0, 300)}`);
    const unnamed = chosen === undefined && verdict !== (excused.get(seed) ?? Verdict.Serial);
    if (failingVerdicts.has(verdict) || unnamed) failures.push({ seed, verdict, failing: { workload, plan: plan() } });
  }
  context.diagnostic(`seeds ${String(first)}-${String(last)} in ${String(Math.round(performance.now() - startedAt))} ms: ${
    [...counts].map(([verdict, count]) => `${verdict} ${String(count)}`).join(", ")}; most moves ${most.moves.join(" at seed ")}, most kernel runs ${
    most.kernelRuns.join(" at seed ")}`);
  // In how many runs each kind of event happened: a bound of the host whose event is not here was never reached.
  context.diagnostic(`happened: ${[...happened].sort(([left], [right]) => left < right ? -1 : 1).map(([event, count]) => `${event} ${String(count)}`).join("; ")}`);
  const [earliest] = failures;
  if (earliest === undefined) return;
  const { spent, ...short } = await shrink(earliest.failing, earliest.verdict);
  assert.fail(`${String(failures.length)} seeds fail: ${failures.map(({ seed, verdict }) => `${String(seed)} ${verdict}`).join(", ")}\nthe first, ${
    String(earliest.seed)}, made short${spent === null ? "" : ` until a bound was spent (${spent})`}:\n${await told(short)}`);
});
