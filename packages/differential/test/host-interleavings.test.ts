/**
 * The host under other orders of events than the one it usually sees: Workflows, Activities and clients take turns as a
 * seed decides, answers are lost and Runs continue as new, while several clients send at once. The kernel's population
 * runner must explain what came of it by some order of the steps (`interleaving-oracle.ts`). A push runs a fixed set of
 * seeds, of which only those `excused` names may need an excuse; `BPMN_INTERLEAVING_SEEDS=<first>-<last>` runs others,
 * whose excuses it prints, and one seed alone is how a failure is looked at.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { exploring, numbers, run, seedsOf } from "./host-interleavings.ts";
import { cured } from "./interleaving-cured.ts";
import { known, sparesA } from "./interleaving-known.ts";
import { Verdict, judge } from "./interleaving-oracle.ts";
import { replay, shrink, told, type Failing } from "./interleaving-shrink.ts";
import { anyWorkload, corpusWorkloads, drawn } from "./interleaving-workloads.ts";

/** What fails the test: no order explains the run, or the judge or the run came to a bound counted in work. */
const failingVerdicts: ReadonlySet<Verdict> = new Set([Verdict.Unexplained, Verdict.Undecided, Verdict.Unfinished, Verdict.Stuck]);

const chosen = process.env["BPMN_INTERLEAVING_SEEDS"];
const [first, last] = seedsOf(chosen ?? "1-300");
/** The seeds of a push whose run needs an excuse, each looked at and its verdict found right. */
const excused: ReadonlyMap<number, Verdict> = new Map([]);

for (const { id, what, shows } of known) {
  test(`known ${id}: ${what}`, async () => {
    assert.ok(await shows(), `${id} shows no more: take its entry out of interleaving-known.ts, with what it spares`);
  });
}

for (const { what, failing } of cured) {
  test(`an order that once failed: ${what}`, async () => {
    const { verdict, why } = await replay(await failing());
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

test("a call whose answer does not arrive is made again as it was, and one whose caller died anew", async () => {
  const { failing } = known.find(({ id }) => id === "A")!.shows;
  const { workload, plan } = await failing!();
  assert.deepEqual(plan.lost, ["answer of command Process One"]);
  const again = await replay({ workload, plan: { ...plan, lost: [], repeated: plan.lost } });
  assert.equal(again.verdict, Verdict.Serial, again.why);
  assert.ok(again.history.includes(`  repeated: ${plan.lost[0]!}`));
  assert.ok(again.history.includes("command Process One #2"));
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
    const { scheduler, atOnce, plan } = exploring(random, sparesA);
    const outcome = await run(workload, scheduler, atOnce);
    const { verdict, why, kernelRuns } = judge(workload, outcome);
    counts.set(verdict, counts.get(verdict)! + 1);
    for (const event of outcome.happened) happened.set(event, (happened.get(event) ?? 0) + 1);
    if (outcome.history.length > most.moves[0]!) most.moves = [outcome.history.length, seed];
    if (kernelRuns > most.kernelRuns[0]!) most.kernelRuns = [kernelRuns, seed];
    // At once, so that the log names the seed though the process should die in a later one.
    if (verdict !== Verdict.Serial) console.log(`seed ${String(seed)} ${verdict}: ${workload.id}: ${why.split("\n")[0]!.slice(0, 300)}`);
    const unnamed = chosen === undefined && verdict !== Verdict.Serial && excused.get(seed) !== verdict;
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
