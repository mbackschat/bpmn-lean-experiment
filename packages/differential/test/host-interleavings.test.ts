/**
 * The host under other orders of events than the one it usually sees: Workflows, Activities and clients take turns as a
 * seed decides, answers are lost and Runs continue as new, while several clients send at once. The kernel's population
 * runner must explain what came of it by some order of the steps (`interleaving-oracle.ts`). A push runs a fixed set of
 * seeds; `BPMN_INTERLEAVING_SEEDS=<first>-<last>` runs others, and one seed alone is how a failure is looked at.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { exploring, numbers, run } from "./host-interleavings.ts";
import { known, sparesA } from "./interleaving-known.ts";
import { Verdict, judge } from "./interleaving-oracle.ts";
import { shrink, told, type Failing } from "./interleaving-shrink.ts";
import { anyWorkload, corpusWorkloads } from "./interleaving-workloads.ts";

/** About the moves of one run, over which `exploring` spreads the places where the leading actor falls behind. */
const movesOfARun = 150;

const range = /^(\d+)-(\d+)$/u.exec(process.env["BPMN_INTERLEAVING_SEEDS"] ?? "1-300");
if (range === null) throw new Error("BPMN_INTERLEAVING_SEEDS is <first>-<last>");
const [first, last] = [Number(range[1]), Number(range[2])];

for (const { id, what, shows } of known) {
  test(`known ${id}: ${what}`, async () => {
    assert.ok(await shows(), `${id} shows no more: take its entry out of interleaving-known.ts, with what it spares`);
  });
}

test("some order of the steps explains what came of every interleaving", async (context) => {
  const corpus = await corpusWorkloads();
  const counts = new Map<Verdict, number>(Object.values(Verdict).map((verdict) => [verdict, 0]));
  const failures: { readonly seed: number; readonly verdict: Verdict; readonly failing: Failing }[] = [];
  const startedAt = performance.now();
  for (let seed = first; seed <= last; seed += 1) {
    const random = numbers(seed);
    const workload = await anyWorkload(corpus, random);
    const { scheduler, plan } = exploring(random, movesOfARun, sparesA);
    const { verdict } = judge(workload, await run(workload, scheduler));
    counts.set(verdict, counts.get(verdict)! + 1);
    if (verdict === Verdict.Unexplained || verdict === Verdict.Stuck) failures.push({ seed, verdict, failing: { workload, plan: plan() } });
  }
  context.diagnostic(`seeds ${String(first)}-${String(last)} in ${String(Math.round(performance.now() - startedAt))} ms: ${
    [...counts].map(([verdict, count]) => `${verdict} ${String(count)}`).join(", ")}`);
  const [earliest] = failures;
  if (earliest === undefined) return;
  assert.fail(`${String(failures.length)} seeds fail: ${failures.map(({ seed, verdict }) => `${String(seed)} ${verdict}`).join(", ")}\nthe first, ${
    String(earliest.seed)}, made short:\n${await told(await shrink(earliest.failing, earliest.verdict))}`);
});
