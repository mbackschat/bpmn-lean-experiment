/**
 * The cost witnesses of the TypeScript kernel: one deterministic operation count per mechanism of DC21 (promise register
 * row "Every per-micro-step operation costs O((created + removed) · log S)", `docs/REWRITE-2-PROPOSAL.md`), beside the
 * checked-cache build (`checked-cache.invariance-test.ts`), which checks that the indexes stay coherent where this test checks that
 * they stay cheap. Lean proves the coherence and states no cost, so this test is the cost's only enforcer.
 *
 * Loading `cost-witness.ts` first puts `cost-witness-map.ts` in place of the kernel's ordered-map module, which counts every
 * comparator call made inside a map operation, every callback of a traversal and every entry of a map materialized whole.
 * Each witness (`cost-witness-models.ts`) grows one family of the state to N entries, and its probe is one command whose
 * closure reads or removes from the family while creating and removing O(1) entries of its own; only the probe is counted.
 *
 * The bound: count(2N) / count(N) stays within 1.5. An operation that costs O(log S) grows by about 1 + 1 / log2 S per
 * doubling, 1.1 at the sizes here, and a pass over the family grows by nearly 2, so 1.5 sits between the classes with the
 * margin a kernel change that adds a few lookups needs. The witness whose closure creates N entries (the token queue)
 * divides each count by its micro-steps first, since DC21's bound is per created entry.
 *
 * Each witness also runs its mutants (`cost-witness-table.ts`): an edit of one built kernel module that answers one
 * mechanism's reads, or its removal, by a pass over the whole family, switched on in the same process on the same state.
 * The check that passes the kernel must fail each mutant, and its message names the mechanism; a mutant that stayed within
 * the bound would mean the witness does not exercise its mechanism. Each edit is an exact-once text replacement of the
 * built module, so a kernel change that moves it fails the load instead of leaving a mutant that changes nothing.
 *
 * N is 1,024 or 2,048, the smaller at which each witness's mutants pass 1.6 to 1.8 (2026-12-05), against 1.1 to 1.3 for the
 * kernel (`elements`: 1.66 against 1.08 at 1,024, 2026-12-28; `reach`: 1.79 against 1.05 at 1,024, 2026-12-06); `record` takes 2,048 because only there did the kernel that read every run entered in a cleared scope's parent
 * fail on its own (1.61, against 1.40 at 1,024; 2026-12-05). A mutant that reads the family a few times adds work in
 * proportion to N against a probe whose own count grows as log N, so a mechanism read few times needs N in the thousands.
 * The members stand in the process root beside the cell (`cost-witness-models.ts`), so a read of every entry under the
 * cell's parent is a read of every member. A command finds the occurrence its reference names through the reference index
 * (`refOccurrences`, `hooks.ts`), whose witness (`items`) holds N open items of one element and one process instance:
 * listing and sorting every open item instead, as the kernel did before the index, measured 1.73 there (2026-12-05).
 *
 * The element index is read by the offer of a variable write to Conditional items (`candidateKeys`,
 * `feature/subscriptions/conditions.ts`): one key range of each element's set of open item keys, within the write's scope
 * occurrence. Its witness (`elements`) holds N Conditional catch items of one element, one in each Multi-Instance
 * instance's scope occurrence, and the probe writes the Property of the first instance, so the write finds one of the
 * N items by that range; answering the range by a pass over the element's keys measured 1.66 (2026-12-28). The reach
 * indexes are read by an Inclusive join for the flows its scope occurrence's positions continue on (`positions`,
 * `feature/flow/reach.ts`). Their witness (`reach`) holds N open items of one element in the process root, one key of the
 * root's few, and the probe's completion reaches a join; recounting the positions of every token, open item, scope
 * occurrence, parked arrival and held occurrence instead (`reachEntries`), as the kernel did before the indexes, measured
 * 1.79 (2026-12-06).
 *
 * The retained-record index is read by a completion for the records retained in the scope occurrence it owns
 * (`completed`, `feature/compensation.ts`), and the clearing and the leaving of a scope occurrence drop the records
 * retained there by it (`featureSlotsClear`, `leaveScope`). Its witness (`retained`) holds N records retained in the
 * process root, and the probe completes a Sub-Process; answering any one of the three by a pass over every record, as the
 * kernel did before the index, measured 1.65, and the kernel before the index 1.92, against 1.00 (2026-12-10).
 *
 * A frame, a waiting occurrence's local variables, is idle as long as the occurrence waits, so the idle reports a commit
 * leaves the next closure leave the frames out (`idleSeedOf`). The witness (`frames`) holds N waiting User Tasks with an
 * input parameter, and the probe completes another task; starting the closure's idle index from every idle scope
 * occurrence, as the kernel did before, measured 2.22 per doubling, 149,407 operations against 812 at 1,024 (2026-12-17).
 *
 * Not witnessed: the Multi-Instance run lookup (`lookupRun`). A scan in its place adds one pass over the runs to each
 * lookup, and a probe that looks a run up completes a Multi-Instance instance, whose micro-steps carry about 5,000
 * operations of their own, so the mutant grows 1.25, 1.34 and 1.48 from 1,024, 2,048 and 4,096 runs to twice as many,
 * under the bound at every size (2026-12-06). A chain of six nested instances reads six runs and carries six times the
 * work (1.22 and 1.29 at 1,024 and 2,048).
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { pipelineTestTimeoutMs } from "../../../scripts/pipeline-budget.ts";
import { runCommand } from "../../../scripts/run-command.ts";
import type * as RealMap from "../../kernel/src/state/map.ts";
import { counted, operations, restart } from "./cost-witness-count.ts";
import * as countingMap from "./cost-witness-map.ts";
import { editedText, witnessEdits } from "./cost-witness-mutants.ts";
import type { Measured, Run } from "./cost-witness-run.ts";
import { mutants, type WitnessId, witnesses } from "./cost-witness-table.ts";
import { projectRoot } from "./pipeline-target-support.ts";

const here = (file: string): string => fileURLToPath(new URL(file, import.meta.url));

/** The most a doubling of the family may grow a probe's count. */
const bound = 1.5;

/** The old-space cap of a witness process, as `checked-cache.invariance-test.ts`'s; a process peaks at about 200 MiB of physical footprint (2026-12-05). */
const oldSpaceMiB = 768;

/** How many witness processes run at once: three peak at about 600 MiB, well inside the lane's 2,048 MiB memory brake. */
const concurrency = 3;
let running = 0;
const waiting: Array<() => void> = [];

async function pooled<T>(job: () => Promise<T>): Promise<T> {
  while (running >= concurrency) await new Promise<void>((resume) => { waiting.push(resume); });
  running += 1;
  try {
    return await job();
  } finally {
    running -= 1;
    waiting.shift()?.();
  }
}

/** A witness's two runs of the probe program, at N and 2N, in a process of its own under the cost-witness build. */
async function runWitness(id: WitnessId): Promise<Run> {
  const n = witnesses[id].n;
  const { stdout } = await runCommand(process.execPath, [
    `--max-old-space-size=${String(oldSpaceMiB)}`, "--import", here("./cost-witness.ts"), here("./cost-witness-run.ts"), id, String(n), String(2 * n),
  ], { cwd: projectRoot, env: { ...process.env, COST_WITNESS: id }, timeoutMs: pipelineTestTimeoutMs() });
  return JSON.parse(stdout) as Run;
}

/** count(2N) / count(N) of the measures `pick` selects, per micro-step for a witness that creates N entries. */
function growth(id: WitnessId, run: Run, pick: (probe: Run["probes"][number]) => Measured): number {
  const [at, doubled] = run.probes.map((probe) => pick(probe)) as [Measured, Measured];
  const measure = (measured: Measured): number => witnesses[id].per === "microStep" ? measured.operations / measured.microSteps : measured.operations;
  return measure(doubled) / measure(at);
}

/** The failure the bound reports for `mechanism` at `ratio`, `null` within it: one check for the kernel and for each mutant. */
function boundFailure(mechanism: string, ratio: number): string | null {
  return ratio <= bound ? null : `${mechanism}: count(2N) / count(N) = ${ratio.toFixed(3)}, over ${String(bound)}`;
}

const witnessIds = Object.keys(witnesses) as WitnessId[];

/** Every witness's run, started at once and awaited by its test, so the processes overlap. */
const runs = Object.fromEntries(witnessIds.map((id) => {
  const started = pooled(() => runWitness(id));
  started.catch(() => undefined);
  return [id, started];
})) as Record<WitnessId, Promise<Run>>;

for (const id of witnessIds) {
  test(`the cost witness of ${witnesses[id].mechanisms.join(", ")} stays within ${String(bound)} per doubling and each of its mutants does not`, {
    timeout: pipelineTestTimeoutMs(),
  }, async (t) => {
    const witness = witnesses[id];
    const run = await runs[id];
    assert.deepEqual(run.probes.map((probe) => probe.n), [witness.n, 2 * witness.n]);
    for (const probe of run.probes) {
      for (const family of witness.families) {
        assert.ok((probe.sizes[family] ?? 0) >= probe.n, `${id}: the ${family} family holds ${String(probe.sizes[family])} entries before the probe, fewer than N = ${String(probe.n)}`);
      }
      // The token queue is no state field to read: a closure that ran N micro-steps queued and took N tokens.
      assert.ok(probe.real.microSteps >= (witness.per === "microStep" ? probe.n : 1), `${id}: the probe committed ${String(probe.real.microSteps)} micro-steps, fewer than it needs`);
    }
    const real = growth(id, run, (probe) => probe.real);
    const failure = boundFailure(witness.mechanisms.join(", "), real);
    assert.equal(failure, null, failure ?? "");
    const named = Object.entries(mutants).filter(([, mutant]) => mutant.witness === id);
    assert.ok(named.length > 0, `${id}: no mutant, so nothing shows the witness exercises its mechanism`);
    const ratios = [`kernel ${real.toFixed(3)}`];
    for (const [name, mutant] of named) {
      const ratio = growth(id, run, (probe) => probe.mutants[name]!);
      const found = boundFailure(mutant.mechanism, ratio);
      assert.notEqual(found, null, `the ${name} mutant of ${mutant.mechanism} passes the bound at N = ${String(witness.n)}: ${ratio.toFixed(3)}`);
      assert.ok(found?.startsWith(`${mutant.mechanism}:`), `the failure of the ${name} mutant does not name its mechanism: ${found ?? ""}`);
      ratios.push(`${name} ${ratio.toFixed(3)}`);
    }
    t.diagnostic(`${id} N=${String(witness.n)}: ${ratios.join(", ")}; kernel operations ${run.probes.map((probe) => String(probe.real.operations)).join(" -> ")}`);
  });
}

test("a witness process counts the same operations on every run", { timeout: pipelineTestTimeoutMs() }, async () => {
  assert.deepEqual(await runWitness("queue"), await runs.queue);
});

test("the counting map module covers every export of the kernel's map module and wraps each", async () => {
  // guard-exception(16): harness: the counting map must wrap every export of the kernel's map module, not answer for it.
  const real = await import(new URL("./state/map.js", import.meta.resolve("@bpmn-lean/kernel")).href) as typeof RealMap;
  const names = Object.keys(real).sort();
  assert.deepEqual(Object.keys(countingMap).filter((name) => name !== "exportCoverage").sort(), names, "the counting module exports other names than the kernel's");
  assert.deepEqual(Object.keys(countingMap.exportCoverage).sort(), names, "the coverage table names other exports than the kernel's");
  for (const name of names) {
    assert.notEqual((countingMap as Record<string, unknown>)[name], (real as Record<string, unknown>)[name], `${name} is the kernel's own function, so its work is not counted`);
  }
});

test("the counting map module counts a comparator call, a traversal callback and a map materialized whole", () => {
  const compare = (left: number, right: number): number => left - right;
  const built = [3, 1, 2].reduce<RealMap.OrderedMap<number, string>>((map, key) => countingMap.orderedInsert(map, key, String(key), compare), null);
  restart();
  assert.equal(countingMap.orderedGet(built, 2, compare), "2");
  assert.deepEqual(counted(), { comparisons: 1, callbacks: 0, materialized: 0 });
  restart();
  countingMap.orderedSelect(built, () => true);
  assert.deepEqual(counted(), { comparisons: 0, callbacks: 3, materialized: 0 });
  restart();
  countingMap.orderedEntries(built);
  const count = counted();
  assert.deepEqual(count, { comparisons: 0, callbacks: 0, materialized: 3 });
  assert.equal(operations(count), 3);
  countingMap.orderedGet(built, 2, compare);
  assert.deepEqual(counted(), { comparisons: 0, callbacks: 0, materialized: 3 }, "an operation outside a probe was counted");
});

test("an edit of a built module whose text is not there once fails the load", () => {
  const edit = Object.values(mutants).flatMap((mutant) => mutant.edits)[0]!;
  // guard-exception(16): harness: a made-up URL of a built module for the mutant loader's text edit; nothing loads it.
  const url = "file:///x/packages/kernel/dist/state/range.js";
  const edits = [{ ...edit, module: /range\.js$/u, from: "needle", to: "(replaced)" }];
  assert.throws(() => editedText(url, edits, "no such stretch"), /matches 0 places, not one/u);
  assert.throws(() => editedText(url, edits, "needle and needle"), /matches 2 places, not one/u);
  assert.match(editedText(url, edits, "a needle"), /\(replaced\)/u);
  for (const id of witnessIds) assert.ok(witnessEdits(id).length > 0, `${id}: its mutants edit no module`);
});
