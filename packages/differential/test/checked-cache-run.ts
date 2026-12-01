/**
 * The programs of the checked-cache test (`checked-cache.test.ts`), each in its own process, in the normal build or, with
 * `--import ./checked-cache.ts`, the checked one (and with `--import ./checked-cache-mutant.ts`, a mutant of it):
 * - `checked-cache-run.ts answers <cases.json> <out.json> [<scenario>...]` runs the cases of `key-order-cases.ts` (the
 *   named scenarios' only, when given) through the TypeScript kernel and writes a `CheckedRun`;
 * - `checked-cache-run.ts shard <cases.json> <out.json> <index> <count>` does the same for the `index`th of `count`
 *   contiguous shards of the cases, so the corpus test holds one shard's run in a process at a time;
 * - `checked-cache-run.ts compensation-witness` removes the one compensation run of a hand-built state that holds a
 *   running context and a resume and prints the violations the whole check finds, as the corpus never removes a run
 *   that holds a context.
 */
import { createHash } from "node:crypto";
import { readFile, writeFile } from "node:fs/promises";

import type { Compensable, CompensationRun, ScopeOccurrenceId, State } from "../../kernel/src/state.ts";
import { checkWhole } from "./checked-cache-check.ts";
import { state as kernel } from "./checked-cache-kernel.ts";
import { takeReport } from "./checked-cache-observe.ts";
import { type KeyOrderCase, typeScriptAnswer } from "./key-order-cases.ts";

/** What `answers` and `shard` write: each case's scenario and its answer's sha256, in case order, and what the checked build saw. */
export type CheckedRun = Readonly<{
  /** The number of cases in the file, of which `scenarios` are the ones this run took. */
  total: number;
  scenarios: readonly string[];
  digests: readonly string[];
  /** The cases with a violation, and the index rows and check points that found one in each. */
  flagged: ReadonlyArray<Readonly<{ scenario: string; found: ReadonlyArray<Readonly<{ row: string; at: string }>> }>>;
  violations: number;
  steps: number;
  starts: number;
  commits: number;
}>;

/** The cases of the file a run takes. */
type Selection = (all: readonly KeyOrderCase[]) => readonly KeyOrderCase[];

/** The named scenarios' cases, every case when none is named. */
function named(only: readonly string[]): Selection {
  return (all) => {
    const cases = only.length === 0 ? all : all.filter((one) => only.includes(one.scenario));
    if (cases.length !== (only.length === 0 ? all.length : only.length)) throw new Error("a named scenario is not a case");
    return cases;
  };
}

/** The `index`th of `count` contiguous shards, which together take each case once, in case order. */
function shardOf(index: number, count: number): Selection {
  if (!Number.isInteger(index) || !Number.isInteger(count) || index < 0 || index >= count) throw new RangeError(`shard ${String(index)} of ${String(count)}`);
  return (all) => all.slice(Math.floor(index * all.length / count), Math.floor((index + 1) * all.length / count));
}

/** The selected cases and the file's case count, the other cases left for the collector rather than held through the run. */
async function load(casesPath: string, select: Selection): Promise<{ total: number; cases: readonly KeyOrderCase[] }> {
  const all = JSON.parse(await readFile(casesPath, "utf8")) as KeyOrderCase[];
  return { total: all.length, cases: [...select(all)] };
}

async function answers(casesPath: string, outPath: string, select: Selection): Promise<void> {
  const { total, cases } = await load(casesPath, select);
  const scenarios: string[] = [], digests: string[] = [], flagged: Array<CheckedRun["flagged"][number]> = [];
  let [violations, steps, starts, commits] = [0, 0, 0, 0];
  for (const one of cases) {
    const answer = typeScriptAnswer(one.batch);
    const seen = takeReport();
    scenarios.push(one.scenario);
    digests.push(createHash("sha256").update(answer).digest("hex"));
    violations += seen.violations.length;
    steps += seen.steps;
    starts += seen.starts;
    commits += seen.commits;
    if (seen.violations.length > 0) {
      const found = new Map(seen.violations.map(({ row, at }) => [`${row}|${at}`, { row, at }]));
      flagged.push({ scenario: one.scenario, found: [...found.values()] });
    }
  }
  const written: CheckedRun = { total, scenarios, digests, flagged, violations, steps, starts, commits };
  await writeFile(outPath, JSON.stringify(written), "utf8");
}

/** A run that holds a running context, put into the compensation data of a fresh state and removed again. */
function compensationWitness(): { afterPut: number; afterRemove: unknown } {
  const fresh = kernel.initial("i", []);
  const scope = kernel.scopeList(fresh.scopes)[0]!.id;
  const handler: Compensable = {
    subject: "Task", handler: "Undo", scope, occurrence: { processInstanceId: "i", element: "Task", activation: 1, role: kernel.ActivationRole.Element },
    completion: 1, closure: 0, snapshot: null, children: [],
  };
  const run: CompensationRun = {
    trigger: { processInstanceId: "i", element: "Throw", activation: 1 }, scope, pending: [], running: [["1:a#0/" as ScopeOccurrenceId, handler]],
    leave: null, resume: { tag: kernel.ResumeTag.Occur, element: "Boundary", scope, leave: kernel.leaveOutgoing }, joins: [], readied: [],
  };
  const put = kernel.compensationsPutRun(fresh.slots.compensation, run);
  const removed = kernel.compensationsRemoveRun(put, { scope: run.scope, trigger: run.trigger });
  const at = (compensation: State["slots"]["compensation"]) => checkWhole({ ...fresh, slots: { ...fresh.slots, compensation } }, "commit");
  return { afterPut: at(put).length, afterRemove: at(removed) };
}

if (import.meta.main) {
  const [command, casesPath, outPath, ...only] = process.argv.slice(2);
  switch (command) {
    case "answers":
      if (casesPath === undefined || outPath === undefined) throw new TypeError("usage: checked-cache-run.ts answers <cases.json> <out.json> [<scenario>...]");
      await answers(casesPath, outPath, named(only));
      break;
    case "shard": {
      const [index, count] = only;
      if (casesPath === undefined || outPath === undefined || index === undefined || count === undefined) {
        throw new TypeError("usage: checked-cache-run.ts shard <cases.json> <out.json> <index> <count>");
      }
      await answers(casesPath, outPath, shardOf(Number(index), Number(count)));
      break;
    }
    case "compensation-witness":
      console.log(JSON.stringify(compensationWitness()));
      break;
    default:
      throw new TypeError(`unknown program ${String(command)}`);
  }
}
