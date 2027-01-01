// How long each named test file takes with the guard of validators and Query handlers and without it, in rounds on one computer, in turn
// first with and first without. "Without" is the stand-in of the commit given, which has no guard. At the end each file runs once more with
// counters in the guard, which say how many handlers it compared and how long that took. Writes lines that begin with READING.
//   guard-rounds.mjs <commit without the guard> <seconds in all> <seconds for each run> <rounds> <file>...
import { execFileSync, spawnSync } from "node:child_process";
import { readFileSync, writeFileSync } from "node:fs";
import path from "node:path";

const [commit, seconds, each, rounds, ...files] = process.argv.slice(2);
const standIn = "packages/temporal-host/test/temporal-stand-in.ts";
const guard = "packages/temporal-host/test/fixtures/written-by.ts";
const [guarded, comparing] = [standIn, guard].map((file) => readFileSync(file, "utf8"));
const unguarded = execFileSync("git", ["show", `${commit}:${standIn}`], { encoding: "utf8", maxBuffer: 1e8 });
if (!guarded.includes("writesNothing") || unguarded.includes("writesNothing")) throw new Error("the two stand-ins are not one with the guard and one without");
const replaced = (text, from, to) => {
  if (text.split(from).length !== 2) throw new Error(`not there once: ${from}`);
  return text.replace(from, () => to);
};
const counting = replaced(comparing, "  const { outcome, written, failure } = writtenBy(handler, call);\n", `  const began = performance.now();
  const { outcome, written, failure } = writtenBy(handler, call);
  const counted = (globalThis as any).comparisons ??= (() => {
    const all = { known: new WeakSet(), by: new Map<string, number[]>(), repeated: 0 };
    process.on("exit", () => {
      for (const [what, [count, ms]] of [...all.by].sort((one, other) => other[1][1]! - one[1][1]!)) console.log(\`COUNTED \${what}: \${String(count)} comparisons, \${String(Math.round(ms!))} ms with the handlers' own work\`);
      console.log(\`COUNTED repeated Queries not compared: \${String(all.repeated)}\`);
    });
    return all;
  })();
  for (const what of ["all", counted.known.has(handler) ? "of a handler seen before" : "the first of a handler", name]) {
    const sum = counted.by.get(what) ?? [0, 0];
    counted.by.set(what, [sum[0] + 1, sum[1] + performance.now() - began]);
  }
  counted.known.add(handler);
`);
const repeating = replaced(guarded, "if (run.compared?.has(again) === true) return handler(...args);", "if (run.compared?.has(again) === true) { if ((globalThis as any).comparisons) (globalThis as any).comparisons.repeated += 1; return handler(...args); }");

const until = Date.now() + Number(seconds) * 1_000;
const read = (line) => { console.log(`READING rounds: ${line}`); };
const more = process.env.TRIAL_NODE_ARGS?.split(" ") ?? [];
const started = (file, isTest) => {
  const began = performance.now();
  const ended = spawnSync(process.execPath, [...more, "--import", "./scripts/deep-assert-budget.ts", ...isTest ? ["--test", "--test-concurrency=1"] : [], file],
    { encoding: "utf8", maxBuffer: 1e9, timeout: Number(each) * 1_000 });
  return { ...ended, taken: (performance.now() - began) / 1_000 };
};
const timed = (file, hasGuard) => {
  writeFileSync(standIn, hasGuard ? guarded : unguarded);
  const { status, signal, stdout, taken } = started(file, true);
  const which = hasGuard ? "with" : "without";
  if (status !== 0) read(`${path.basename(file)} ${which} the guard ended with ${String(signal ?? status)} after ${taken.toFixed(0)} s: ${/^ℹ fail \d+$/mu.exec(stdout)?.[0] ?? "no count"}`);
  const seeds = /seeds \d+-\d+ in (\d+) ms/u.exec(stdout)?.[1];
  return { taken, green: status === 0, seeds: seeds === undefined ? null : Number(seeds) / 1_000 };
};
const all = (readings) => readings.map((reading) => reading.toFixed(1)).join(", ");
const compared = (what, without, withGuard) => {
  const more = Math.min(...withGuard) / Math.min(...without) - 1;
  read(`${what}: ${all(without)} s without, ${all(withGuard)} s with; the shortest of each: ${(more * 100).toFixed(0)} %${more > 0.2 ? ", MORE THAN A FIFTH" : ""}`);
};
try {
  for (const file of files) {
    const readings = { true: [], false: [] };
    for (let round = 0; round < Number(rounds); round += 1) {
      for (const hasGuard of round % 2 === 0 ? [false, true] : [true, false]) {
        if (Date.now() > until) read(`${path.basename(file)} ${hasGuard ? "with" : "without"} the guard NOT MEASURED in round ${String(round + 1)}, the time is over`);
        else readings[hasGuard].push(timed(file, hasGuard));
      }
    }
    const green = (hasGuard) => readings[hasGuard].filter((reading) => reading.green);
    if (green(true).length === 0 || green(false).length === 0) {
      read(`${path.basename(file)}: NOT COMPARED, no green run of both kinds`);
      continue;
    }
    compared(path.basename(file), green(false).map(({ taken }) => taken), green(true).map(({ taken }) => taken));
    const seeds = [false, true].map((hasGuard) => green(hasGuard).flatMap((reading) => reading.seeds ?? []));
    if (seeds.every(({ length }) => length > 0)) compared(`${path.basename(file)}, its seeds alone`, ...seeds);
  }
  writeFileSync(standIn, repeating);
  writeFileSync(guard, counting);
  for (const file of files) {
    if (Date.now() > until) {
      read(`${path.basename(file)} NOT COUNTED, the time is over`);
      continue;
    }
    const { status, signal, stdout } = started(file, false);
    if (status !== 0) read(`${path.basename(file)} with counters ended with ${String(signal ?? status)}`);
    for (const [, line] of stdout.matchAll(/^COUNTED (.*)$/gmu)) read(`${path.basename(file)} counted: ${line}`);
  }
} finally {
  writeFileSync(standIn, guarded);
  writeFileSync(guard, comparing);
}
