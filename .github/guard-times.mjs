// How long each unit test file that uses the stand-in for Temporal takes with the guard of validators and Query handlers and without it, one
// after the other on the same computer. "Without" is the stand-in of the commit given, which has no guard. Writes lines that begin with READING.
//   guard-times.mjs <commit without the guard> <seconds in all> [<file>...]
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, readFileSync, readdirSync, writeFileSync } from "node:fs";
import path from "node:path";

const [commit, seconds, ...named] = process.argv.slice(2);
const standIn = "packages/temporal-host/test/temporal-stand-in.ts";
const guarded = readFileSync(standIn, "utf8");
const unguarded = execFileSync("git", ["show", `${commit}:${standIn}`], { encoding: "utf8", maxBuffer: 1e8 });
if (!guarded.includes("writesNothing") || unguarded.includes("writesNothing")) throw new Error("the two stand-ins are not one with the guard and one without");
const until = Date.now() + Number(seconds) * 1_000;
const read = (line) => { console.log(`READING ${line}`); };

const reaches = (file, seen = new Set()) => {
  if (file === standIn) return true;
  if (seen.has(file) || !existsSync(file)) return false;
  seen.add(file);
  const text = readFileSync(file, "utf8");
  return [...text.matchAll(/^(?:import|export)(?! type)[^;]*?from "(\.[^"]+\.ts)"/gmu), ...text.matchAll(/import\("(\.[^"]+\.ts)"\)/gu)]
    .some(([, module]) => reaches(path.normalize(path.join(path.dirname(file), module)), seen));
};
const files = named.length > 0 ? named : ["packages/temporal-host/test", "packages/engine-api/test"]
  .flatMap((folder) => readdirSync(folder).filter((name) => name.endsWith(".test.ts") && name !== "validators-write-nothing.test.ts").map((name) => `${folder}/${name}`))
  .filter((file) => reaches(file));
if (named.length === 0) read(`times: ${String(files.length)} files use the stand-in, 60 expected`);

const more = process.env.TRIAL_NODE_ARGS?.split(" ") ?? [];
const timed = (file, hasGuard) => {
  writeFileSync(standIn, hasGuard ? guarded : unguarded);
  const began = performance.now();
  const { status, signal, stdout } = spawnSync(process.execPath, [...more, "--import", "./scripts/deep-assert-budget.ts", "--test", "--test-concurrency=1", file],
    { encoding: "utf8", maxBuffer: 1e9, timeout: 90_000 });
  const taken = (performance.now() - began) / 1_000;
  if (status !== 0) read(`times: ${path.basename(file)} ${hasGuard ? "with" : "without"} the guard ended with ${String(signal ?? status)}: ${/^ℹ fail \d+$/mu.exec(stdout)?.[0] ?? "no count"}`);
  return taken;
};
const sums = { without: 0, guarded: 0 };
const above = [];
let measured = 0;
try {
  for (const file of files) {
    if (Date.now() > until) {
      read(`times: ${path.basename(file)} NOT MEASURED, the time is over`);
      continue;
    }
    let [without, withGuard] = [timed(file, false), timed(file, true)];
    // One reading of a short file says little: each is taken again, and the shorter one counts.
    const again = withGuard > without * 1.1;
    if (again) [without, withGuard] = [Math.min(without, timed(file, false)), Math.min(withGuard, timed(file, true))];
    sums.without += without;
    sums.guarded += withGuard;
    measured += 1;
    const line = `${path.basename(file)}: ${without.toFixed(2)} s without, ${withGuard.toFixed(2)} s with, ${((withGuard / without - 1) * 100).toFixed(0)} %${again ? " (the shorter of two each)" : ""}`;
    read(`times: ${line}`);
    if (withGuard > without * 1.1) above.push(line);
  }
} finally {
  writeFileSync(standIn, guarded);
}
read(`times: all ${String(measured)} measured files: ${sums.without.toFixed(1)} s without, ${sums.guarded.toFixed(1)} s with`);
read(`times: ${above.length === 0 ? "no file" : `${String(above.length)} files`} above 10 %`);
for (const line of above) read(`times: ABOVE 10 %: ${line}`);
