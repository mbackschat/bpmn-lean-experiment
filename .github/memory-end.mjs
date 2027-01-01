// The real admission service with a heap its work cannot do with, thousands of times: what it answers, and how often V8 failed a check of its own.
// usage: memory-end.mjs <heap MB> <gateways> <services at once> <seconds>
import childProcess from "node:child_process";
import { syncBuiltinESMExports } from "node:module";

const fork = childProcess.fork;
const ends = { processes: 0, v8Checks: 0, v8ChecksAlone: 0 };
childProcess.fork = (...given) => {
  const child = fork(...given);
  let told = "";
  child.stderr?.on("data", (text) => { told += text.toString(); });
  child.on("close", () => {
    ends.processes += 1;
    if (!told.includes("# Fatal error in")) return;
    ends.v8Checks += 1;
    if (!told.includes("JavaScript heap out of memory")) ends.v8ChecksAlone += 1;
  });
  return child;
};
syncBuiltinESMExports();
const { AdmissionService, admissionLimits } = await import("../packages/temporal-host/dist/admission-service.js");
const { meshed } = await import("../packages/temporal-host/test/fixtures/programs.ts");

const [heapMb, gateways, atOnce, seconds] = process.argv.slice(2).map(Number);
const program = await meshed(gateways, "Extreme");
const until = performance.now() + seconds * 1_000;
const answers = new Map();
await Promise.all(Array.from({ length: atOnce }, async () => {
  while (performance.now() < until) {
    const verdict = await new AdmissionService({ ...admissionLimits, heapMb }).admit(program, 60_000, () => undefined);
    const key = "unfinished" in verdict ? `${verdict.unfinished.constructor.name}: ${String(verdict.unfinished.cause).slice(0, 150)}` : "a verdict";
    answers.set(key, (answers.get(key) ?? 0) + 1);
  }
}));
console.log(`READING heap ${heapMb} MB, ${atOnce} at once: ${JSON.stringify(ends)}`);
for (const [key, count] of [...answers].sort((a, b) => b[1] - a[1])) console.log(`READING ${count} x ${key}`);
process.exit(0);
