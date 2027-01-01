// How a model check whose process runs out of memory is told, how long its process lives, and the time from V8's last words to the verdict.
// usage: memory-end.mjs <heap MB> <gateways> <services at once> <seconds> <mark for each line>
import { AsyncLocalStorage } from "node:async_hooks";
import childProcess from "node:child_process";
import { readFileSync } from "node:fs";
import { syncBuiltinESMExports } from "node:module";

const [heapMb, gateways, atOnce, seconds] = process.argv.slice(2, 6).map(Number);
const mark = process.argv[6] ?? "";
const say = (text) => { console.log(`READING ${mark} heap ${heapMb} MB, ${gateways} gateways, ${atOnce} at once: ${text}`); };
const read = (path) => { try { return readFileSync(path, "utf8").trim(); } catch (error) { return error.code; } };
const count = (map, key) => map.set(key, (map.get(key) ?? 0) + 1);
const listed = (map) => JSON.stringify([...map].sort((a, b) => b[1] - a[1]));

const memoryWords = "JavaScript heap out of memory";
const anyWords = /^(?:# Fatal |FATAL ERROR: )/mu;
/** Of the admission under way in a lane: when its newest process first wrote V8's last words, and how many processes it had. */
const admission = new AsyncLocalStorage();
const lives = new Map();
const words = new Map();
let unassigned = 0;
const fork = childProcess.fork;
childProcess.fork = (...given) => {
  const began = performance.now();
  const child = fork(...given);
  const mine = admission.getStore();
  if (mine === undefined) unassigned += 1;
  else Object.assign(mine, { wordsAt: null, processes: mine.processes + 1 });
  let told = "";
  // Heard before the service hears it, whose listener comes later.
  child.stderr?.on("data", (text) => {
    told += text.toString();
    if (mine !== undefined && mine.wordsAt === null && anyWords.test(told)) mine.wordsAt = performance.now();
  });
  child.on("close", (code, signal) => {
    const s = (performance.now() - began) / 1_000;
    count(lives, `${s < 0.5 ? "0 to 0.5" : s < 1 ? "0.5 to 1" : s < 2 ? "1 to 2" : s < 5 ? "2 to 5" : s < 9 ? "5 to 9" : "9 or more"} s, ${signal ?? code}`);
    count(words, told.includes(memoryWords) ? told.includes("# Fatal error in") ? "memory beside a failed check" : "memory" : told.includes("# Fatal error in") ? "a failed check alone" : anyWords.test(told) ? "other last words" : "no last words");
  });
  return child;
};
syncBuiltinESMExports();
const { AdmissionService, admissionLimits } = await import("../packages/temporal-host/dist/admission-service.js");
const { meshed } = await import("../packages/temporal-host/test/fixtures/programs.ts");

say(`core_pattern ${JSON.stringify(read("/proc/sys/kernel/core_pattern"))}`);
const program = await meshed(gateways, "Extreme");
const until = performance.now() + seconds * 1_000;
const answers = new Map();
const reports = new Map();
const processes = new Map();
const waits = [];
await Promise.all(Array.from({ length: atOnce }, async () => {
  while (performance.now() < until) {
    const mine = { wordsAt: null, processes: 0 };
    const verdict = await admission.run(mine, () => new AdmissionService({ ...admissionLimits, heapMb }).admit(program, 60_000, (error) => { count(reports, error.constructor.name); }));
    count(answers, "unfinished" in verdict ? verdict.unfinished.constructor.name : "a verdict");
    count(processes, mine.processes);
    if (mine.wordsAt !== null) waits.push(performance.now() - mine.wordsAt);
  }
}));
waits.sort((a, b) => a - b);
const at = (share) => waits.length === 0 ? "none" : `${waits[Math.min(waits.length - 1, Math.floor(share * waits.length))].toFixed(1)} ms`;
say(`answers ${listed(answers)}`);
say(`reports ${listed(reports)}`);
say(`lives ${listed(lives)}`);
say(`last words ${listed(words)}`);
say(`processes for one admission ${listed(processes)}, not assigned to one ${unassigned}`);
say(`from V8's last words to the verdict, ${waits.length} times: median ${at(0.5)}, 99 of 100 ${at(0.99)}, largest ${at(1)}`);
say(`TookTooLong ${answers.get("AdmissionTookTooLong") ?? 0}, ProcessFailed ${answers.get("AdmissionProcessFailed") ?? 0}, expected 0 and 0 where no RED IS WANTED`);
process.exit(0);
