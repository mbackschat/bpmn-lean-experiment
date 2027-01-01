// What a model check's process does that still lives after 5 s: its threads, what they wait in, and the processor time between two looks.
// usage: memory-end.mjs <heap MB> <gateways> <services at once> <seconds>
import childProcess from "node:child_process";
import { existsSync, readFileSync, readdirSync } from "node:fs";
import { syncBuiltinESMExports } from "node:module";

const fork = childProcess.fork;
const lives = new Map();
const looks = [];
const count = (map, key) => map.set(key, (map.get(key) ?? 0) + 1);
const read = (path) => { try { return readFileSync(path, "utf8").trim(); } catch (error) { return error.code; } };
function threads(pid) {
  if (!existsSync(`/proc/${pid}/task`)) return "no process";
  return readdirSync(`/proc/${pid}/task`).map((task) => {
    const at = `/proc/${pid}/task/${task}`;
    const stat = read(`${at}/stat`).replace(/^.*\) /u, "").split(" ");
    return `${read(`${at}/comm`)} ${stat[0]} ${read(`${at}/wchan`)} cpu=${Number(stat[11]) + Number(stat[12])}`;
  });
}
childProcess.fork = (...given) => {
  const began = performance.now();
  const child = fork(...given);
  let told = "";
  let exited = null;
  child.stderr?.on("data", (text) => { told += text.toString(); });
  child.on("exit", (code, signal) => { exited = { afterMs: Math.round(performance.now() - began), code, signal }; });
  const first = setTimeout(() => {
    if (looks.length >= 10) return;
    const look = { at5s: threads(child.pid), exited, written: told.length, lastWords: told.slice(-300) };
    looks.push(look);
    setTimeout(() => { look.at9s = threads(child.pid); look.exitedBy9s = exited; }, 4_000);
  }, 5_000);
  child.on("close", (code, signal) => {
    clearTimeout(first);
    const s = (performance.now() - began) / 1_000;
    count(lives, `${s < 0.5 ? "0 to 0.5" : s < 1 ? "0.5 to 1" : s < 2 ? "1 to 2" : s < 5 ? "2 to 5" : s < 9 ? "5 to 9" : "9 or more"} s, ${signal ?? code}`);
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
const slowLanes = new Map();
await Promise.all(Array.from({ length: atOnce }, async (_, lane) => {
  while (performance.now() < until) {
    const verdict = await new AdmissionService({ ...admissionLimits, heapMb }).admit(program, 60_000, () => undefined);
    const key = "unfinished" in verdict ? verdict.unfinished.constructor.name : "a verdict";
    count(answers, key);
    if (key === "AdmissionTookTooLong") count(slowLanes, lane);
  }
}));
console.log(`READING heap ${heapMb} MB, ${gateways} gateways, ${atOnce} at once: ${JSON.stringify([...answers])}`);
console.log(`READING lives ${JSON.stringify([...lives].sort())}`);
console.log(`READING slow ones by lane ${JSON.stringify([...slowLanes].sort((a, b) => a[0] - b[0]))}`);
for (const look of looks) console.log(`READING look ${JSON.stringify(look)}`);
process.exit(0);
