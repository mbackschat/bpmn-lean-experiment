// How a helper process ends whose work needs more than its heap: every ending is counted by exit code, signal, what the code makes of it and V8's own words.
// usage: memory-end.mjs <heap MB> <gateways> <processes at once> <seconds>
import { HelperProcess } from "../packages/temporal-host/dist/helper-process.js";
import { meshed } from "../packages/temporal-host/test/fixtures/programs.ts";

const [heapMb, gateways, atOnce, seconds] = process.argv.slice(2).map(Number);
const program = JSON.stringify(await meshed(gateways, "Extreme"));
const entry = new URL("../packages/temporal-host/dist/admission-process.js", import.meta.url);
const until = performance.now() + seconds * 1_000;
const endings = new Map();
const examples = new Map();

function once() {
  return new Promise((resolve) => {
    const helper = new HelperProcess(entry, heapMb, ["--stack-size=3904"]);
    let told = "";
    let reply = "none";
    helper.child.stderr.on("data", (text) => { told += text.toString(); });
    helper.child.on("message", (message) => {
      reply = "fault" in message ? `fault ${message.fault.name}: ${message.fault.message}` : "answer";
      helper.kill();
    });
    const timer = setTimeout(() => { reply = "over the time"; helper.kill(); }, 30_000);
    helper.child.on("close", (code, signal) => {
      clearTimeout(timer);
      const words = told.split("\n").filter((line) => /fatal|out of memory|error|check failed/iu.test(line)).map((line) => line.replaceAll(/0x[0-9a-f]+|\d+(?=:)/gu, "N").slice(0, 200)).join(" | ");
      resolve({ key: `reply ${reply}; code ${code}; signal ${signal}; taken as ${helper.endBy(signal)}; words: ${words}`, told });
    });
    helper.child.send({ program, limitMs: 20_000 }, () => undefined);
  });
}

await Promise.all(Array.from({ length: atOnce }, async () => {
  while (performance.now() < until) {
    const { key, told } = await once();
    endings.set(key, (endings.get(key) ?? 0) + 1);
    if (!examples.has(key)) examples.set(key, told);
  }
}));
const all = [...endings.values()].reduce((sum, count) => sum + count, 0);
console.log(`READING heap ${heapMb} MB, ${gateways} gateways, ${atOnce} at once: ${all} processes ended, in ${endings.size} ways`);
for (const [key, count] of [...endings].sort((a, b) => b[1] - a[1])) console.log(`READING ${count} x ${key}`);
for (const [key, told] of [...examples].slice(0, 8)) console.log(`EXAMPLE ${key}\n${told.slice(0, 3_000)}\nEND OF EXAMPLE`);
