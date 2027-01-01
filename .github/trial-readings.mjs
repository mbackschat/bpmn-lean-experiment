// Tells what a job of this trial ran and what failed, one line each, beginning with READING. It never fails itself.
import { readFileSync } from "node:fs";

const read = (line) => { console.log(`READING ${line}`); };
let text = "";
try { text = readFileSync(process.argv[2], "utf8"); } catch { read("no log was written: nothing ran"); }
const lines = text.replaceAll(/\u001b\[[0-9;]*m/gu, "").split("\n");
const parts = [];
for (const line of lines) {
  if (line.startsWith("::step ")) parts.push({ name: line.slice(7), lines: [] });
  else parts.at(-1)?.lines.push(line);
}
for (const { name, lines: own } of parts) {
  const sum = (pattern) => own.reduce((all, line) => all + Number(pattern.exec(line)?.[1] ?? 0), 0);
  const [tests, passed, failed, skipped, cancelled] = ["tests", "pass", "fail", "skipped", "cancelled"].map((what) => sum(new RegExp(`^ℹ ${what} (\\d+)$`, "u")));
  const browser = ["passed", "failed", "flaky", "skipped", "did not run"].map((what) => [what, sum(new RegExp(`^\\s+(\\d+) ${what}\\b`, "u"))]).filter(([, count]) => count > 0);
  const types = own.filter((line) => /error TS\d+:/u.test(line));
  read(`${name}: ${tests === 0 ? "no test of Node ran" : `${tests} tests, ${passed} passed, ${failed} failed, ${skipped} skipped, ${cancelled} cancelled`}${browser.length === 0 ? "" : `; browser: ${browser.map(([what, count]) => `${count} ${what}`).join(", ")}`}; ${types.length} type errors`);
  for (const line of types.slice(0, 40)) read(`  type: ${line.trim().slice(0, 400)}`);
  for (const [index, line] of own.entries()) {
    if (/RUN_EVERY_FAILED|ELIFECYCLE|ERR_PNPM|PostgreSQL suite .* (?:failed|timed)/u.test(line)) read(`  command: ${line.trim().slice(0, 300)}`);
    // Node names each failed test a second time, behind its place in the file and with its error.
    if (/^\s*test at /u.test(line) || /^\s+\d+\) \[/u.test(line)) {
      read(`  failed: ${line.trim().slice(0, 300)}`);
      for (const further of own.slice(index + 1, index + 16)) {
        if (/^\s*test at /u.test(further)) break;
        if (further.trim() !== "" && !/^\s*at /u.test(further)) read(`    ${further.trim().slice(0, 300)}`);
      }
    }
  }
}
if (parts.length === 0) read("no step of this job ran anything");
