// One part of a trial, and the last lines of a job. Neither ever fails: what ran, what was expected and what failed stands in lines that
// begin with READING.
//   part <name> <seconds> <Node tests at least> <browser tests at least> <command>
//   end <name of a part>...
// With EXPECTS_RESULT=1 a part has measured something only if it wrote lines that begin with RESULT and none of them says NOT WHOLE or FAILED; `end`
// repeats at the end of the job what is missing.
import { spawn } from "node:child_process";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";

const read = (line) => { console.log(`READING ${line}`); };
const ended = path.join(process.env.RUNNER_TEMP, "trial-parts");
const fileOf = (name) => path.join(ended, encodeURIComponent(name));

async function part(name, seconds, leastNode, leastBrowser, command) {
  let text = "";
  const began = Date.now();
  // A process group of its own, so that the end reaches everything the command started.
  const child = spawn("bash", ["-o", "pipefail", "-c", command], { detached: true, stdio: ["ignore", "pipe", "pipe"] });
  const signal = (which) => { try { process.kill(-child.pid, which); } catch { /* The group has ended by itself. */ } };
  for (const [from, to] of [[child.stdout, process.stdout], [child.stderr, process.stderr]]) {
    from.setEncoding("utf8");
    from.on("data", (written) => { text += written; to.write(written); });
  }
  let isCut = false;
  let killing;
  const limit = setTimeout(() => {
    isCut = true;
    signal("SIGTERM");
    killing = setTimeout(() => { signal("SIGKILL"); }, 20_000);
  }, seconds * 1_000);
  const exit = await new Promise((resolve) => {
    child.once("error", ({ message }) => { resolve(message); });
    child.once("exit", (status, by) => {
      const told = by ?? String(status);
      child.once("close", () => { resolve(told); });
      setTimeout(() => { resolve(told); }, 3_000);
    });
  });
  clearTimeout(limit);
  clearTimeout(killing);
  signal("SIGKILL");

  const lines = text.replaceAll(/\u001b\[[0-9;]*[A-Za-z]/gu, "").split(/\r?\n|\r/u);
  const sum = (pattern) => lines.reduce((all, line) => all + Number(pattern.exec(line)?.[1] ?? 0), 0);
  const node = (what) => sum(new RegExp(`^ℹ ${what} (\\d+)$`, "u"));
  const browser = (what) => sum(new RegExp(`^\\s+(\\d+) ${what}(?: \\(|$)`, "u"));
  const [tests, failed, cancelled, skipped] = ["tests", "fail", "cancelled", "skipped"].map(node);
  const [passedThere, failedThere, flaky, skippedThere, unrun] = ["passed", "failed", "flaky", "skipped", "did not run"].map(browser);
  const ran = passedThere + failedThere + flaky;
  const results = lines.filter((line) => line.startsWith("RESULT "));
  const faults = [
    ...(isCut ? [`CUT OFF after ${String(seconds)} s`] : []),
    ...(exit !== "0" || failed + cancelled + failedThere + unrun > 0 ? ["FAILED"] : []),
    ...(process.env.EXPECTS_RESULT === "1" && (results.length === 0 || results.some((line) => /^RESULT [^{[]*: (?:NOT WHOLE|FAILED)/u.test(line))) ? [`NOT MEASURED (${results.length === 0 ? "no line with RESULT" : "a result that is not whole"})`] : []),
    ...(flaky > 0 ? ["FLAKY"] : []),
    ...(tests < leastNode || ran < leastBrowser ? ["FEWER TESTS THAN EXPECTED"] : []),
  ];
  const counts = [
    ...(leastNode + tests > 0 ? [`Node tests: ${String(tests)} ran, at least ${String(leastNode)} expected, ${String(failed)} failed, ${String(cancelled)} cancelled, ${String(skipped)} skipped`] : []),
    ...(leastBrowser + ran > 0 ? [`browser tests: ${String(ran)} ran, at least ${String(leastBrowser)} expected, ${String(failedThere)} failed, ${String(flaky)} flaky, ${String(skippedThere)} skipped, ${String(unrun)} did not run`] : []),
  ];
  read(`${name}: ${faults.length === 0 ? "GREEN" : faults.join(", ")}; exit ${exit} after ${String(Math.round((Date.now() - began) / 1_000))} of ${String(seconds)} s; ${counts.length === 0 ? process.env.EXPECTS_RESULT === "1" ? `${String(results.length)} lines with RESULT` : "no tests expected, only the exit counts" : counts.join("; ")}`);
  const shown = new Set();
  const show = (from, length) => {
    for (const [offset, line] of lines.slice(from, from + length).entries()) {
      if (line.trim() !== "" && !shown.has(from + offset)) read(`  ${line.trim().slice(0, 300)}`);
      shown.add(from + offset);
    }
  };
  // A green part of script tests writes such lines too, about the commands it only tries.
  for (const [index, line] of faults.length === 0 ? [] : lines.entries()) {
    if (/error TS\d+:|RUN_EVERY_FAILED|PostgreSQL suite .* (?:failed|timed)/u.test(line)) show(index, 1);
    // Node names each failed test a second time, behind its place in the file and with its error; Playwright numbers them.
    if (/^\s*test at /u.test(line) || /^\s+\d+\) \[/u.test(line)) show(index, 18);
  }
  if (faults.length > 0 && shown.size === 0) show(Math.max(0, lines.length - 60), 60);
  for (const line of lines) if (/^(?:ℹ )?READING /u.test(line)) console.log(line);
  mkdirSync(ended, { recursive: true });
  writeFileSync(fileOf(name), faults.join(", "));
}

const [what, ...rest] = process.argv.slice(2);
if (what === "part" && rest.length === 5) await part(rest[0], Number(rest[1]), Number(rest[2]), Number(rest[3]), rest[4]);
else if (what === "end") for (const name of rest) {
  const said = existsSync(fileOf(name)) ? readFileSync(fileOf(name), "utf8") : "NOT MEASURED, DID NOT RUN";
  if (said !== "") read(`${name}: ${said}`);
}
else throw new Error("usage: see the head of this file");
