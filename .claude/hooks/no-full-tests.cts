/**
 * Loaded into every Node process of an agent session (`NODE_OPTIONS=--require`), so that a test run which would load the
 * owner's computer ends before its first test, whichever script starts it (owner, 2026-12-26). A run must name at most
 * five test files, set `--test-concurrency` to 1 or 2, and be the only one on this computer; GitHub CI runs the suites.
 * A run that a test of an allowed run starts belongs to that run.
 */
"use strict";
const { mkdirSync, readFileSync, rmSync, writeFileSync } = require("node:fs");

const options = process.execArgv;
const alive = (pid: string | undefined): boolean => { try { process.kill(Number(pid), 0); return Number(pid) > 0; } catch { return false; } };
if (options.includes("--test") && !alive(process.env.BPMN_ALLOWED_TEST_RUN)) {
  const files = process.argv.slice(1).filter((word) => !word.startsWith("-"));
  const at = options.findIndex((word) => word.startsWith("--test-concurrency"));
  const concurrency = at < 0 ? NaN : Number(options[at].split("=")[1] ?? options[at + 1]);
  const refuse = (why: string, status: number): never => {
    process.stderr.write(`REFUSED on the owner's computer: ${why}. GitHub CI runs the suites.\n`);
    process.exit(status);
  };
  if (files.length === 0) refuse("a test run that names no file runs every test it finds", 64);
  if (files.length > 5) refuse(`${files.length} test files, more than 5`, 64);
  if (files.some((file) => /[*?{]/u.test(file) || !/\.[cm]?[jt]s$/u.test(file))) refuse("test files must be named literally", 64);
  if (!(concurrency >= 1 && concurrency <= 2)) refuse("--test-concurrency must be 1 or 2", 64);

  const lock = `/tmp/bpmn-lean-experiment-${process.getuid()}.node-test.lock`;
  const take = () => { mkdirSync(lock); writeFileSync(`${lock}/pid`, String(process.pid)); };
  const holder = () => {
    try { const pid = Number(readFileSync(`${lock}/pid`, "utf8")); process.kill(pid, 0); return pid; } catch { return null; }
  };
  try { take(); } catch {
    const pid = holder();
    if (pid !== null) refuse(`another test run is active (process ${pid}); wait for it`, 75);
    rmSync(lock, { recursive: true, force: true });
    take();
  }
  process.env.BPMN_ALLOWED_TEST_RUN = String(process.pid);
  process.on("exit", () => { if (holder() === process.pid) rmSync(lock, { recursive: true, force: true }); });
}
