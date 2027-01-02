/**
 * Loaded into every Node process of an agent session (`NODE_OPTIONS=--require`), so that a test run which would load the
 * owner's computer ends before its first test, whichever script starts it (owner, 2026-12-26). A run must name at most
 * five test files, set `--test-concurrency` to 1 or 2, and be the only one on this computer; GitHub CI runs the suites.
 * A run that a test of an allowed run starts belongs to that run. One file can hold a series or start servers of its own, so a file
 * for GitHub is refused whatever the count, and the order search's own test runs here only by a test's name (2026-12-27).
 *
 * It also counts TypeScript builds: each package build is small, but twelve in a row were the full build under another
 * name (2026-12-27), so a checkout compiles at most three different projects within half an hour.
 */
"use strict";
const { existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } = require("node:fs");
const { resolve } = require("node:path");

const options = process.execArgv;
const alive = (pid: string | undefined): boolean => { try { process.kill(Number(pid), 0); return Number(pid) > 0; } catch { return false; } };
const refuse = (why: string, status: number): never => {
  process.stderr.write(`REFUSED on the owner's computer: ${why}. GitHub CI runs full builds and suites.\n`);
  process.exit(status);
};

const compiler = /^(.*?)\/node_modules\/(?:.*\/)?(?:typescript\/(?:bin|lib)|\.bin)\/tsc(?:\.js)?$/u.exec(process.argv[1] ?? "");
if (compiler !== null && !alive(process.env.BPMN_ALLOWED_TEST_RUN)) {
  const words = process.argv.slice(2);
  if (words.some((word) => word === "-b" || word === "--build")) refuse("tsc --build compiles every package below the named one", 64);
  const at = words.findIndex((word) => word === "-p" || word === "--project");
  const project = resolve(at < 0 ? "." : words[at + 1] ?? ".");
  const ledger = `${compiler[1]}/node_modules/.recent-tsc.json`;
  const now = Date.now();
  let recent: Record<string, number> = {};
  try { recent = JSON.parse(readFileSync(ledger, "utf8")); } catch { /* the first build of this checkout */ }
  recent = Object.fromEntries(Object.entries(recent).filter(([, time]) => now - time < 30 * 60_000));
  if (!(project in recent) && Object.keys(recent).length >= 3) refuse("a fourth TypeScript project of this checkout within half an hour", 64);
  writeFileSync(ledger, JSON.stringify({ ...recent, [project]: now }));
}

if (options.includes("--test") && !alive(process.env.BPMN_ALLOWED_TEST_RUN)) {
  const files = process.argv.slice(1).filter((word) => !word.startsWith("-"));
  const at = options.findIndex((word) => word.startsWith("--test-concurrency"));
  const concurrency = at < 0 ? NaN : Number(options[at].split("=")[1] ?? options[at + 1]);
  if (files.length === 0) refuse("a test run that names no file runs every test it finds", 64);
  if (files.length > 5) refuse(`${files.length} test files, more than 5`, 64);
  if (files.some((file) => /[*?{]/u.test(file) || !/\.[cm]?[jt]s$/u.test(file))) refuse("test files must be named literally", 64);
  if (!(concurrency >= 1 && concurrency <= 2)) refuse("--test-concurrency must be 1 or 2", 64);
  const paths = files.map((file) => resolve(file));
  const hosted = paths.find((path) => /\.(?:capacity|hosted|integration|invariance|temporal)-test\.ts$|\/showcase\/[^/]+\/(?:test|e2e)\/|\/test\/postgresql\//u.test(path));
  if (hosted !== undefined) refuse(`${hosted} runs a series or servers`, 64);
  if (paths.some((path) => path.endsWith("/schedule-oracle.test.ts")) && !options.some((word) => word.startsWith("--test-name-pattern"))) {
    refuse("schedule-oracle.test.ts searches a series of models; name one test with --test-name-pattern", 64);
  }

  const gone = paths.find((path) => !existsSync(path));
  if (gone !== undefined) refuse(`${gone} does not exist; node --test would leave it out and end green`, 64);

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
