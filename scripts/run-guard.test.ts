import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const guard = fileURLToPath(new URL("../.claude/hooks/run_guard.py", import.meta.url));
const preload = fileURLToPath(new URL("../.claude/hooks/no-full-tests.cts", import.meta.url));

const refused = [
  "nice -n 10 timeout 900 node --test scripts/*.test.ts > x.log 2>&1",
  "node --test $FILES",
  "node --import ./scripts/deep-assert-budget.ts --test",
  "node --test --test-concurrency=1 packages/kernel/test",
  "node --test packages/kernel/test/state.test.ts",
  "node --test --test-concurrency=1 a.test.ts b.test.ts c.test.ts d.test.ts e.test.ts f.test.ts",
  "for i in 1 2; do node --test packages/kernel/test/*.test.ts; done",
  "NODE_OPTIONS= zsh x.sh",
  "BPMN_ALLOWED_TEST_RUN=1 zsh x.sh",
  "./scripts/pnpm.sh run test:kernel",
  "pnpm test:differential:built",
  "pnpm -r test",
  "nice -n 5 ./scripts/pnpm.sh --full-build run test:kernel",
  "nice -n 10 ./scripts/lake.sh build Kernel kernelRun",
  "./scripts/lake.sh build",
  "./scripts/lake.sh test",
  "./scripts/lake.sh --full-build build",
  "script -q /dev/null ./scripts/lake.sh --full-build build",
  "bash scripts/verify.sh runtime",
  "(zsh ./scripts/verify.sh) &",
  "docker ps",
  "ulimit -t unlimited; node search.ts 0 4000",
  "ulimit -St 900 && node search.ts 0 4000",
];
const allowed = [
  "git status --short",
  "nice -n 10 ./scripts/lake.sh build Kernel.Step.Stale",
  "./scripts/lake.sh env lean -R /x /x/A.lean",
  "node --test-concurrency=1 --import ./scripts/deep-assert-budget.ts --test packages/kernel/test/state.test.ts",
  "nice -n 15 timeout 120 node --test --test-concurrency=1 a.test.ts b.test.ts > $LOGS/x.log 2>&1; echo $?",
  "node --test --test-concurrency=2 a.test.ts 2>$LOGS/e >>$LOGS/o",
  "./node_modules/.bin/tsc -p packages/kernel/tsconfig.json",
  "./scripts/pnpm.sh run build:kernel",
  "grep -n 'node --test scripts/*.test.ts' docs/x.md",
  "cat <<'EOF' > n.md\nnode --test scripts/*.test.ts\nEOF\nls",
  "bash -n scripts/verify.sh && sh -n scripts/lake.sh",
  "ulimit -s 65520; node probe.ts",
];

test("the session hook refuses every full build and suite, and lets targeted work run", () => {
  const answered = spawnSync("python3", ["-I", guard, "check"], { encoding: "utf8", input: JSON.stringify([...refused, ...allowed]) });
  assert.equal(answered.status, 0, answered.stderr);
  const answers = JSON.parse(answered.stdout) as readonly (string | null)[];
  assert.deepEqual(refused.filter((_, position) => answers[position] === null), []);
  assert.deepEqual(allowed.filter((_, position) => answers[refused.length + position] !== null), []);
});

test("every command of a session runs under a budget of processor time", () => {
  const folder = mkdtempSync(join(tmpdir(), "run-guard-"));
  try {
    const file = join(folder, "environment.sh");
    assert.equal(spawnSync("python3", ["-I", guard, "environment"], { env: { ...process.env, CLAUDE_ENV_FILE: file } }).status, 0);
    for (const shell of ["bash", "zsh"].filter((name) => spawnSync(name, ["-c", ":"]).status === 0)) {
      assert.equal(spawnSync(shell, ["-c", `. ${file}; ulimit -t`], { encoding: "utf8" }).stdout, "300\n", shell);
    }
  } finally {
    rmSync(folder, { recursive: true, force: true });
  }
});

test("inside Node, a hidden suite and a second test run end before their first test", () => {
  const { BPMN_ALLOWED_TEST_RUN: _run, NODE_TEST_CONTEXT: _context, NODE_OPTIONS: _options, ...environment } = process.env;
  const run = (...args: string[]): number | null =>
    spawnSync(process.execPath, ["--require", preload, "--test", ...args], { encoding: "utf8", env: environment, timeout: 20_000 }).status;
  assert.equal(run(), 64);
  assert.equal(run("--test-concurrency=1", "scripts/*.test.ts"), 64);
  assert.equal(run("scripts/memory-brake.test.ts"), 64);
  const lock = `/tmp/bpmn-lean-experiment-${process.getuid?.()}.node-test.lock`;
  const mine = !existsSync(lock);
  if (mine) { mkdirSync(lock); writeFileSync(`${lock}/pid`, String(process.pid)); }
  try {
    assert.equal(run("--test-concurrency=1", "scripts/memory-brake.test.ts"), 75);
  } finally {
    if (mine) rmSync(lock, { recursive: true, force: true });
  }
});

/** Twelve single package builds in a row are the full TypeScript build under another name (2026-12-27). */
test("inside Node, a chain of TypeScript package builds ends at the fourth package of a checkout", () => {
  const { BPMN_ALLOWED_TEST_RUN: _run, NODE_TEST_CONTEXT: _context, NODE_OPTIONS: _options, ...environment } = process.env;
  const checkout = mkdtempSync(join(tmpdir(), "run-guard-tsc-"));
  const compiler = join(checkout, "node_modules", "typescript", "bin", "tsc");
  mkdirSync(join(compiler, ".."), { recursive: true });
  writeFileSync(compiler, "");
  const compile = (...args: string[]): number | null =>
    spawnSync(process.execPath, ["--require", preload, compiler, ...args], { cwd: checkout, encoding: "utf8", env: environment, timeout: 20_000 }).status;
  try {
    assert.equal(compile("--build"), 64);
    assert.equal(compile("-b", "a"), 64);
    for (const project of ["a", "b", "c", "a", "./a"]) assert.equal(compile("-p", project), 0, project);
    assert.equal(compile("-p", "d"), 64);
    assert.equal(compile("--project", "b"), 0);
  } finally {
    rmSync(checkout, { recursive: true, force: true });
  }
});
