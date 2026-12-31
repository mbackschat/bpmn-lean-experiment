import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync } from "node:fs";
import { mkdir, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const lakeWrapperPath = fileURLToPath(new URL("./lake.sh", import.meta.url));
const pnpmWrapperPath = fileURLToPath(new URL("./pnpm.sh", import.meta.url));

/**
 * A scratch `PATH` whose `id` names a lock no real build holds and whose `lake` echoes its arguments. The wrapper's lock
 * is the directory `/tmp/bpmn-lean-experiment-$(id -u).lake-build.lock`, so faking `id` keeps a test off the real one.
 */
async function fakeToolchain() {
  const fakeBin = await mkdtemp(path.join(tmpdir(), "bpmn-lean-full-gate-"));
  const lockOwner = path.basename(fakeBin);
  const lockPath = `/tmp/bpmn-lean-experiment-${lockOwner}.lake-build.lock`;
  await writeFile(path.join(fakeBin, "id"), `#!/bin/sh\nprintf '%s\\n' '${lockOwner}'\n`, { mode: 0o755 });
  await writeFile(path.join(fakeBin, "lake"), `#!/bin/sh
case "$*" in *--no-build*) printf '%s\\n' "$*" >> '${fakeBin}/asked'; exit "\${FAKE_NO_BUILD_STATUS:-0}" ;; esac
printf '%s\\n' "$*"
`, { mode: 0o755 });
  const { GITHUB_ACTIONS: _hosted, ...ambient } = process.env;
  return { fakeBin, lockPath, local: { ...ambient, PATH: `${fakeBin}:${process.env.PATH ?? ""}` } };
}

/**
 * The owner's computer must stay usable at any time (2026-12-26), so a full Lean build runs only on GitHub's hosted
 * runners. Classification is fail-closed: up to three named modules are targeted, and every other spelling is full. The
 * owner's option is the only way round it, and it needs a terminal, which no agent has. The pass-through stays silent because retained memory receipts hash the build
 * output.
 */
test("the Lean wrapper refuses every full build off GitHub's runners without the owner's option", async () => {
  const { fakeBin, lockPath, local } = await fakeToolchain();
  const run = (args: ReadonlyArray<string>) => spawnSync(lakeWrapperPath, args, { encoding: "utf8", timeout: 10_000, env: local });
  const full = [
    ["build"], ["build", "-v"], ["test"], ["exe", "kernelRun"], ["build", "Kernel"], ["build", "kernelRun"],
    ["build", "Kernel.Step", "kernelRun"], ["build", "@bpmn-lean-experiment"], ["build", "Kernel:olean"],
    ["build", "Kernel.Step", ":default"], ["build", "Kernel.A", "Kernel.B", "Kernel.C", "Kernel.D"],
    ["build", "-R", "Kernel.Step"], ["env", "lake", "build", "Kernel.Step"],
  ];
  try {
    for (const args of full) {
      const refused = run(args);
      assert.equal(refused.status, 64, `${args.join(" ")}: ${refused.stdout}${refused.stderr}`);
      assert.equal(refused.stdout, "", `${args.join(" ")} reached Lake`);
      assert.match(refused.stderr, /LEAN_BUILD_REFUSED .*GitHub CI/u);
      const hidden = run(["--full-build", ...args]);
      assert.equal(hidden.status, 64, `--full-build ${args.join(" ")} passed without a terminal`);
      assert.equal(hidden.stdout, "", `--full-build ${args.join(" ")} reached Lake`);
    }
    for (const args of [["build", "Kernel.Step"], ["build", "Kernel.Step", "+Kernel.State:olean"], ["--version"]]) {
      const allowed = run(args);
      assert.equal(allowed.status, 0, `${args.join(" ")}: ${allowed.stderr}`);
      assert.equal(allowed.stdout, `${args.join(" ")}\n`);
      assert.equal(allowed.stderr, "", "a permitted invocation must add no output");
    }
  } finally {
    await rm(lockPath, { recursive: true, force: true });
    await rm(fakeBin, { recursive: true, force: true });
  }
});

/**
 * A name says nothing about the work: on 2026-12-27 builds of one to three named modules compiled up to 191 of about
 * 450, every stale module below the named ones. So everything a named module imports must be current, which Lake answers
 * without building.
 */
test("the Lean wrapper compiles the named modules only, never a stale module below them", async () => {
  const { fakeBin, lockPath, local } = await fakeToolchain();
  const run = (status: number, ...modules: string[]) => spawnSync(lakeWrapperPath, ["build", ...modules], {
    cwd: fakeBin, encoding: "utf8", timeout: 10_000, env: { ...local, FAKE_NO_BUILD_STATUS: String(status) },
  });
  const asked = async () => {
    const text = existsSync(path.join(fakeBin, "asked")) ? await readFile(path.join(fakeBin, "asked"), "utf8") : "";
    await rm(path.join(fakeBin, "asked"), { force: true });
    return text;
  };
  try {
    await mkdir(path.join(fakeBin, "Kernel", "D"), { recursive: true });
    await writeFile(path.join(fakeBin, "Kernel", "A.lean"),
      "module\n\npublic import Kernel.B\nimport all Kernel.C\npublic meta import Kernel.D.E -- why\nimport Init.Data\n");
    await writeFile(path.join(fakeBin, "Kernel", "C.lean"), "module\n\nimport Kernel.F\n");
    await writeFile(path.join(fakeBin, "Kernel", "Leaf.lean"), "module\n");

    const current = run(0, "Kernel.A");
    assert.equal(current.status, 0, current.stderr);
    assert.equal(current.stdout, "build Kernel.A\n");
    assert.equal(current.stderr, "", "a permitted build must add no output");
    assert.equal(await asked(), "build --no-build Kernel.B Kernel.C Kernel.D.E\n");

    assert.equal(run(0, "Kernel.A", "+Kernel.C:olean").status, 0);
    assert.equal(await asked(), "build --no-build Kernel.B Kernel.D.E Kernel.F\n", "a named module is not asked for");

    assert.equal(run(3, "Kernel.Leaf").status, 0, "a module without project imports compiles alone");
    assert.equal(await asked(), "");

    for (const [status, why] of [[3, /are not current/u], [1, /could not say \(exit 1\)/u]] as const) {
      const stale = run(status, "Kernel.A");
      assert.equal(stale.status, 64, `${stale.stdout}${stale.stderr}`);
      assert.equal(stale.stdout, "", "a build with stale imports reached Lake");
      assert.match(stale.stderr, /LEAN_BUILD_REFUSED .*GitHub CI/u);
      assert.match(stale.stderr, why);
      assert.ok(!existsSync(lockPath), "a refused build left its lock behind");
    }
    assert.equal(run(0, "Kernel.Missing").status, 64, "a module whose imports cannot be read is refused");
  } finally {
    await rm(lockPath, { recursive: true, force: true });
    await rm(fakeBin, { recursive: true, force: true });
  }
});

/** Whole suites and product builds follow the same rule in the pnpm wrapper, which refuses before it looks for pnpm. */
test("the pnpm wrapper refuses whole suites and product builds off GitHub's runners", async () => {
  const { fakeBin, local } = await fakeToolchain();
  try {
    for (const args of [
      ["run", "test:kernel"], ["test:differential:built"], ["--filter", "@bpmn-lean/engine-api", "test"], ["-r", "build"],
      ["run", "build:release-product2"], ["run", "replace:cib-evidence"], ["--full-build", "run", "test:kernel"],
      ["run", "check:all-types"],
    ]) {
      const refused = spawnSync(pnpmWrapperPath, args, { encoding: "utf8", timeout: 10_000, env: local });
      assert.equal(refused.status, 64, `${args.join(" ")}: ${refused.stdout}${refused.stderr}`);
      assert.match(refused.stderr, /PNPM_REFUSED .*(GitHub CI|terminal)/u);
    }
  } finally {
    await rm(fakeBin, { recursive: true, force: true });
  }
});

/**
 * Exit `75` is how a second Lean build learns that another holds the project lock (`ENGINEERING-POLICY.md`: `70` is a
 * memory-brake breach and `75` a refused build). The refusal must also leave the holder's lock in place: the wrapper's
 * cleanup trap is installed only after it takes the lock, so a refused build that released it would let a third build
 * multiply the bounded memory peak.
 */
test("the Lean wrapper refuses a build with exit 75 while the project lock is held and leaves that lock alone", async () => {
  const { fakeBin, lockPath, local } = await fakeToolchain();
  const run = () => spawnSync(lakeWrapperPath, ["build", "Kernel.Step"], { encoding: "utf8", timeout: 10_000, env: local });
  try {
    await mkdir(lockPath);
    const refused = run();
    assert.equal(refused.status, 75, `${refused.stdout}${refused.stderr}`);
    assert.equal(refused.stdout, "", "a refused build reached Lake");
    assert.equal(refused.stderr, `LEAN_BUILD_REFUSED another Lean build is active, or the fail-closed lock remains at ${lockPath}\n`);
    assert.ok(existsSync(lockPath), "a refused build released a lock it did not take");
    await rm(lockPath, { recursive: true });
    const free = run();
    assert.equal(free.status, 0, `the same build without the lock: ${free.stderr}`);
    assert.equal(free.stdout, "build Kernel.Step\n");
    assert.ok(!existsSync(lockPath), "a finished build left its lock behind");
  } finally {
    await rm(lockPath, { recursive: true, force: true });
    await rm(fakeBin, { recursive: true, force: true });
  }
});
