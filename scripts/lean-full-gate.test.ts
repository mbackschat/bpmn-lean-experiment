import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync } from "node:fs";
import { mkdir, mkdtemp, rm, writeFile } from "node:fs/promises";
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
  await writeFile(path.join(fakeBin, "lake"), "#!/bin/sh\nprintf '%s\\n' \"$*\"\n", { mode: 0o755 });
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

/** Whole suites and product builds follow the same rule in the pnpm wrapper, which refuses before it looks for pnpm. */
test("the pnpm wrapper refuses whole suites and product builds off GitHub's runners", async () => {
  const { fakeBin, local } = await fakeToolchain();
  try {
    for (const args of [
      ["run", "test:kernel"], ["test:differential:built"], ["--filter", "@bpmn-lean/engine-api", "test"], ["-r", "build"],
      ["run", "build:release-product2"], ["run", "replace:cib-evidence"], ["--full-build", "run", "test:kernel"],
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
