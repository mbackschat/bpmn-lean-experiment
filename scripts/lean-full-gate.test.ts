import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync } from "node:fs";
import { mkdir, mkdtemp, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const lakeWrapperPath = fileURLToPath(new URL("./lake.sh", import.meta.url));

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
  const { LEAN_FULL_GATE: _ambientGate, ...ambient } = process.env;
  return { fakeBin, lockPath, undeclared: { ...ambient, PATH: `${fakeBin}:${process.env.PATH ?? ""}` } };
}

/**
 * A full-library build must be a declared gate, never a reflex.
 *
 * Lake rebuilds every module downstream of an edit, so a full build during development of a widely
 * imported owner costs up to the cold library time per run, while a narrow build compiles only the
 * named targets' import closure. Full builds started as consumer discovery or as "is it still red"
 * probes recurred (Finding 75 of the retired process assessment ledger), which a self-assessment
 * question alone did not stop. Classification is fail-closed: only the `Kernel` library, one of its modules or a
 * declared `lean_exe` is narrow, so a package, facet or default-target spelling cannot slip past as focused,
 * and more than 16 narrow targets are a wide build, so enumerating a reverse closure cannot either.
 * The pass-through stays silent because retained memory receipts hash the build output.
 */
test("the Lean wrapper requires a declared gate for every full-library build", async () => {
  const { fakeBin, lockPath, undeclared } = await fakeToolchain();
  const run = (args: ReadonlyArray<string>, gate?: string) =>
    spawnSync(lakeWrapperPath, args, {
      encoding: "utf8",
      timeout: 10_000,
      env: gate === undefined ? undeclared : { ...undeclared, LEAN_FULL_GATE: gate },
    });
  try {
    for (const args of [
      ["build"],
      ["build", "-v"],
      ["test"],
      ["build", "@bpmn-lean-experiment"],
      ["build", "+Kernel"],
      ["build", "Kernel:olean"],
      ["build", "Kernel.Step", ":default"],
    ]) {
      const refused = run(args);
      assert.equal(refused.status, 64, `${args.join(" ")}: ${refused.stdout}${refused.stderr}`);
      assert.equal(refused.stdout, "", `${args.join(" ")} reached Lake`);
      assert.match(refused.stderr, /LEAN_BUILD_REFUSED .*LEAN_FULL_GATE/u);
    }
    for (const gate of ["", "two words", "-leading"]) {
      const malformed = run(["build"], gate);
      assert.equal(malformed.status, 64, `label ${JSON.stringify(gate)} was accepted`);
      assert.equal(malformed.stdout, "");
    }
    for (const [args, gate] of [
      [["build"], "effect-data-shared-batch"],
      [["test"], "verify-lean-library"],
      [["build", "Kernel.Step", "+Kernel.State:olean"], undefined],
      [["build", "Kernel", "kernelRun"], undefined],
      [["--version"], undefined],
    ] as const) {
      const allowed = run(args, gate);
      assert.equal(allowed.status, 0, `${args.join(" ")}: ${allowed.stderr}`);
      assert.equal(allowed.stdout, `${args.join(" ")}\n`);
      assert.equal(allowed.stderr, "", "a permitted invocation must add no output");
    }
    const submodules = (count: number) =>
      ["build", ...Array.from({ length: count }, (_, index) => `Kernel.Module${index}`)];
    const enumerated = run(submodules(17));
    assert.equal(enumerated.status, 64, `17 narrow targets: ${enumerated.stdout}${enumerated.stderr}`);
    assert.equal(enumerated.stdout, "", "an enumerated wide build reached Lake");
    assert.match(enumerated.stderr, /LEAN_BUILD_REFUSED .*16 .*LEAN_FULL_GATE/u);
    for (const [args, gate] of [[submodules(16), undefined], [submodules(17), "effect-data-shared-batch"]] as const) {
      const allowed = run(args, gate);
      assert.equal(allowed.status, 0, `${args.length - 1} targets: ${allowed.stderr}`);
      assert.equal(allowed.stderr, "", "a permitted invocation must add no output");
    }
  } finally {
    await rm(lockPath, { recursive: true, force: true });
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
  const { fakeBin, lockPath, undeclared } = await fakeToolchain();
  const run = () => spawnSync(lakeWrapperPath, ["build", "Kernel.Step"], { encoding: "utf8", timeout: 10_000, env: undeclared });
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
