import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync } from "node:fs";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const brakePath = fileURLToPath(new URL("./memory-brake.sh", import.meta.url));
const lakeWrapperPath = fileURLToPath(new URL("./lake.sh", import.meta.url));
const pnpmWrapperPath = fileURLToPath(new URL("./pnpm.sh", import.meta.url));

/**
 * Every Lean process tree runs under a memory brake.
 *
 * Ordinary builds run natively, and macOS offers no hard process-tree memory ceiling, so on
 * 2026-10-14 a delegated build of a new kernel-reduced conformance module grew to a 13 GB footprint,
 * 12 GB of it compressed and invisible to `ps` RSS, and filled 9.5 of 10 GB swap before anyone
 * noticed. The brake samples the physical footprint of the wrapper's descendants and terminates the
 * tree above the manifest-owned limit. An environment value may only lower that limit, which is what
 * lets this witness fire on a 300 MB allocation without a setting that could raise it.
 */
async function withFakeLake(
  lakeBody: string,
  run: (fakeBin: string) => Promise<void>,
): Promise<void> {
  const fakeBin = await mkdtemp(path.join(tmpdir(), "bpmn-memory-brake-"));
  const lockPath = `/tmp/bpmn-lean-experiment-${path.basename(fakeBin)}.lake-build.lock`;
  await writeFile(path.join(fakeBin, "id"), `#!/bin/sh\nprintf '%s\\n' '${path.basename(fakeBin)}'\n`, {
    mode: 0o755,
  });
  await writeFile(path.join(fakeBin, "lake"), `#!/bin/sh\n${lakeBody}\n`, { mode: 0o755 });
  try {
    await run(fakeBin);
  } finally {
    await rm(lockPath, { recursive: true, force: true });
    await rm(fakeBin, { recursive: true, force: true });
  }
}

function runWrapper(fakeBin: string, brakeMib: string, extra: Readonly<Record<string, string>> = {}) {
  const { LEAN_FULL_GATE: _gate, LEAN_MEMORY_BRAKE_MIB: _brake, LEAN_MEMORY_PEAK_FILE: _peak, ...ambient } = process.env;
  return spawnSync(lakeWrapperPath, ["build", "Kernel.Fake"], {
    encoding: "utf8",
    timeout: 60_000,
    env: { ...ambient, ...extra, LEAN_MEMORY_BRAKE_MIB: brakeMib, PATH: `${fakeBin}:${process.env.PATH ?? ""}` },
  });
}

test("the Lean wrapper terminates a process tree above the memory brake", async () => {
  await withFakeLake(
    `"${process.execPath}" -e 'process.on("SIGTERM", () => {}); const held = Buffer.alloc(300 * 1024 * 1024, 1); ` +
      `require("node:fs").writeFileSync(process.argv[1], String(process.pid)); setTimeout(() => held, 45000)' "$(dirname "$0")/child.pid"`,
    async (fakeBin) => {
      const started = Date.now();
      const braked = runWrapper(fakeBin, "100");
      assert.equal(braked.status, 70, braked.stdout + braked.stderr);
      assert.match(braked.stderr, /LEAN_MEMORY_BRAKE .*100 MiB/u);
      assert.ok(Date.now() - started < 30_000, "the brake did not fire before the allocation's own timeout");
      const childPid = Number(await readFile(path.join(fakeBin, "child.pid"), "utf8"));
      assert.throws(() => process.kill(childPid, 0), "the braked child survived its wrapper");
    },
  );
});

test("the Lean wrapper passes an ordinary process tree through the brake silently", async () => {
  await withFakeLake("printf '%s\\n' \"$*\"", async (fakeBin) => {
    const ordinary = runWrapper(fakeBin, "100");
    assert.equal(ordinary.status, 0, ordinary.stderr);
    assert.equal(ordinary.stdout, "build Kernel.Fake\n");
    assert.equal(ordinary.stderr, "");
  });
});

test("an environment brake value can only lower the manifest limit", async () => {
  await withFakeLake("printf '%s\\n' \"$*\"", async (fakeBin) => {
    for (const malformed of ["", "0", "-5", "12x", "4096 MiB"]) {
      const refused = runWrapper(fakeBin, malformed);
      assert.equal(refused.status, 64, `brake ${JSON.stringify(malformed)} was accepted`);
      assert.equal(refused.stdout, "");
    }
  });
  const wrapper = await readFile(lakeWrapperPath, "utf8");
  assert.match(wrapper, /-lt "\$required_lean_memory_brake_mib"/u, "a larger environment value must not raise the brake");
});

/**
 * CI raises Lean parallelism under its own brake, so each run reports the largest process-tree
 * footprint the brake sampled. The report goes to a file the caller names rather than to output,
 * because retained Lean memory receipts hash the build output, and it keeps the larger of the file's
 * value and this run's peak so that several wrapper invocations in one job report their maximum.
 */
test("the Lean wrapper reports the sampled peak footprint only to a requested file", async () => {
  await withFakeLake(
    `"${process.execPath}" -e 'const held = Buffer.alloc(64 * 1024 * 1024, 1); setTimeout(() => held, 5000)'`,
    async (fakeBin) => {
      const peakFile = path.join(fakeBin, "peak-kib");
      const reported = runWrapper(fakeBin, "4096", { LEAN_MEMORY_PEAK_FILE: peakFile });
      assert.equal(reported.status, 0, reported.stderr);
      assert.equal(reported.stdout + reported.stderr, "");
      const peak = Number(await readFile(peakFile, "utf8"));
      assert.ok(peak >= 60 * 1024 && peak < 4096 * 1024, `implausible peak ${peak} KiB`);

      await writeFile(peakFile, String(4000 * 1024));
      assert.equal(runWrapper(fakeBin, "4096", { LEAN_MEMORY_PEAK_FILE: peakFile }).status, 0);
      assert.equal(Number(await readFile(peakFile, "utf8")), 4000 * 1024, "a smaller peak replaced a larger one");
    },
  );
});

/**
 * Every Node process tree runs under the same brake through `scripts/pnpm.sh`.
 *
 * On 2026-11-13 a population test that never settled drove the 16 GB development host to 145 GB. A
 * V8 heap cap misses Buffers, native memory and child processes, and macOS ignores `ulimit -v`, so the
 * wrapper's process tree needs the physical-footprint brake that `scripts/lake.sh` already has. These
 * witnesses lower the brake through its environment value, which may only lower the manifest limit,
 * and let a fake `pnpm` allocate at most 256 MiB in a process that ends itself after a deadline, so a
 * regression costs seconds and a few hundred megabytes instead of a runaway.
 */
async function withFakePnpm(
  pnpmBody: string,
  run: (fakeBin: string) => Promise<void>,
): Promise<void> {
  const manifest = JSON.parse(await readFile(new URL("../package.json", import.meta.url), "utf8")) as {
    packageManager: string;
  };
  const pnpmVersion = manifest.packageManager.split("@")[1] ?? "";
  const fakeBin = await mkdtemp(path.join(tmpdir(), "bpmn-memory-brake-"));
  // The wrapper validates the selected CLI by its version before running it.
  await writeFile(
    path.join(fakeBin, "pnpm"),
    `#!/bin/sh\nif [ "$2" = "--version" ]; then printf '%s\\n' '${pnpmVersion}'; exit 0; fi\n${pnpmBody}\n`,
    { mode: 0o755 },
  );
  try {
    await run(fakeBin);
  } finally {
    await rm(fakeBin, { recursive: true, force: true });
  }
}

function runPnpmWrapper(fakeBin: string, brakeMib: string, extra: Readonly<Record<string, string>> = {}) {
  const { NODE_MEMORY_BRAKE_MIB: _brake, PNPM_MEMORY_PEAK_FILE: _peak, ...ambient } = process.env;
  return spawnSync(pnpmWrapperPath, ["run", "fake"], {
    encoding: "utf8",
    timeout: 60_000,
    env: { ...ambient, ...extra, NODE_MEMORY_BRAKE_MIB: brakeMib, PATH: `${fakeBin}:${process.env.PATH ?? ""}` },
  });
}

test("the pnpm wrapper terminates a process tree above the memory brake", async () => {
  await withFakePnpm(
    `"${process.execPath}" -e 'process.on("SIGTERM", () => {}); const held = []; ` +
      `const timer = setInterval(() => { if (held.length < 16) held.push(Buffer.alloc(16 * 1024 * 1024, 1)); }, 100); ` +
      `require("node:fs").writeFileSync(process.argv[1], String(process.pid)); ` +
      `setTimeout(() => { clearInterval(timer); process.exit(0); }, 12000)' "$(dirname "$0")/child.pid"`,
    async (fakeBin) => {
      const started = Date.now();
      const braked = runPnpmWrapper(fakeBin, "64");
      assert.equal(braked.status, 70, braked.stdout + braked.stderr);
      assert.match(braked.stderr, /NODE_MEMORY_BRAKE .*64 MiB/u);
      assert.ok(Date.now() - started < 11_000, "the brake did not fire before the fake's own deadline");
      const childPid = Number(await readFile(path.join(fakeBin, "child.pid"), "utf8"));
      assert.throws(() => process.kill(childPid, 0), "the braked child survived its wrapper");
    },
  );
});

test("the pnpm wrapper passes an ordinary process tree through the brake and keeps its exit status", async () => {
  await withFakePnpm("printf '%s\\n' \"$*\"", async (fakeBin) => {
    const ordinary = runPnpmWrapper(fakeBin, "64");
    assert.equal(ordinary.status, 0, ordinary.stderr);
    assert.equal(ordinary.stdout, "--pm-on-fail=ignore run fake\n");
    assert.equal(ordinary.stderr, "");
  });
  await withFakePnpm("exit 3", async (fakeBin) => {
    const failed = runPnpmWrapper(fakeBin, "64");
    assert.equal(failed.status, 3, "the wrapper replaced pnpm's own exit status");
    assert.equal(failed.stdout + failed.stderr, "");
  });
});

test("an environment Node brake value can only lower the manifest limit", async () => {
  await withFakePnpm("printf '%s\\n' \"$*\"", async (fakeBin) => {
    for (const malformed of ["", "0", "-5", "12x", "6144 MiB"]) {
      const refused = runPnpmWrapper(fakeBin, malformed);
      assert.equal(refused.status, 64, `brake ${JSON.stringify(malformed)} was accepted`);
      assert.match(refused.stderr, /^PNPM_REFUSED /u);
      assert.equal(refused.stdout, "");
    }
  });
  const wrapper = await readFile(pnpmWrapperPath, "utf8");
  assert.match(wrapper, /-lt "\$required_node_memory_brake_mib"/u, "a larger environment value must not raise the brake");
});

test("the pnpm wrapper reports the sampled peak footprint only to a requested file", async () => {
  await withFakePnpm(
    `"${process.execPath}" -e 'const held = Buffer.alloc(64 * 1024 * 1024, 1); setTimeout(() => held, 5000)'`,
    async (fakeBin) => {
      const peakFile = path.join(fakeBin, "peak-kib");
      const reported = runPnpmWrapper(fakeBin, "4096", { PNPM_MEMORY_PEAK_FILE: peakFile });
      assert.equal(reported.status, 0, reported.stderr);
      assert.equal(reported.stdout + reported.stderr, "");
      const peak = Number(await readFile(peakFile, "utf8"));
      assert.ok(peak >= 60 * 1024 && peak < 4096 * 1024, `implausible peak ${peak} KiB`);

      await writeFile(peakFile, String(4000 * 1024));
      assert.equal(runPnpmWrapper(fakeBin, "4096", { PNPM_MEMORY_PEAK_FILE: peakFile }).status, 0);
      assert.equal(Number(await readFile(peakFile, "utf8")), 4000 * 1024, "a smaller peak replaced a larger one");
    },
  );
});

/**
 * A brake that cannot read the process table must not read it as "no descendants".
 *
 * Under a sandbox that denies `ps` the table is empty, every tree sums to zero and the brake never fires, which is
 * the class `process_table`'s `/proc` branch already closes on Linux (Finding 78). A readable table always lists the
 * brake's own pid, so a table without it is a failed read. macOS is the platform that reads `ps`, and Linux reads
 * `/proc`, which no fake can deny, so these witnesses fake `ps` on macOS only.
 */
const darwin = { skip: process.platform === "darwin" ? false : "only macOS reads the process table through ps" };

const everyCall = 999_999;

/**
 * A `ps` that reads the real table except on calls `denyFrom` to `denyTo`, which fail as a denied `ps` does: with a
 * status, with nothing, or with a table that lacks every pid. The call count lives beside it.
 */
async function fakePs(fakeBin: string, denyFrom: number, denyTo: number, how: "status" | "empty" | "partial" = "status"): Promise<string> {
  const denied = { status: "exit 1", empty: "exit 0", partial: "printf '1 0\\n'; exit 0" }[how];
  const calls = path.join(fakeBin, "ps-calls");
  await writeFile(
    path.join(fakeBin, "ps"),
    `#!/bin/sh\nn=$(cat "${calls}" 2>/dev/null || echo 0)\nn=$((n + 1))\nprintf '%s\\n' "$n" > "${calls}"\n` +
      `if [ "$n" -ge ${denyFrom} ] && [ "$n" -le ${denyTo} ]; then ${denied}; fi\nexec /bin/ps "$@"\n`,
    { mode: 0o755 },
  );
  return calls;
}

/** Shell that polls `condition` every half second until it holds or `seconds` have passed. */
const waitFor = (condition: string, seconds: number): string =>
  `i=0; while ! { ${condition}; } && [ "$i" -lt ${seconds * 2} ]; do sleep 0.5; i=$((i + 1)); done`;

test("the brake's own preflight accepts a readable process table silently", () => {
  const checked = spawnSync(brakePath, ["--check"], { encoding: "utf8", timeout: 30_000 });
  assert.equal(checked.status, 0, checked.stderr);
  assert.equal(checked.stdout + checked.stderr, "");
});

test("the Lean wrapper starts no command under a brake that cannot read the process table", darwin, async () => {
  for (const how of ["status", "empty", "partial"] as const) {
    await withFakeLake("touch \"$(dirname \"$0\")/ran\"", async (fakeBin) => {
      await fakePs(fakeBin, 1, everyCall, how);
      const refused = runWrapper(fakeBin, "100");
      assert.equal(refused.status, 69, `${how}: ${refused.stdout}${refused.stderr}`);
      assert.match(refused.stderr, /LEAN_BUILD_REFUSED the memory brake cannot measure a process tree/u, how);
      assert.equal(refused.stdout, "");
      assert.ok(!existsSync(path.join(fakeBin, "ran")), `${how}: Lake ran under a blind brake`);
      assert.ok(!existsSync(`/tmp/bpmn-lean-experiment-${path.basename(fakeBin)}.lake-build.lock`), `${how}: the refusal left the lock`);
    });
  }
});

test("the pnpm wrapper starts no command under a brake that cannot read the process table", darwin, async () => {
  await withFakePnpm("touch \"$(dirname \"$0\")/ran\"", async (fakeBin) => {
    await fakePs(fakeBin, 1, everyCall);
    const refused = runPnpmWrapper(fakeBin, "64");
    assert.equal(refused.status, 69, `${refused.stdout}${refused.stderr}`);
    assert.match(refused.stderr, /^PNPM_REFUSED the memory brake cannot measure a process tree/mu);
    assert.equal(refused.stdout, "");
    assert.ok(!existsSync(path.join(fakeBin, "ran")), "pnpm ran under a blind brake");
  });
});

/**
 * The preflight is call 1 of the fake `ps`, the brake's samples are calls 2 onward. A table unreadable from the first
 * sample on is reported once the command ends, because the brake cannot stop a tree it cannot enumerate; the fake
 * Lake waits for the brake's record rather than for a fixed time, so a slow host cannot end it before the third sample.
 */
test("the Lean wrapper reports a run whose process table stayed unreadable", darwin, async () => {
  await withFakeLake(
    `${waitFor(`[ -s "/tmp/bpmn-lean-experiment-$(id -u).memory-brake.$PPID.blind" ]`, 30)}`,
    async (fakeBin) => {
      await fakePs(fakeBin, 2, everyCall);
      const blind = runWrapper(fakeBin, "4096");
      assert.equal(blind.status, 69, `${blind.stdout}${blind.stderr}`);
      assert.match(blind.stderr, /^LEAN_MEMORY_BRAKE_BLIND .* for \d+ consecutive samples/u);
      assert.ok(Number(/for (\d+) consecutive/u.exec(blind.stderr)?.[1]) >= 3);
    },
  );
});

test("the pnpm wrapper reports a run whose process table stayed unreadable", darwin, async () => {
  await withFakePnpm(
    `${waitFor(`[ -s "/tmp/bpmn-lean-experiment-$(id -u).node-memory-brake.$PPID.blind" ]`, 30)}`,
    async (fakeBin) => {
      await fakePs(fakeBin, 2, everyCall);
      const blind = runPnpmWrapper(fakeBin, "4096");
      assert.equal(blind.status, 69, `${blind.stdout}${blind.stderr}`);
      assert.match(blind.stderr, /^NODE_MEMORY_BRAKE_BLIND /u);
    },
  );
});

test("fewer than three consecutive unreadable samples do not make a run blind", darwin, async () => {
  await withFakeLake(
    // Calls 2 and 3 fail, call 4 reads the table again.
    `${waitFor(`[ "$(cat "$(dirname "$0")/ps-calls" 2>/dev/null || echo 0)" -ge 4 ]`, 40)}`,
    async (fakeBin) => {
      const calls = await fakePs(fakeBin, 2, 3);
      const tolerated = runWrapper(fakeBin, "4096");
      assert.equal(tolerated.status, 0, `${tolerated.stdout}${tolerated.stderr}`);
      assert.equal(tolerated.stdout + tolerated.stderr, "");
      assert.ok(Number(await readFile(calls, "utf8")) >= 4, "the fake Lake ended before the brake sampled past the failures");
    },
  );
});
