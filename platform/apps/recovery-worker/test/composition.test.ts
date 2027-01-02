import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { chmod, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

import type { RecoveryLoopObserver } from "@bpmn-lean/platform-recovery-runtime";

import {
  createRecoveryWorker,
} from "../dist/composition.js";
import { readRecoveryWorkerConfig } from "../dist/config.js";
import { FailingFamilies } from "../dist/failing-families.js";
import { recoveryWorkerFamilies } from "../dist/family-loops.js";

const config = readRecoveryWorkerConfig({
  PLATFORM_POSTGRESQL_RUNTIME_URL: "postgresql://runtime@127.0.0.1/platform",
  PLATFORM_RECOVERY_WORKER_ID: "worker-a",
  PLATFORM_PROJECTION_REFRESH_AFTER_MS: "5000",
  PLATFORM_ENGINE_DEPLOYMENT_JSON: JSON.stringify({
    profiles: {},
    servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true },
  }),
});

test("creates one PostgreSQL owner and one engine owner before bounded readiness", async () => {
  const events: string[] = [];
  const told: unknown[] = [];
  const failure = new Error("caught");
  const postgresql = { close: async () => { events.push("close:postgresql"); } };
  const engine = { close: async () => { events.push("close:engine"); } };
  const runtime = await createRecoveryWorker(config, {
    createPostgresqlRuntime: () => { events.push("create:postgresql"); return postgresql as never; },
    createEngineRuntime: () => { events.push("create:engine"); return engine as never; },
    checkReadiness: async () => { events.push("readiness"); },
    createLoops: (_runtime, _engine, _config, _store, tellFailure) => {
      events.push("loops");
      tellFailure(recoveryWorkerFamilies[0]!, failure);
      return recoveryWorkerFamilies.map((family) => ({
        family,
        runUntilAborted: async () => undefined,
      }));
    },
    report: async () => undefined,
    reportFailure: (family, error) => { told.push([family, error]); },
  });
  assert.deepEqual(told, [[recoveryWorkerFamilies[0], failure]]);
  assert.deepEqual(events, ["create:postgresql", "create:engine", "readiness", "loops"]);
  await runtime.close();
  assert.deepEqual(events.slice(-2), ["close:engine", "close:postgresql"]);
});

test("readiness failure attempts both owner closes", async () => {
  const events: string[] = [];
  await assert.rejects(
    createRecoveryWorker(config, {
      createPostgresqlRuntime: () => ({
        close: async () => { events.push("close:postgresql"); },
      }) as never,
      createEngineRuntime: () => ({
        close: async () => { events.push("close:engine"); },
      }) as never,
      checkReadiness: async () => { throw new Error("not ready"); },
      createLoops: () => { throw new Error("loops must not be created"); },
    }),
    /not ready/u,
  );
  assert.deepEqual(events, ["close:engine", "close:postgresql"]);
});

test("the health file is there once the start succeeded, and names a family from its first failed list to its next batch that came right", async () => {
  const directory = await mkdtemp(join(tmpdir(), "recovery-worker-health-"));
  const healthFile = join(directory, "health");
  const run = { claimed: 0, completed: 0, retried: 0, permanentlyFailed: 0, leaseLost: 0, errors: 0 };
  const slow = { error: new Error("canceling statement due to statement timeout") };
  const seen: string[] = [];
  const read = async () => { seen.push(await readFile(healthFile, "utf8")); };
  const [first, second] = recoveryWorkerFamilies;
  const overrides = (steps: (observe: RecoveryLoopObserver) => Promise<void>) => ({
    createPostgresqlRuntime: () => ({ close: async () => undefined }) as never,
    createEngineRuntime: () => ({ close: async () => undefined }) as never,
    checkReadiness: async () => { await assert.rejects(readFile(healthFile), { code: "ENOENT" }, "that of an earlier run is gone"); },
    createLoops: () => recoveryWorkerFamilies.map((family) => ({
      family, runUntilAborted: async (_signal: AbortSignal, observe: RecoveryLoopObserver) => { if (family === second) await steps(observe); },
    })),
    report: async () => undefined,
  });
  try {
    await writeFile(healthFile, "");
    const runtime = await createRecoveryWorker({ ...config, healthFile }, overrides(async (observe) => {
      for (const failure of [slow, slow, null, slow]) {
        await observe(run, null, failure);
        await read();
      }
    }));
    await read();
    await assert.rejects(runtime.run(), /infrastructure failure/u, "a loop that ends without a word ends the worker");
    const named = /^(\S+) cannot list or claim its items since (\S+)\n$/u;
    assert.deepEqual(seen.map((text) => named.exec(text)?.[1] ?? text), ["", second, second, "", second]);
    assert.equal(seen[1], seen[2], "since its first failure");
    assert.ok(Math.abs(Date.parse(named.exec(seen[1]!)![2]!) - Date.now()) < 60_000);
    assert.equal(seen.some((text) => text.includes(String(first)) || text.includes("timeout")), false);
    await assert.rejects(createRecoveryWorker({ ...config, healthFile }, { ...overrides(async () => undefined), checkReadiness: async () => { throw new Error("not ready"); } }), /not ready/u);
    await assert.rejects(readFile(healthFile), { code: "ENOENT" }, "a start that fails is not healthy");
    await assert.rejects(createRecoveryWorker({ ...config, healthFile: join(directory, "missing", "health") }, overrides(async () => undefined)),
      { name: "RecoveryWorkerConfigurationError", message: "PLATFORM_RECOVERY_WORKER_HEALTH_FILE names a file that cannot be written (ENOENT)" });
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});

test("the program takes away the health file of an earlier run before it loads anything else, also where its settings are wrong", async () => {
  const directory = await mkdtemp(join(tmpdir(), "recovery-worker-health-"));
  const healthFile = join(directory, "health");
  // Tells whether the file is still there each time the program asks for another module of its own.
  const probe = `import { existsSync } from "node:fs";
import { registerHooks } from "node:module";
registerHooks({ resolve(specifier, context, next) {
  if (specifier.startsWith("./") && context.parentURL?.includes("/recovery-worker/")) console.log("file there: " + existsSync(${JSON.stringify(healthFile)}));
  return next(specifier, context);
} });`;
  try {
    await writeFile(healthFile, "");
    const run = spawnSync(process.execPath, [
      ...process.execArgv.filter((option) => !option.startsWith("--test")), "--import", `data:text/javascript,${encodeURIComponent(probe)}`,
      fileURLToPath(new URL("../dist/main.js", import.meta.url)),
    ], { encoding: "utf8", timeout: 60_000, env: { ...process.env, PLATFORM_RECOVERY_WORKER_HEALTH_FILE: healthFile } });
    assert.equal(run.status, 1, run.stderr);
    assert.match(run.stdout, /file there/u);
    assert.doesNotMatch(run.stdout, /file there: true/u);
    await assert.rejects(readFile(healthFile), { code: "ENOENT" });
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});

test("a health file that cannot be written is taken away, so that the check fails, and comes back with the next batch", async () => {
  const directory = await mkdtemp(join(tmpdir(), "recovery-worker-health-"));
  const file = join(directory, "health");
  const [family] = recoveryWorkerFamilies;
  try {
    const families = new FailingFamilies(file);
    families.started();
    await chmod(file, 0o400);
    families.note(family!, true);
    await assert.rejects(readFile(file), { code: "ENOENT" });
    families.note(family!, true);
    assert.match(await readFile(file, "utf8"), new RegExp(`^${family!} `, "u"));
    await chmod(file, 0o400);
    families.note(family!, false);
    families.note(family!, false);
    assert.equal(await readFile(file, "utf8"), "");
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});

test("binds every closed recovery family", async () => {
  const runtime = await createRecoveryWorker(config, {
    createPostgresqlRuntime: () => ({ close: async () => undefined }) as never,
    createEngineRuntime: () => ({ close: async () => undefined }) as never,
    checkReadiness: async () => undefined,
  });
  await runtime.close();
});

test("composition contains no migration, population scan, or unbounded reconciliation hook", async () => {
  const source = await readFile(
    new URL("../src/composition.ts", import.meta.url),
    "utf8",
  );
  assert.doesNotMatch(source, /migrat|listNonclosed|reconcileAll/u);
});
