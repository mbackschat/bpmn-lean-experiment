import { spawn } from "node:child_process";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";

import pg from "pg";

/** A suite is all real-database tests of a package, or those of them that `script` names where one contract of the package has a suite of its own. */
type PlatformPostgresqlSuite = Readonly<{ label: string; packageName: string; script?: string }>;

export const platformPostgresqlSuites: readonly PlatformPostgresqlSuite[] = Object.freeze([
  Object.freeze({ label: "runtime", packageName: "@bpmn-lean/platform-postgresql-runtime" }),
  Object.freeze({ label: "artifact", packageName: "@bpmn-lean/platform-artifact-store" }),
  Object.freeze({ label: "definitions", packageName: "@bpmn-lean/platform-definitions" }),
  Object.freeze({ label: "operate", packageName: "@bpmn-lean/platform-operate" }),
  Object.freeze({ label: "work", packageName: "@bpmn-lean/platform-work" }),
  Object.freeze({ label: "audit", packageName: "@bpmn-lean/platform-audit" }),
  Object.freeze({ label: "recovery", packageName: "@bpmn-lean/platform-recovery-runtime" }),
  Object.freeze({ label: "migrate", packageName: "@bpmn-lean/platform-postgresql-migrate" }),
  Object.freeze({ label: "worker", packageName: "@bpmn-lean/platform-recovery-worker" }),
  // Which instances are to be read, and when.
  Object.freeze({ label: "readings", packageName: "@bpmn-lean/platform-recovery-worker", script: "test:postgresql:readings:built" }),
  // The two shared lists that are made of these readings.
  Object.freeze({ label: "lists", packageName: "@bpmn-lean/platform-recovery-worker", script: "test:postgresql:lists:built" }),
  Object.freeze({ label: "server", packageName: "@bpmn-lean/platform-server" }),
]);

/** What one suite may take on a hosted runner. */
export const platformPostgresqlSuiteBudgetMs = 60_000;

/**
 * When a suite is ended. A time budget missed by under half its value warns instead of failing (owner, 2026-12-12), and
 * hosted runners differ in speed by up to 1.7 times: on 2026-12-31 one took 60 s for a suite that others end in 36 to 42.
 */
export const platformPostgresqlSuiteTimeoutMs = 1.5 * platformPostgresqlSuiteBudgetMs;

/** The annotation of a suite that took longer than its budget, as `scripts/time-budget-warnings.ts` reads it; `null` for none. */
export function suiteBudgetWarning(label: string, elapsedMs: number): string | null {
  return elapsedMs <= platformPostgresqlSuiteBudgetMs ? null
    : `::warning title=time budget::PostgreSQL suite ${label} took ${(elapsedMs / 1_000).toFixed(1)} s of its ${platformPostgresqlSuiteBudgetMs / 1_000} s`;
}

const projectRoot = fileURLToPath(new URL("../../../..", import.meta.url));

export async function runPlatformPostgresqlSuites(
  environment: NodeJS.ProcessEnv = process.env,
): Promise<void> {
  const baseUrl = environment.BPMN_TEST_POSTGRES_URL;
  if (baseUrl === undefined || baseUrl.length === 0) {
    throw new TypeError("BPMN_TEST_POSTGRES_URL is required");
  }
  const admin = new pg.Client({
    connectionString: baseUrl,
    connectionTimeoutMillis: 2_000,
    query_timeout: 5_000,
  });
  await admin.connect();
  try {
    const version = await admin.query<Readonly<{ server_version_num: string }>>(
      "SHOW server_version_num",
    );
    if (!/^18[0-9]{4}$/u.test(version.rows[0]?.server_version_num ?? "")) {
      throw new TypeError("the platform PostgreSQL suites require PostgreSQL 18");
    }
    await runEverySuite(platformPostgresqlSuites, (suite, index) => runIsolatedSuite(admin, baseUrl, suite, index, environment));
  } finally {
    await admin.end();
  }
}

/** Runs the suites one after another, also behind a failed one, so that one hosted run reports every failure. */
export async function runEverySuite<Suite>(
  suites: readonly Suite[],
  run: (suite: Suite, index: number) => Promise<void>,
): Promise<void> {
  const failures: string[] = [];
  for (const [index, suite] of suites.entries()) {
    try {
      await run(suite, index);
    } catch (error: unknown) {
      failures.push(error instanceof Error ? error.message : String(error));
    }
  }
  if (failures.length > 0) throw new Error(failures.join("\n"));
}

async function runIsolatedSuite(
  admin: pg.Client,
  baseUrl: string,
  suite: PlatformPostgresqlSuite,
  index: number,
  environment: NodeJS.ProcessEnv,
): Promise<void> {
  const databaseName = `bpmn_pg_${index}_${process.pid}_${randomUUID().slice(0, 8)}`;
  if (!/^[a-z0-9_]+$/u.test(databaseName)) {
    throw new TypeError("generated PostgreSQL test database name is unsafe");
  }
  await admin.query(`CREATE DATABASE "${databaseName}"`);
  const databaseUrl = new URL(baseUrl);
  databaseUrl.pathname = `/${databaseName}`;
  try {
    await runSuiteProcess(suite, databaseUrl.toString(), environment);
  } finally {
    await admin.query(`DROP DATABASE "${databaseName}" WITH (FORCE)`);
  }
}

async function runSuiteProcess(
  suite: PlatformPostgresqlSuite,
  connectionString: string,
  environment: NodeJS.ProcessEnv,
): Promise<void> {
  const startedAt = performance.now();
  await new Promise<void>((resolve, reject) => {
    const child = spawn(
      `${projectRoot}/scripts/pnpm.sh`,
      ["--filter", suite.packageName, "run", suite.script ?? "test:postgresql:built"],
      {
        cwd: projectRoot,
        env: { ...environment, BPMN_TEST_POSTGRES_URL: connectionString },
        stdio: "inherit",
      },
    );
    let timedOut = false;
    const deadline = setTimeout(() => {
      timedOut = true;
      child.kill("SIGTERM");
    }, platformPostgresqlSuiteTimeoutMs);
    child.once("error", (error) => {
      clearTimeout(deadline);
      reject(error);
    });
    child.once("close", (code, signal) => {
      clearTimeout(deadline);
      if (timedOut) {
        reject(new Error(`PostgreSQL suite ${suite.label} exceeded ${platformPostgresqlSuiteTimeoutMs}ms`));
      } else if (code !== 0) {
        reject(new Error(`PostgreSQL suite ${suite.label} failed with ${signal ?? code}`));
      } else {
        const warning = suiteBudgetWarning(suite.label, performance.now() - startedAt);
        if (warning !== null) process.stdout.write(`${warning}\n`);
        resolve();
      }
    });
  });
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  runPlatformPostgresqlSuites().catch((error: unknown) => {
    process.stderr.write(`${error instanceof Error ? error.message : String(error)}\n`);
    process.exitCode = 1;
  });
}
