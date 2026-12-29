/**
 * The parts of an installation as an operator runs them, for a restore of either database: a Temporal server that keeps its state in
 * a file, one engine Worker, and the migration, the platform's server and its recovery Worker as processes of their own over PostgreSQL.
 */
import { spawn } from "node:child_process";
import type { ChildProcess } from "node:child_process";
import { createServer } from "node:net";
import type { AddressInfo } from "node:net";
import { DatabaseSync } from "node:sqlite";
import { setTimeout as delay } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { showcaseEngineDeploymentEnvironment } from "../../../engine-deployment.ts";
import { createCachedLocalEnvironment, environmentNamespace, noEffects, ShowcaseWorker, withDeadline } from "../../src/host-worker.ts";

const root = new URL("../../../../", import.meta.url);
const taskQueue = "bpmn-semantic";
const waitMs = 30_000;
/** A part that starts, a cold download of the Temporal server included, and one that stops. */
const startMs = 40_000;
const stopMs = 10_000;

export type Temporal = Readonly<{ address: string; namespace: string; stop: () => Promise<void> }>;

/** Temporal with its state in `file`, and an engine Worker with the population of the platform's Task Queue. */
export async function startTemporal(file: string): Promise<Temporal> {
  const environment = await withDeadline(createCachedLocalEnvironment({
    identity: "bpmn-restore-server", downloadDirectory: fileURLToPath(new URL(".cache/temporal-cli/", root)), // Readers of such a file, the backup among them, never keep the server from writing.
    serverArguments: ["--db-filename", file, "--sqlite-pragma", "journal_mode=WAL"],
  }), startMs, "the start of Temporal");
  let worker: ShowcaseWorker;
  try {
    worker = await withDeadline(ShowcaseWorker.start(environment, { taskQueue, identity: "bpmn-restore-worker", effects: noEffects }), startMs, "the start of the engine Worker");
  } catch (error: unknown) {
    await environment.teardown();
    throw error;
  }
  return {
    address: environment.address, namespace: environmentNamespace(environment),
    stop: async () => {
      try {
        await withDeadline(worker.shutdown(), stopMs, "the end of the engine Worker");
      } finally {
        await environment.teardown();
      }
    },
  };
}

/** Copies the state of a running Temporal as it is at one moment. */
export function backUpTemporal(file: string, backup: string): void {
  const database = new DatabaseSync(file, { timeout: 5_000 });
  try {
    database.prepare("VACUUM INTO ?").run(backup);
  } finally {
    database.close();
  }
}

export type Sql = (text: string) => Promise<readonly Readonly<Record<string, unknown>>[]>;

/** Runs `use` with a connection to `connectionString` that is closed behind it, so that the database can be copied then. */
export async function withDatabase<Result>(connectionString: string, use: (sql: Sql) => Promise<Result>): Promise<Result> {
  const runtime = createPostgresqlRuntime({
    connectionString, applicationName: "bpmn-restore-test", maxConnections: 1, connectionTimeoutMs: 5_000, idleTimeoutMs: 1_000,
    queryTimeoutMs: waitMs, statementTimeoutMs: waitMs, lockTimeoutMs: 5_000, idleInTransactionSessionTimeoutMs: 5_000,
  });
  try {
    return await use(async (text) => (await runtime.query({ text })).rows);
  } finally {
    await runtime.close();
  }
}

/** Brings an empty database to the schema of this release. */
export async function migrate(connectionString: string): Promise<void> {
  const migration = run("platform/apps/postgresql-migrate/dist/main.js", { PLATFORM_POSTGRESQL_MIGRATION_URL: connectionString });
  try {
    await withDeadline(migration.ended, waitMs, "the migration");
    if (migration.process.exitCode !== 0) throw new Error(`the migration failed: ${migration.output()}`);
  } finally {
    await migration.stop();
  }
}

export type Answer = Readonly<{ status: number; body: unknown }>;
type Body = Readonly<{ type: string; content: string }>;
export type Platform = Readonly<{
  ask: (method: "GET" | "POST" | "PUT", path: string, body?: Body) => Promise<Answer>;
  /** Asks until `holds` takes the answer, and does `between` before each further question. */
  until: (path: string, what: string, holds: (body: unknown) => boolean, between?: () => Promise<void>) => Promise<unknown>;
}>;

/** Runs `use` with one server and one recovery Worker over the database, and stops both behind it. */
export async function withPlatform<Result>(connectionString: string, temporal: Temporal, use: (platform: Platform) => Promise<Result>): Promise<Result> {
  const port = await freePort();
  const shared = {
    ...showcaseEngineDeploymentEnvironment(), PLATFORM_POSTGRESQL_RUNTIME_URL: connectionString,
    PLATFORM_TEMPORAL_ADDRESS: temporal.address, PLATFORM_TEMPORAL_TLS: "off", PLATFORM_TEMPORAL_NAMESPACE: temporal.namespace, PLATFORM_TEMPORAL_TASK_QUEUE: taskQueue,
  };
  const parts = [
    run("platform/apps/server/dist/main.js", {
      ...shared, PLATFORM_STORAGE_MODE: "shared", PLATFORM_PORT: String(port), PLATFORM_PROJECTION_MAX_AGE_MS: "30000", PLATFORM_FAKE_ACTOR_GROUPS_JSON: '["reviewers","operators"]',
    }),
    run("platform/apps/recovery-worker/dist/main.js", { ...shared, PLATFORM_RECOVERY_WORKER_ID: "bpmn-restore-recovery", PLATFORM_PROJECTION_REFRESH_AFTER_MS: "1000" }),
  ];
  const ask: Platform["ask"] = async (method, path, body) => {
    const response = await fetch(`http://127.0.0.1:${String(port)}${path}`, {
      method, signal: AbortSignal.timeout(waitMs), ...(body === undefined ? {} : { headers: { "content-type": body.type }, body: body.content }),
    });
    return { status: response.status, body: await response.json() };
  };
  const until: Platform["until"] = async (path, what, holds, between) => {
    const endsAt = Date.now() + waitMs;
    let last: unknown;
    while (Date.now() < endsAt) {
      const ended = parts.find(({ process: { exitCode, signalCode } }) => exitCode !== null || signalCode !== null);
      if (ended !== undefined) throw new Error("a part of the platform ended");
      try {
        const { status, body } = await ask("GET", path);
        if (status === 200 && holds(body)) return body;
        last = { status, body };
      } catch (error: unknown) {
        last = error;
      }
      await delay(250);
      await between?.();
    }
    throw new Error(`${what} was not seen in ${String(waitMs)} ms; the last answer: ${last instanceof Error ? String(last) : JSON.stringify(last)}`);
  };
  try {
    await until("/api/v1/definitions", "a server that answers", () => true);
    return await use({ ask, until });
  } catch (error: unknown) {
    throw new Error(`${error instanceof Error ? error.message : String(error)}\n${parts.map(({ output }) => output()).join("\n")}`, { cause: error });
  } finally {
    await Promise.all(parts.map(async ({ stop }) => { await stop(); }));
  }
}

type Part = Readonly<{ process: ChildProcess; ended: Promise<void>; output: () => string; stop: () => Promise<void> }>;

/** Runs a built program with the settings `environment` alone. */
function run(program: string, environment: Readonly<Record<string, string>>): Part {
  const child = spawn(process.execPath, [fileURLToPath(new URL(program, root))], { env: { PATH: process.env.PATH, ...environment }, stdio: ["ignore", "ignore", "pipe"] });
  let output = "";
  child.stderr.setEncoding("utf8").on("data", (text: string) => { output = `${output}${text}`.slice(-8_000); });
  const ended = new Promise<void>((resolve) => { child.once("close", () => { resolve(); }).once("error", () => { resolve(); }); });
  return {
    process: child, ended, output: () => `${program}:\n${output}`,
    stop: async () => {
      if (child.exitCode !== null || child.signalCode !== null) return;
      child.kill("SIGTERM");
      const killed = setTimeout(() => { child.kill("SIGKILL"); }, stopMs);
      await ended;
      clearTimeout(killed);
    },
  };
}

async function freePort(): Promise<number> {
  const server = createServer();
  await new Promise<void>((resolve, reject) => { server.once("error", reject).listen(0, "127.0.0.1", resolve); });
  const { port } = server.address() as AddressInfo;
  await new Promise<void>((resolve) => { server.close(() => { resolve(); }); });
  return port;
}
