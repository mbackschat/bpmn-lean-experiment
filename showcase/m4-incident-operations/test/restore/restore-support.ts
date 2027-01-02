/**
 * The parts of an installation as an operator runs them, whose databases a test can put back or change: a Temporal server that keeps its state in
 * a file, one engine Worker, and the migration, the platform's server and its recovery Worker as processes of their own over PostgreSQL.
 */
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import type { ChildProcess } from "node:child_process";
import { createServer } from "node:net";
import type { AddressInfo } from "node:net";
import { DatabaseSync } from "node:sqlite";
import { setTimeout as delay } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import { createEngineHostRuntime, engineProcessLocatorForCanonicalProcess, engineProcessWorkflowId, setEngineProcessVariables } from "@bpmn-lean/engine-api";
import { decodeWorkClaimResult, decodeWorkCompletionResult, enginePopulationPath, instanceSearchPath, workTaskClaimPath, workTaskCompletionPath } from "@bpmn-lean/platform-contracts";
import type { PublicWorkTaskId } from "@bpmn-lean/platform-contracts";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { defaultAnswerLimitMs } from "@bpmn-lean/platform-server";

import { showcaseEngineDeploymentEnvironment } from "../../../engine-deployment.ts";
import { createCachedLocalEnvironment, environmentNamespace, noEffects, ShowcaseWorker, withDeadline } from "../../src/host-worker.ts";
import type { EffectRegistration } from "../../src/host-worker.ts";
import { eventTimes } from "../temporal-evidence.ts";

const root = new URL("../../../../", import.meta.url);
const taskQueue = "bpmn-semantic";
const waitMs = 30_000;
/** Longer than the server takes for any answer: whoever breaks a request off at that limit never reads what the server tells then. */
const answerMs = defaultAnswerLimitMs + 5_000;
/** A part that starts, a cold download of the Temporal server included, and one that stops. */
const startMs = 40_000;
const stopMs = 10_000;
const grpcNotFound = 5;

export type Temporal = Readonly<{
  address: string;
  namespace: string;
  /** Starts the engine Worker, which sets the engine up where there is none, with the handlers `effects`, by default none. */
  serve: (effects?: readonly EffectRegistration[]) => Promise<void>;
  /** Deletes the running instance and waits until the server holds nothing of it. One that has ended can take the server a minute. */
  forget: (processInstanceId: string) => Promise<void>;
  /** Changes a variable of the instance until its chain goes on in a new Run, at most `changes` times, and tells how often it did. */
  rollOver: (processInstanceId: string, changes: number) => Promise<number>;
  /** When each Event of the instance's latest Run was written and its type, and nothing that it holds. */
  eventsOf: (processInstanceId: string) => Promise<readonly string[]>;
  stop: () => Promise<void>;
}>;

/** Temporal with its state in `file`, which is empty where there is no such file, and with further arguments of its server. */
export async function startTemporal(file: string, serverArguments: readonly string[] = []): Promise<Temporal> {
  const environment = await withDeadline(createCachedLocalEnvironment({
    identity: "bpmn-restore-server", downloadDirectory: fileURLToPath(new URL(".cache/temporal-cli/", root)), // Readers of such a file, the backup among them, never keep the server from writing.
    serverArguments: ["--db-filename", file, "--sqlite-pragma", "journal_mode=WAL", ...serverArguments],
  }), startMs, "the start of Temporal");
  const namespace = environmentNamespace(environment);
  let worker: ShowcaseWorker | null = null;
  return {
    address: environment.address, namespace,
    serve: async (effects = noEffects) => {
      worker = await withDeadline(ShowcaseWorker.start(environment, { taskQueue, identity: "bpmn-restore-worker", effects }), startMs, "the start of the engine Worker");
    },
    forget: async (processInstanceId) => {
      const request = { namespace, workflowExecution: { workflowId: engineProcessWorkflowId(taskQueue, processInstanceId) } };
      await environment.client.workflowService.deleteWorkflowExecution(request);
      const isGone = async () => {
        try {
          await environment.client.workflowService.describeWorkflowExecution({ namespace, execution: request.workflowExecution });
          return false;
        } catch (error: unknown) {
          if ((error as Readonly<{ code?: unknown }>).code === grpcNotFound) return true;
          throw error;
        }
      };
      for (const endsAt = Date.now() + waitMs; !await isGone(); await delay(100)) {
        if (Date.now() > endsAt) throw new Error("Temporal still holds the deleted instance");
      }
    },
    rollOver: async (processInstanceId, changes) => {
      const chain = environment.client.workflow.getHandle(engineProcessWorkflowId(taskQueue, processInstanceId));
      const firstRun = (await chain.describe()).runId;
      const runtime = createEngineHostRuntime({
        address: environment.address, tls: null, namespace, taskQueue, connectTimeoutMs: 5_000, reportFailure: (error) => { console.error(error); },
        served: { timers: true, messages: true, effects: true, userTasks: true, calls: true },
      });
      try {
        for (let change = 1; change <= changes; change += 1) {
          const changed = await setEngineProcessVariables({
            host: runtime.host, locator: engineProcessLocatorForCanonicalProcess(taskQueue, processInstanceId), hostingProcessInstanceId: processInstanceId,
            commandId: `change-${String(change)}`, subject: { processInstanceId }, values: [{ name: "change", value: { kind: "string", value: String(change) } }],
          }, Date.now() + waitMs);
          if ((await chain.describe()).runId !== firstRun) return change;
          if (changed.kind !== "semantic" || changed.outcome !== "committed") throw new Error(JSON.stringify(changed));
        }
      } finally {
        await runtime.close();
      }
      throw new Error(`the instance kept its first Run after ${String(changes)} changes`);
    },
    eventsOf: async (processInstanceId) => await eventTimes(environment.client, engineProcessWorkflowId(taskQueue, processInstanceId)),
    stop: async () => {
      try {
        if (worker !== null) await withDeadline(worker.shutdown(), stopMs, "the end of the engine Worker");
      } finally {
        await environment.teardown();
      }
    },
  };
}

/** Copies the state of a running Temporal as it is at one moment. */
export function backUpTemporal(file: string, backup: string): void {
  // Temporal's own schema writes the paths of its generated columns in double quotes.
  const database = new DatabaseSync(file, { timeout: 5_000, enableDoubleQuotedStringLiterals: true });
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

/** Brings an empty database to the schema of this release, and returns what the command wrote. */
export async function migrate(connectionString: string): Promise<string> {
  const migration = run("platform/apps/postgresql-migrate/dist/main.js", { PLATFORM_POSTGRESQL_MIGRATION_URL: connectionString });
  try {
    await withDeadline(migration.ended, waitMs, "the migration");
    if (migration.process.exitCode !== 0) throw new Error(`the migration failed: ${migration.output()}`);
    return migration.output();
  } finally {
    await migration.stop();
  }
}

export type Answer = Readonly<{ status: number; body: unknown; headers: Headers }>;
type Body = Readonly<{ type: string; content: string }>;
/** How the server learns who sends a request: its settings for that, and the headers with which `ask` and `until` go past a gateway. */
export type WhoAsks = Readonly<{ settings: Readonly<Record<string, string>>; headers: Readonly<Record<string, string>> }>;
const everybodyIsOne: WhoAsks = { settings: { PLATFORM_IDENTITY: "singleUser", PLATFORM_FAKE_ACTOR_GROUPS_JSON: '["reviewers","operators"]' }, headers: {} };

export type Platform = Readonly<{
  /** The server's own address. */
  address: string;
  ask: (method: "GET" | "POST" | "PUT", path: string, body?: Body) => Promise<Answer>;
  /** Asks until `holds` takes the answer, and does `between` before each further question. */
  until: (path: string, what: string, holds: (body: unknown) => boolean, between?: () => Promise<void>) => Promise<unknown>;
  /** What the server and the recovery Worker wrote so far. */
  output: () => string;
  /** Ends the server at once, in the middle of whatever it does, as a computer that fails. */
  killServer: () => Promise<void>;
}>;

/** Runs `use` with one server and one recovery Worker over the database, and stops both behind it. */
export async function withPlatform<Result>(connectionString: string, temporal: Temporal, use: (platform: Platform) => Promise<Result>, whoAsks: WhoAsks = everybodyIsOne): Promise<Result> {
  const port = await freePort();
  const address = `http://127.0.0.1:${String(port)}`;
  const shared = {
    ...showcaseEngineDeploymentEnvironment(), PLATFORM_POSTGRESQL_RUNTIME_URL: connectionString,
    PLATFORM_TEMPORAL_ADDRESS: temporal.address, PLATFORM_TEMPORAL_TLS: "off", PLATFORM_TEMPORAL_NAMESPACE: temporal.namespace, PLATFORM_TEMPORAL_TASK_QUEUE: taskQueue,
  };
  const server = run("platform/apps/server/dist/main.js", {
    ...shared, PLATFORM_STORAGE_MODE: "shared", PLATFORM_PORT: String(port), PLATFORM_PROJECTION_MAX_AGE_MS: "30000", ...whoAsks.settings,
  });
  const parts = [
    server,
    run("platform/apps/recovery-worker/dist/main.js", { ...shared, PLATFORM_RECOVERY_WORKER_ID: "bpmn-restore-recovery", PLATFORM_PROJECTION_REFRESH_AFTER_MS: "5000" }),
  ];
  const ask: Platform["ask"] = async (method, path, body) => {
    const response = await fetch(`${address}${path}`, {
      method, signal: AbortSignal.timeout(answerMs), headers: { ...whoAsks.headers, ...(body === undefined ? {} : { "content-type": body.type }) }, ...(body === undefined ? {} : { body: body.content }),
    });
    return { status: response.status, body: await response.json(), headers: response.headers };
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
    return await use({
      address, ask, until, output: () => parts.map(({ output }) => output(Infinity)).join("\n"),
      killServer: async () => { server.process.kill("SIGKILL"); await server.ended; },
    });
  } catch (error: unknown) {
    const state = await foundState(connectionString, ask);
    throw new Error([error instanceof Error ? error.message : String(error), state, ...parts.map(({ output }) => output())].join("\n"), { cause: error });
  } finally {
    await Promise.all(parts.map(async ({ stop }) => { await stop(); }));
  }
}

/** Copies the database `from` of the server at `base`, to which nobody may be connected; a connection can end a moment later than its process. */
export async function copyDatabase(base: string, from: string, to: string): Promise<void> {
  await withDatabase(base, async (sql) => {
    for (let left = 20; ; left -= 1) {
      try {
        await sql(`CREATE DATABASE ${to} TEMPLATE ${from}`);
        return;
      } catch (error: unknown) {
        if (left === 0) throw error;
        await delay(250);
      }
    }
  });
}

/**
 * Lets ten minutes pass for the search as soon as it rests: every time that it keeps moves back, how far it searched with the others,
 * since no round begins before that is ten minutes old. An instance that a caller began just before is taken up only in the second one.
 */
export async function letTenMinutesPass(database: string): Promise<void> {
  await withDatabase(database, async (sql) => await sql(`
    WITH passed AS (
      UPDATE bpmn_platform.operate_instance_search
      SET rests_until_epoch_ms = rests_until_epoch_ms - 600000, searched_to_epoch_ms = searched_to_epoch_ms - 600000, revision = revision + 1
      WHERE rests_until_epoch_ms > floor(extract(epoch FROM clock_timestamp()) * 1000)
      RETURNING 1
    )
    UPDATE bpmn_platform.operate_unrecorded_instances SET asks_at_epoch_ms = greatest(0, asks_at_epoch_ms - 600000) WHERE EXISTS (SELECT 1 FROM passed)
  `));
}

/** Claims and completes a task that nobody claimed before; an answer that is not final yet is asked for again under the same identity. */
export async function completeTask({ ask }: Platform, taskId: PublicWorkTaskId, action: string, submittedValues: readonly object[]): Promise<void> {
  const json = (value: object) => ({ type: "application/json", content: JSON.stringify(value) });
  const claimed = await ask("PUT", workTaskClaimPath(taskId), json({ actionId: `claim-${action}`, expectedGeneration: 0 }));
  assert.equal(claimed.status, 201, JSON.stringify(claimed.body));
  const completion = json({ taskId, expectedClaimGeneration: decodeWorkClaimResult(claimed.body).claim.generation, submittedValues });
  let completed = await ask("PUT", workTaskCompletionPath(action), completion);
  for (let left = 40; completed.status === 202 && left > 0; left -= 1) {
    await delay(250);
    completed = await ask("PUT", workTaskCompletionPath(action), completion);
  }
  assert.equal(completed.status, 200, JSON.stringify(completed.body));
  assert.equal(decodeWorkCompletionResult(completed.body).state, "committed");
}

/** How far the search for instances came, for whoever reads a red run: its rows, and what the platform tells of it and of the engine. */
async function foundState(connectionString: string, ask: Platform["ask"]): Promise<string> {
  const readings: Readonly<Record<string, () => Promise<unknown>>> = {
    "the search": async () => await withDatabase(connectionString, async (sql) => await sql(
      "SELECT to_jsonb(search) AS row, floor(extract(epoch FROM clock_timestamp()) * 1000)::text AS now FROM bpmn_platform.operate_instance_search AS search")),
    "the instances without a record": async () => await withDatabase(connectionString, async (sql) => await sql(
      "SELECT encode(process_instance_id, 'escape') AS id, start_state, deployment_id::text, asks_at_epoch_ms::text FROM bpmn_platform.operate_unrecorded_instances")),
    "what is told of them": async () => await ask("GET", instanceSearchPath()),
    "the engine": async () => await ask("GET", enginePopulationPath()),
  };
  const lines = await Promise.all(Object.entries(readings).map(async ([name, read]) => {
    try {
      return `${name}: ${JSON.stringify(await read())}`;
    } catch (error: unknown) {
      return `${name}: ${String(error)}`;
    }
  }));
  return lines.join("\n");
}

type Part = Readonly<{ process: ChildProcess; ended: Promise<void>; output: (characters?: number) => string; stop: () => Promise<void> }>;

/** Runs a built program with the settings `environment` alone. */
function run(program: string, environment: Readonly<Record<string, string>>): Part {
  const child = spawn(process.execPath, [fileURLToPath(new URL(program, root))], { env: { PATH: process.env.PATH, ...environment }, stdio: ["ignore", "pipe", "pipe"] });
  let output = "";
  for (const stream of [child.stdout, child.stderr]) stream.setEncoding("utf8").on("data", (text: string) => { output = `${output}${text}`.slice(-400_000); });
  const ended = new Promise<void>((resolve) => { child.once("close", () => { resolve(); }).once("error", () => { resolve(); }); });
  return {
    process: child, ended, output: (characters = 8_000) => `${program}:\n${output.slice(-characters)}`,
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
