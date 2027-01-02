/**
 * The evaluation Worker: the generic host Worker (`worker.ts`) on the configured Namespace and Task Queue, serving the
 * handlers its configuration declares, each on its own Task Queue, with a liveness and readiness endpoint for the container runtime.
 *
 * Starting creates neither a Namespace nor a population and never serves a Process the configuration cannot answer: a missing
 * or unknown variable, an absent Namespace or an unreachable server stops the process before it polls. The command
 * `initialize-fresh-namespace` creates both and refuses a Namespace that exists; `create-population` creates the
 * population of a further Task Queue in one that does. Without a population the Worker polls, and every call of a client fails.
 */
import { createServer, type Server } from "node:http";

import { Client, isGrpcServiceError } from "@temporalio/client";
import type { NativeConnection } from "@temporalio/worker";

import { configuredEffectHandlers } from "./configured-effects.js";
import { loadEvaluationWorkerConfig, type EvaluationWorkerConfig } from "./evaluation-worker-config.js";
import { endWhenHung } from "./hang-watch.js";
import { setUpEnginePopulation, setUpFreshEnginePopulation } from "./population-setup.js";
import { scriptProcesses } from "./script-processes.js";
import { connectWorker as connectTemporal } from "./worker-connection.js";
import { combined } from "./worker-group.js";
import { createHostWorker } from "./worker.js";

/** gRPC status codes of the Temporal frontend's answers (https://grpc.github.io/grpc/core/md_doc_statuscodes.html). */
const grpcNotFound = 5;
const grpcAlreadyExists = 6;

const usage = "usage: node dist/evaluation-worker-main.js " +
  "[initialize-fresh-namespace --retention-seconds SECONDS | create-population]";

export interface EvaluationWorkerRuntime {
  /** Settles when the Worker has stopped; rejects when its pollers fail. */
  readonly finished: Promise<void>;
  /** Throws unless the Worker is polling. */
  assertHealthy(): void;
  /** Rejects unless the configured Namespace answers. */
  assertNamespace(): Promise<void>;
  /** Throws while no process for Scripts can be started. */
  assertScripts(): void;
  /** Stops polling, waits until the Worker has drained and closes its connection; idempotent. */
  shutdown(): Promise<void>;
}

export interface EvaluationWorkerHealthServer {
  close(): Promise<void>;
}

export interface EvaluationWorkerDependencies {
  connect(config: EvaluationWorkerConfig): Promise<EvaluationWorkerRuntime>;
  initializeFreshNamespace(config: EvaluationWorkerConfig, retentionSeconds: number): Promise<void>;
  createPopulation(config: EvaluationWorkerConfig): Promise<void>;
  startHealthServer(port: number, runtime: EvaluationWorkerRuntime): Promise<EvaluationWorkerHealthServer>;
  /** Ends this process from now on if it hangs. */
  watch(): void;
  /** Tells the operator one line. */
  writeLine(line: string): void;
}

/** The command line: no argument runs the Worker, each command sets up what it needs, once. */
export async function runEvaluationWorkerCommand(
  environment: NodeJS.ProcessEnv,
  args: readonly string[],
  dependencies: EvaluationWorkerDependencies = temporalDependencies,
): Promise<void> {
  switch (args[0]) {
    case undefined: {
      const config = loadEvaluationWorkerConfig(environment);
      dependencies.writeLine(startLine(environment));
      return runEvaluationWorker(config, dependencies);
    }
    case "initialize-fresh-namespace": {
      const [retentionSeconds] = integersOf(args, "--retention-seconds");
      return dependencies.initializeFreshNamespace(loadEvaluationWorkerConfig(environment), retentionSeconds!);
    }
    case "create-population":
      integersOf(args);
      return dependencies.createPopulation(loadEvaluationWorkerConfig(environment));
    default:
      throw new TypeError(usage);
  }
}

/** Which release this is, in the form of the platform's programs (`platform/foundation/failure-log/src/failure-line.ts`), which cannot be imported here. */
function startLine(environment: NodeJS.ProcessEnv): string {
  const revision = environment["BPMN_RELEASE_REVISION"] ?? "";
  return `${JSON.stringify({ event: "starting", program: "engineWorker", revision: /^[0-9a-f]{40}$/u.test(revision) ? revision : null })}\n`;
}

/** The values of exactly `options` after the command, in this order. */
function integersOf([command, ...given]: readonly string[], ...options: readonly string[]): readonly number[] {
  const values = options.map((_option, index) => given[2 * index + 1] ?? "");
  if (given.length !== 2 * options.length || options.some((option, index) => option !== given[2 * index])
    || values.some((value) => !/^[1-9][0-9]*$/u.test(value) || !Number.isSafeInteger(Number(value)))) {
    throw new TypeError(`${String(command)} requires exactly its options, in the order of the usage and each with a positive safe decimal integer; ${usage}`);
  }
  return values.map(Number);
}

/**
 * Runs until the Worker stops or its pollers fail; the Worker itself stops on SIGINT and SIGTERM. The watch begins once it serves:
 * one that hangs earlier takes no work, and building the Workflow bundle holds the main thread.
 */
async function runEvaluationWorker(config: EvaluationWorkerConfig, dependencies: EvaluationWorkerDependencies): Promise<void> {
  const runtime = await dependencies.connect(config);
  let health: EvaluationWorkerHealthServer | undefined;
  const failures: unknown[] = [];
  const record = (error: unknown): void => {
    failures.push(error);
  };
  try {
    health = await dependencies.startHealthServer(config.healthPort, runtime);
    dependencies.watch();
    await runtime.finished;
  } catch (error) {
    record(error);
  } finally {
    await health?.close().catch(record);
    await runtime.shutdown().catch(record);
  }
  // The first failure is the cause; one raised while closing down is usually a consequence of it.
  if (failures.length > 0) throw failures[0];
}

/**
 * The status of one health request. Liveness is a polling Worker; readiness adds the configured Namespace, which a
 * Worker polling a deleted one would otherwise hide until its next poll failed, and that a process for Scripts can be started,
 * without which the Worker still does all else.
 */
export async function evaluationHealthStatus(
  method: string | undefined,
  url: string | undefined,
  runtime: Pick<EvaluationWorkerRuntime, "assertHealthy" | "assertNamespace" | "assertScripts">,
): Promise<204 | 404 | 503> {
  if (method !== "GET" || (url !== "/healthz" && url !== "/readyz")) return 404;
  try {
    runtime.assertHealthy();
    if (url === "/readyz") {
      await runtime.assertNamespace();
      runtime.assertScripts();
    }
    runtime.assertHealthy();
    return 204;
  } catch {
    return 503;
  }
}

/**
 * Serves {@link evaluationHealthStatus} on the container's loopback only: its one reader is the container's own
 * health check, so nothing else on the network sees the Worker's state.
 */
async function startHealthServer(port: number, runtime: EvaluationWorkerRuntime): Promise<EvaluationWorkerHealthServer> {
  const server = createServer((request, response) => {
    void evaluationHealthStatus(request.method, request.url, runtime).then((status) => response.writeHead(status).end());
  });
  await new Promise<void>((resolve, reject) => {
    server.once("error", reject);
    server.listen(port, "127.0.0.1", () => {
      server.off("error", reject);
      resolve();
    });
  });
  return { close: () => closeServer(server) };
}

function closeServer(server: Server): Promise<void> {
  if (!server.listening) return Promise.resolve();
  return new Promise((resolve, reject) => {
    server.close((error) => (error === undefined ? resolve() : reject(error)));
  });
}

async function describeNamespace(connection: NativeConnection, namespace: string): Promise<void> {
  try {
    await connection.workflowService.describeNamespace({ namespace });
  } catch (error) {
    const absent = isGrpcServiceError(error) && error.code === grpcNotFound;
    throw new Error(
      `Temporal Namespace ${namespace} is not available${absent ? "; a fresh deployment registers it once with initialize-fresh-namespace" : ""}: ${error instanceof Error ? error.message : String(error)}`,
      { cause: error },
    );
  }
}

async function connectWorker(config: EvaluationWorkerConfig): Promise<EvaluationWorkerRuntime> {
  const connection = await connectTemporal(config);
  try {
    await describeNamespace(connection, config.namespace);
    const worker = await createHostWorker({
      connection,
      namespace: config.namespace,
      taskQueue: config.taskQueue,
      identity: config.identity,
      effects: configuredEffectHandlers(config.effects),
      scriptTimeoutMs: config.scriptTimeoutMs,
    });
    const finished = worker.run();
    // The runtime's consumer awaits `finished` after starting its health server; without this a poller failure in
    // between would be an unhandled rejection that ends the process before the failure is reported.
    finished.catch(() => undefined);
    let closing: Promise<void> | undefined;
    return {
      finished,
      assertHealthy: () => {
        const state = worker.getState();
        if (state !== "RUNNING") throw new Error(`the Worker is ${state}`);
      },
      assertNamespace: () => describeNamespace(connection, config.namespace),
      assertScripts: () => { scriptProcesses.assertStarts(); },
      shutdown: () => (closing ??= (async () => {
        if (worker.getState() === "RUNNING") worker.shutdown();
        await finished.catch(() => undefined);
        await connection.close();
      })()),
    };
  } catch (error) {
    const failures: [unknown, ...unknown[]] = [error];
    await connection.close().catch((left: unknown) => { failures.push(left); });
    throw combined(failures);
  }
}

async function initializeFreshNamespace(config: EvaluationWorkerConfig, retentionSeconds: number): Promise<void> {
  const connection = await connectTemporal(config);
  try {
    await connection.workflowService.registerNamespace({
      namespace: config.namespace,
      // The SDK 1.27.0 typings name `Long` for this int64, which protobufjs's encoder also takes as a number (checked
      // by encoding and decoding the request); `long` and `@temporalio/common`'s `msToTs` are not host dependencies.
      workflowExecutionRetentionPeriod: { seconds: retentionSeconds as never },
    });
    await setUpFreshEnginePopulation(new Client({ connection, namespace: config.namespace }), config.taskQueue);
  } catch (error) {
    if (isGrpcServiceError(error) && error.code === grpcAlreadyExists) {
      throw new Error(`Temporal Namespace ${config.namespace} already exists; fresh initialization refuses an existing Namespace, in which create-population makes a population`, { cause: error });
    }
    throw error;
  } finally {
    await connection.close();
  }
}

async function createPopulation(config: EvaluationWorkerConfig): Promise<void> {
  const connection = await connectTemporal(config);
  try {
    await describeNamespace(connection, config.namespace);
    await setUpEnginePopulation(new Client({ connection, namespace: config.namespace }), config.taskQueue);
  } finally {
    await connection.close();
  }
}

const temporalDependencies: EvaluationWorkerDependencies = {
  connect: connectWorker,
  initializeFreshNamespace,
  createPopulation,
  startHealthServer,
  watch: () => {
    endWhenHung({ name: "Evaluation BPMN Worker", repeated: "Temporal repeats what it had taken." });
  },
  writeLine: (line) => { process.stderr.write(line); },
};
