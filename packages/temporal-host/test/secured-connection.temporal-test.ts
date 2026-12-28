/**
 * Every process of the project reaches a server by TLS, with a client certificate and an API key, and is told no by one that knows
 * none of the three: the engine Worker and both of its commands, a process of handlers, and the platform's client. The settings
 * stand in the environment, as an operator gives them, and the server is a development server behind a door of the test's own
 * (`fixtures/secured-server.ts`), so what a real server's own TLS and authorizer do is not shown. The refusals before anything
 * connects shows `temporal-server.test.ts`.
 */
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { randomUUID } from "node:crypto";
import { once } from "node:events";
import { writeFile } from "node:fs/promises";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";

import { Scheduling, createHostClientRuntime, readTemporalTls, type JsonValue } from "@bpmn-lean/temporal-host/host";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";

import { completeTask, instanceId } from "./fixtures/capacity-journey.ts";
import { exampleModel, orderOf } from "./fixtures/example-worker.ts";
import { hasUserTask, probe, until } from "./fixtures/live-instance.ts";
import { securedServer, type SecuredServer } from "./fixtures/secured-server.ts";
import { certifiedName, testCertificates, type TestCertificates } from "./fixtures/test-certificates.ts";

/** Each process ends itself after this long, should this test no longer be there to end it. */
const ownDeadline = "data:text/javascript,setTimeout(() => process.exit(70), 120000).unref()";
const engineWorker = fileURLToPath(new URL("../dist/evaluation-worker-main.js", import.meta.url));
const exampleWorker = fileURLToPath(new URL("../../../examples/effect-worker/dist/main.js", import.meta.url));
const apiKey = `key-${randomUUID()}`;
const [namespace, queue] = [`secured-${randomUUID()}`, "secured"];
const population = ["--effect-start-to-close-ms", "30000"];

let environment: TestWorkflowEnvironment;
let certificates: TestCertificates;
let server: SecuredServer;
/** The settings of a process that the server knows, for an engine Worker complete. */
let known: Record<string, string>;
let stranger: { readonly apiKeyFile: string };

before(async () => {
  certificates = await testCertificates();
  environment = await createCachedLocalEnvironment({ identity: "secured-connection",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
  server = await securedServer(environment.address, certificates, apiKey);
  const apiKeyFile = path.join(certificates.directory, "api-key");
  await writeFile(apiKeyFile, `${apiKey}\n`);
  stranger = { apiKeyFile: path.join(certificates.directory, "other-api-key") };
  await writeFile(stranger.apiKeyFile, `other-${apiKey}\n`);
  known = {
    BPMN_TEMPORAL_ADDRESS: server.address, BPMN_TEMPORAL_TLS: "on", BPMN_TEMPORAL_TLS_CA_FILE: certificates.authority.certFile,
    BPMN_TEMPORAL_TLS_SERVER_NAME: certifiedName, BPMN_TEMPORAL_TLS_CERT_FILE: certificates.client.certFile,
    BPMN_TEMPORAL_TLS_KEY_FILE: certificates.client.keyFile, BPMN_TEMPORAL_API_KEY_FILE: apiKeyFile,
    BPMN_TEMPORAL_NAMESPACE: namespace, BPMN_TEMPORAL_TASK_QUEUE: queue, BPMN_WORKER_IDENTITY: "secured", BPMN_WORKER_HEALTH_PORT: "18233",
    BPMN_WORKER_SCRIPT_TIMEOUT_MS: "1000", BPMN_WORKER_EFFECTS_JSON: JSON.stringify([{ ...probe, result: { kind: "success", localPatch: [] } }]),
  };
}, { timeout: 60_000 });
after(async () => {
  await server?.end();
  await environment?.teardown();
  await certificates?.end();
}, { timeout: 60_000 });

const without = (settings: Record<string, string>, ...names: readonly string[]): Record<string, string> =>
  Object.fromEntries(Object.entries(settings).filter(([name]) => !names.includes(name)));

/** A process of `main` with nothing but `settings` in its environment. */
function started(main: string, settings: Record<string, string>, ...args: readonly string[]) {
  const child = spawn(process.execPath, ["--import", ownDeadline, main, ...args], { env: { PATH: process.env["PATH"], ...settings }, stdio: ["ignore", "pipe", "pipe"] });
  let said = "";
  for (const stream of [child.stdout, child.stderr]) stream.setEncoding("utf8").on("data", (text: string) => { said += text; });
  const ended = once(child, "close") as Promise<[number | null, NodeJS.Signals | null]>;
  return {
    /** Its exit code and whatever it said, never with an API key in it. */
    ended: async (): Promise<readonly [number | null, string]> => {
      const [code] = await ended;
      assert.equal(said.includes(apiKey), false, "it said an API key");
      return [code, said.slice(-6_000)];
    },
    stop: () => { child.kill("SIGTERM"); },
    end: async () => {
      if (child.exitCode === null && child.signalCode === null) child.kill("SIGKILL");
      await ended;
    },
  };
}

const clientOf = (settings: Record<string, string>) => createHostClientRuntime({ address: server.address, tls: readTemporalTls(settings, "BPMN_TEMPORAL_"),
  namespace, taskQueue: queue, connectTimeoutMs: 5_000 });

test("the commands, the engine Worker, a process of handlers and the client bring an instance to its end by a secured connection", { timeout: 110_000 }, async () => {
  assert.deepEqual(await started(engineWorker, known, "initialize-fresh-namespace", "--retention-seconds", "86400", ...population).ended(), [0, ""]);
  assert.deepEqual(await started(engineWorker, { ...known, BPMN_TEMPORAL_TASK_QUEUE: "second" }, "create-population", ...population).ended(), [0, ""]);

  const engine = started(engineWorker, known);
  // Without a CA file, a process trusts what Node does.
  const handlers = started(exampleWorker, { ...without(known, "BPMN_TEMPORAL_TLS_CA_FILE"), NODE_EXTRA_CA_CERTS: certificates.authority.certFile });
  const client = clientOf(known);
  try {
    const workflowId = `secured-${randomUUID()}`;
    const begun = await client.processes.start({ workflowId, program: await exampleModel(),
      config: { scheduling: Scheduling.Durable, effectStartToCloseMs: 30_000, historyEventBudget: null },
      start: { kind: "start", commandId: "start", instanceId, variables: orderOf("4711", "valid") } satisfies JsonValue });
    assert.equal(begun.outcome, "committed");
    await until("the charged card", () => client.processes.hostView(workflowId), hasUserTask("Done"));
    assert.equal((await client.processes.command(workflowId, completeTask("done", "Done", 1))).outcome, "committed");
    assert.equal((await client.processes.hostView(workflowId)).view?.status, "completed");
    for (const method of ["PollWorkflowTaskQueue", "PollActivityTaskQueue"]) {
      assert.ok(server.passed.has(`/temporal.api.workflowservice.v1.WorkflowService/${method}`), `${method} went another way: ${[...server.passed.keys()].join()}`);
    }
    for (const worker of [engine, handlers]) worker.stop();
    for (const worker of [engine, handlers]) {
      const [code, said] = await worker.ended();
      assert.equal(code, 0, said);
    }
  } catch (error) {
    for (const worker of [engine, handlers]) await worker.end();
    throw new Error(`the engine Worker said: ${(await engine.ended())[1]}\nand the handlers': ${(await handlers.ended())[1]}`, { cause: error });
  } finally {
    for (const worker of [engine, handlers]) await worker.end();
    await client.close();
  }
});

test("a server that is not the one expected, or that does not know the caller, ends the Worker and fails the client, and nobody is shown a key", { timeout: 110_000 }, async (context) => {
  for (const [what, settings, says] of [
    ["another CA", { ...known, BPMN_TEMPORAL_TLS_CA_FILE: certificates.stranger.certFile }, null],
    ["another name", { ...known, BPMN_TEMPORAL_TLS_SERVER_NAME: "other.test" }, null],
    ["no client certificate", without(known, "BPMN_TEMPORAL_TLS_CERT_FILE", "BPMN_TEMPORAL_TLS_KEY_FILE"), null],
    ["another API key", { ...known, BPMN_TEMPORAL_API_KEY_FILE: stranger.apiKeyFile }, /unauthorized/u],
    ["no TLS", { ...without(known, ...Object.keys(known).filter((name) => /_TLS_|API_KEY/u.test(name))), BPMN_TEMPORAL_TLS: "off" }, null],
  ] as const) {
    const began = performance.now();
    const [code, said] = await started(engineWorker, settings, "create-population", ...population).ended();
    context.diagnostic(`${what}: ${String(Math.round(performance.now() - began))} ms: ${said.trim().slice(0, 400)}`);
    assert.equal(code, 1, `${what}: ${said}`);
    assert.match(said, /^Evaluation BPMN Worker failed: Temporal at 127\.0\.0\.1:\d+ is unreachable or refuses this connection: /u);
    if (says !== null) assert.match(said, says);
    const client = clientOf(settings);
    try {
      await assert.rejects(client.ensureConnected(), what);
    } finally {
      await client.close();
    }
  }
});
