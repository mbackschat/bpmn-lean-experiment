/**
 * The example Worker (`examples/effect-worker`) as its README starts it: the built `dist/main.js`, a process of its own with its
 * settings in the environment, beside an engine that serves no handler. It finds the engine's steps, goes on after the error it makes on
 * purpose where its last heartbeat stood, answers a business failure, and ends when it is told to.
 */
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { randomUUID } from "node:crypto";
import { once } from "node:events";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";

import { ProcessClient, Scheduling, type JsonValue } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";

import { instanceId } from "./fixtures/capacity-journey.ts";
import { exampleModel, orderOf } from "./fixtures/example-worker.ts";
import { hasUserTask, servedBy, until } from "./fixtures/live-instance.ts";

const bounded = { timeout: 80_000 };
/** The process ends itself after this long, should this test no longer be there to end it. */
const ownDeadline = "data:text/javascript,setTimeout(() => process.exit(70), 70000).unref()";
let environment: TestWorkflowEnvironment;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "example-worker",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

test("the example Worker serves an engine from a process of its own, goes on after its error where it stopped, and ends on SIGTERM", bounded, async () => {
  const queue = `example-${randomUUID()}`;
  const processes = new ProcessClient(environment.client, queue);
  const start = async (order: string, card: string): Promise<string> => {
    const id = `example-${order}-${randomUUID()}`;
    const started = await processes.start({ workflowId: id, program: await exampleModel(),
      config: { scheduling: Scheduling.Durable, effectStartToCloseMs: 30_000, historyEventBudget: null },
      start: { kind: "start", commandId: "start", instanceId, variables: orderOf(order, card) } satisfies JsonValue });
    assert.equal(started.outcome, "committed");
    return id;
  };
  const worker = spawn(process.execPath, ["--import", ownDeadline, fileURLToPath(new URL("../../../examples/effect-worker/dist/main.js", import.meta.url))], {
    env: { PATH: process.env["PATH"], BPMN_TEMPORAL_ADDRESS: environment.address, BPMN_TEMPORAL_TLS: "off", BPMN_TEMPORAL_NAMESPACE: environment.namespace ?? "default",
      BPMN_TEMPORAL_TASK_QUEUE: queue, BPMN_WORKER_IDENTITY: "example-worker" },
    stdio: ["ignore", "pipe", "pipe"],
  });
  // Its output is complete only once its pipes are closed too, which "exit" does not wait for.
  const ended = once(worker, "close");
  let said = "", logged = "";
  worker.stdout.setEncoding("utf8").on("data", (text: string) => { said += text; });
  worker.stderr.setEncoding("utf8").on("data", (text: string) => { logged += text; });
  try {
    await servedBy(environment.nativeConnection, queue, [], async () => {
      const [charged, declined] = [await start("4711", "valid"), await start("4712", "expired")];
      await until("the charged card", () => processes.hostView(charged), hasUserTask("Done"));
      await until("the declined card", () => processes.hostView(declined), hasUserTask("Ask"));
    });
    worker.kill("SIGTERM");
    assert.deepEqual(await ended, [0, null]);
    const printed = [...said.matchAll(/^Report: page (\d) of 4$/gmu)].map(([, page]) => Number(page)).sort((left, right) => left - right);
    assert.deepEqual(printed, [1, 1, 2, 2, 3, 3, 4, 4], "each of the two reports has every page once, though its handler was called twice");
    assert.deepEqual(said.match(/^charged .*$/gmu), ["charged 4711"]);
  } catch (error) {
    throw new Error(`the example Worker said: ${said.slice(-2_000)}\nand logged: ${logged.slice(-4_000)}`, { cause: error });
  } finally {
    if (worker.exitCode === null && worker.signalCode === null) worker.kill("SIGKILL");
    await ended;
  }
});
