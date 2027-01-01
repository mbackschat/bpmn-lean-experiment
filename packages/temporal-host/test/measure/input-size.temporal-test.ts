/**
 * A probe on a branch that is never merged: what inputs of megabytes do to the population's ingress and to an instance on a real server, with the
 * clients as they were (`VERSION=before`) and with those that measure an input before they send it (`VERSION=cured`). Worker, Workflows, ingress,
 * instance and clients are the product's; the job builds each version's shipped sources.
 *
 * Expected, written before the first run:
 *   1. Before: two inputs of 2.1 MB in one Workflow Task make its answer larger than 4,194,304 bytes, the server ends the Workflow at the first attempt, every
 *      caller is told that no answer can be had, and no Message goes through afterwards. Should the server refuse an input of more than 2 MiB
 *      by itself (`limit.blobSize.error` is 2,097,152), which was not found in its source for Updates, three of 1.5 MB show the same.
 *   2. Cured: each is answered `host.capacity.stimulus`, the Workflow's history does not grow by them, and a Message afterwards is delivered.
 *
 * In the cases `behind a small input` the Worker waits before it hands a Task to the Workflow, so that the large ones come together while the small one
 * is under way, as they do behind a slow step. In the others they are sent at once and nothing waits.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import { ServiceError, WorkflowUpdateFailedError, isGrpcServiceError } from "@temporalio/client";
import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker, type WorkerOptions } from "@temporalio/worker";

import { ProcessClient, Scheduling, processInstanceWorkflowId } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";

import type { JsonValue } from "../../src/port.ts";
import { createdPopulation } from "../fixtures/created-population.ts";
import { settlement, text } from "../fixtures/settlement.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { openEngineWorker } = await load("engine-worker") as typeof import("../../src/engine-worker.ts");
const { loadWorkflowBundle, workerParts } = await load("worker") as typeof import("../../src/worker.ts");
const { populationIngressWorkflowId } = await load("population-address") as typeof import("../../src/population-address.ts");
const measuresFirst = "oversized" in (await load("capacity") as object);

const version = process.env["VERSION"] ?? "";
const patienceMs = 12_000;
const slowTaskMs = 1_500;
const sleep = (ms: number): Promise<void> => new Promise((resolve) => setTimeout(resolve, ms));
const reading = (what: string, told: object): void => { console.log(`READING ${version}: ${what} ${JSON.stringify(told)}`); };

/** Makes each Task of `workflowId` that brings a payload wait `pauseMs` before the Workflow sees it. */
const slowed = { workflowId: "", pauseMs: 0 };
let pausing: Promise<void> | undefined;
type Codec = NonNullable<NonNullable<WorkerOptions["dataConverter"]>["payloadCodecs"]>[number];
const codec: Codec = {
  encode: (payloads) => Promise.resolve(payloads),
  async decode(payloads, context) {
    if (slowed.pauseMs > 0 && context?.type === "workflow" && context.workflowId === slowed.workflowId) {
      pausing ??= sleep(slowed.pauseMs).then(() => { setImmediate(() => { pausing = undefined; }); });
      await pausing;
    }
    return payloads;
  },
};

let environment: TestWorkflowEnvironment;
before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "input-size", downloadDirectory: fileURLToPath(new URL("../../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 30_000 });

/** What a call came to, in one line. */
function wordOf(error: unknown): string {
  if (error instanceof WorkflowUpdateFailedError) return `refused by the Workflow: ${error.cause?.message ?? ""}`;
  const cause = error instanceof ServiceError && isGrpcServiceError(error.cause) ? error.cause : error;
  return (isGrpcServiceError(cause) ? `failed: ${String(cause.code)} ${cause.details}` : `failed: ${String(cause)}`).slice(0, 220);
}
async function told(call: () => Promise<object>): Promise<string> {
  const from = performance.now();
  const word = await environment.client.connection.withDeadline(Date.now() + patienceMs, call)
    .then((answer) => `answered ${JSON.stringify(answer).slice(0, 220)}`, wordOf);
  return `${word} (${String(Math.round(performance.now() - from))} ms)`;
}

/** The Workflow's status, how many Events its last Run has, and what the last ones that end or fail something say. */
async function standOf(workflowId: string): Promise<object> {
  const handle = environment.client.workflow.getHandle(workflowId);
  const { status, historyLength } = await handle.describe();
  const { events } = await handle.fetchHistory();
  const ends = (events ?? []).flatMap(({ workflowTaskFailedEventAttributes: failed, workflowExecutionTerminatedEventAttributes: terminated }): object[] =>
    failed ? [{ taskFailed: failed.cause, why: failed.failure?.message?.slice(0, 200) }] : terminated ? [{ terminated: terminated.reason?.slice(0, 200), by: terminated.identity }] : []);
  return { status: status.name, events: historyLength, ends };
}

/** Variables that take about `bytes` together, each text within a value's own bound. */
const filling = (bytes: number): JsonValue[] => Array.from({ length: Math.ceil(bytes / 8_050) }, (_, index) =>
  ({ name: `v${String(index).padStart(4, "0")}`, value: text("x".repeat(8_000)) }));

interface Shape { readonly what: string; readonly inputs: number; readonly bytes: number; readonly behind: boolean }
const shapes: readonly Shape[] = [
  { what: "two of 2.1 MB behind a small input", inputs: 2, bytes: 2_100_000, behind: true },
  { what: "three of 2.1 MB at once", inputs: 3, bytes: 2_100_000, behind: false },
  { what: "three of 1.5 MB behind a small input", inputs: 3, bytes: 1_500_000, behind: true },
];

/** One population with one waiting instance; `receiver` gets the inputs of `shape`, then a Message of ordinary size goes to the instance. */
async function probe(receiver: "ingress" | "instance", { what, inputs, bytes, behind }: Shape): Promise<void> {
  const name = `size-${randomUUID()}`;
  const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
  const model = await settlement("");
  slowed.pauseMs = 0;
  const { engine, waiting } = workerParts({ taskQueue: name, effects: [], scriptTimeoutMs: 1_000 });
  const connection = environment.nativeConnection;
  const serving = await openEngineWorker({ connection, ...engine, workflowBundle: await loadWorkflowBundle(), dataConverter: { payloadCodecs: [codec] } }) as unknown as Worker;
  const answering = await Worker.create({ connection, ...waiting });
  await serving.runUntil(answering.runUntil(async () => {
    const population = await createdPopulation(environment.client, name, name, config);
    const deployed = await population.registerDeployment({ deploymentRequestId: "0", label: null, digest: "0", program: model.program });
    assert.equal("deploymentId" in deployed && deployed.deploymentId, 1, JSON.stringify(deployed));
    const processes = new ProcessClient(environment.client, name);
    const instance = processInstanceWorkflowId(name, "i");
    const started = await processes.start({ workflowId: instance, program: model.program, config, population: { population: name, deploymentId: 1 },
      start: { kind: "start", commandId: "start-i", instanceId: "i", variables: model.variables("R") } });
    assert.equal(started.outcome, "committed");

    const workflowId = receiver === "ingress" ? populationIngressWorkflowId(name) : instance;
    const send = (id: string, variables: readonly JsonValue[]): Promise<object> => receiver === "ingress"
      ? population.command("publish", { ...model.publication(id, 1, "nobody"), variables: [...variables] })
      : processes.command(instance, { kind: "command", commandId: id, occurrence: { processInstanceId: "i", elementId: "Nothing", activation: 1 },
        action: { kind: "completeUserTask", values: [...variables] } });
    const large = filling(bytes);
    const earlier = await standOf(workflowId);
    Object.assign(slowed, { workflowId, pauseMs: behind ? slowTaskMs : 0 });
    const small = behind ? told(() => send("small", [])) : null;
    if (behind) await sleep(300);
    const answers = await Promise.all(Array.from({ length: inputs }, (_, at) => told(() => send(`large-${String(at)}`, large))));
    const beside = await small;
    slowed.pauseMs = 0;
    const later = await standOf(workflowId);
    const message = await told(() => population.command("publish", model.publication("after", 1, "R")));
    reading(`${receiver}, ${what}:`, { small: beside, large: answers, earlier, later, aMessageAfterwards: message, theInstanceThen: await standOf(instance) });
  }));
}

for (const shape of shapes) {
  for (const receiver of ["ingress", "instance"] as const) {
    test(`${receiver}: ${shape.what}`, { timeout: 60_000 }, async () => {
      assert.equal(measuresFirst, version === "cured", "the built sources are not the version this part is named after");
      await probe(receiver, shape);
    });
  }
}
