/**
 * How long users' inputs wait while many Timer starts fire at one instant, run in hosted CI only: 300 firings begin together,
 * and meanwhile ten instances start and ten throw a Signal, one input after the other. The line it prints is its result; it
 * fails only when something is not answered or refused. The file has a server and a Worker to itself.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";

import { PopulationClient, ProcessClient, Scheduling, type HostConfig, type JsonValue } from "@bpmn-lean/temporal-host/client";
import { timerFiringWorkflowType, type CommandAnswer } from "@bpmn-lean/temporal-host/host";
import { chainHistories, createCachedLocalEnvironment, type RunHistoryEvent } from "@bpmn-lean/temporal-host/testing";
import { createHostWorker, type HostWorker } from "@bpmn-lean/temporal-host/worker";

import { receiver } from "./fixtures/closed-receiver.ts";
import { everyMs, nightly } from "./fixtures/nightly.ts";
import { Order, orderInstances, orderProgram } from "./fixtures/order-burst.ts";

const { populationIngressWorkflowId } = await import(new URL("../dist/population-address.js", import.meta.url).href) as
  typeof import("../src/population-address.ts");

const taskQueue = "bpmn-lean-crowded-firings-test";
const config: HostConfig = { scheduling: Scheduling.Durable, effectStartToCloseMs: 10_000, historyEventBudget: null };
const [processes, firingsPerProcess, inputsOfAKind, quietInputs] = [10, 30, 10, 3];
/** How long the crowd and the inputs may take in all, within the lane's 180 s for a test. */
const crowdMs = 130_000;

let environment: TestWorkflowEnvironment;
let worker: HostWorker;
let running: Promise<void>;

before(async () => {
  environment = await createCachedLocalEnvironment({
    identity: taskQueue, downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)),
  });
  worker = await createHostWorker({ connection: environment.nativeConnection, taskQueue, scriptTimeoutMs: 1_000, effects: [] });
  running = worker.run();
});

after(async () => {
  worker.shutdown();
  await running;
  await environment.teardown();
});

const timeOf = ({ eventTime }: RunHistoryEvent): number => Number(String(eventTime?.seconds ?? 0)) * 1_000 + (eventTime?.nanos ?? 0) / 1_000_000;
const sorted = (numbers: readonly number[]): readonly number[] => numbers.toSorted((one, other) => one - other);
const median = (numbers: readonly number[]): number => Math.round(sorted(numbers)[Math.floor(numbers.length / 2)] ?? NaN);
const longest = (numbers: readonly number[]): number => Math.round(Math.max(0, ...numbers));

test("ten starts and ten Signal throws are answered while 300 Timer starts fire at once", async (t) => {
  const population = `firings-${randomUUID()}`;
  const [ingress, client] = [new PopulationClient(environment.client, taskQueue, population, config), new ProcessClient(environment.client, taskQueue)];
  const deploy = async (name: string, program: JsonValue) => {
    const deployed = await ingress.registerDeployment({ deploymentRequestId: name, digest: name, program });
    return "deploymentId" in deployed ? deployed : assert.fail(deployed.refused);
  };
  const [orders, throwers] = [await orderProgram(Order.Recalled), receiver];
  const [ordersId, throwersId] = [(await deploy("orders", orders)).deploymentId, (await deploy("throwers", throwers)).deploymentId];
  const nights: Awaited<ReturnType<typeof deploy>>[] = [];
  for (let index = 0; index < processes; index += 1) nights.push(await deploy(`nightly ${String(index)}`, await nightly(index, firingsPerProcess)));

  const run = randomUUID();
  const started: string[] = [];
  const throwerOf = (index: number) => ({ id: `thrower-${String(index)}-${run}`, instanceId: `Thrower_${String(index)}` });
  const start = async (id: string, program: JsonValue, deploymentId: number, stimulus: JsonValue) => {
    started.push(id);
    const { outcome, code } = await client.start({ workflowId: id, program, config, population: { population, deploymentId }, start: stimulus });
    assert.equal(outcome, "committed", String(code));
  };
  const inputs = quietInputs + inputsOfAKind;
  for (let index = 0; index < inputs; index += 1) {
    const { id, instanceId } = throwerOf(index);
    await start(id, throwers, throwersId, { kind: "start", commandId: "start", instanceId, variables: [] });
  }
  const orderStarts = orderInstances(0, inputs);
  const startOrder = (index: number) => start(`order-${String(index)}-${run}`, orders, ordersId, orderStarts[index]!.start);
  const throwSignal = async (index: number) => {
    const { id, instanceId } = throwerOf(index);
    const { outcome, code } = await client.deliver(id, { kind: "deliver", commandId: "deliver-first",
      occurrence: { processInstanceId: instanceId, elementId: "First", activation: 1 }, trigger: { kind: "message", channel: { kind: "directMessage", messageId: "N" } } });
    assert.equal(outcome, "committed", String(code));
  };
  type Measured = Readonly<{ kind: "start" | "throw"; ms: number; during: boolean }>;
  /** The input without an answer yet, and whether no other shall begin. */
  let open: Readonly<{ kind: string; at: number }> | null = null;
  let over = false;
  /** One start and one throw for each of `indices`, each input after the answer of the last. */
  const measure = async (indices: readonly number[], into: Measured[], crowded: () => boolean) => {
    for (const index of indices) {
      for (const [kind, input] of [["start", startOrder], ["throw", throwSignal]] as const) {
        if (over) return;
        const [at, during] = [performance.now(), crowded()];
        open = { kind, at };
        await input(index);
        open = null;
        into.push({ kind, ms: performance.now() - at, during });
      }
    }
  };
  const quiet: Measured[] = [];
  const crowded: Measured[] = [];
  await measure(Array.from({ length: quietInputs }, (_, index) => index), quiet, () => false);

  const firings = nights.flatMap(({ deploymentId, deployedAtMs }, index) => Array.from({ length: firingsPerProcess }, (_, occurrence) => ({
    workflowId: `firing-${String(index)}-${String(occurrence)}-${run}`,
    args: [{ population, config, deploymentId, startEvent: "Start", dueMs: deployedAtMs + (occurrence + 1) * everyMs }] })));
  // Every occurrence is past, so none of the firings, which begin together, is refused as early.
  await new Promise((resolve) => setTimeout(resolve, Math.max(0, Math.max(...nights.map(({ deployedAtMs }) => deployedAtMs)) + firingsPerProcess * everyMs + 500 - Date.now())));
  const kinds = new Map<string, number>();
  const answeredAfter: number[] = [];
  const begun = performance.now();
  const fired = Promise.all(firings.map(async ({ workflowId, args }) => {
    try {
      const handle = await environment.client.workflow.start(timerFiringWorkflowType, { workflowId, taskQueue, args });
      const { resolution } = await handle.result() as CommandAnswer;
      answeredAfter.push(performance.now() - begun);
      const { kind } = resolution as { readonly kind: string };
      kinds.set(kind, (kinds.get(kind) ?? 0) + 1);
    } catch (error) {
      const said = error instanceof Error ? `${error.message}: ${String(error.cause)}` : String(error);
      kinds.set(said, (kinds.get(said) ?? 0) + 1);
    }
  }));
  let failure: unknown = null;
  // A second gives the crowd the lead, as Schedules would have it at the hour.
  const measured = new Promise((resolve) => setTimeout(resolve, 1_000))
    .then(() => measure(Array.from({ length: inputsOfAKind }, (_, index) => quietInputs + index), crowded, () => answeredAfter.length < firings.length))
    .catch((error: unknown) => { failure = error; });
  try {
    let limit: NodeJS.Timeout | undefined;
    await Promise.race([Promise.all([fired, measured]), new Promise((resolve) => { limit = setTimeout(resolve, crowdMs); })]);
    clearTimeout(limit);
    over = true;
    const left = open as Readonly<{ kind: string; at: number }> | null;
    const unanswered = left === null ? "none left open" : `one ${left.kind} without an answer for ${String(Math.round(performance.now() - left.at))} ms`;
    const firingsMs = longest(answeredAfter);
    const told = (what: string, all: readonly Measured[]) => (["start", "throw"] as const).map((kind) => {
      const times = all.filter((input) => input.kind === kind).map(({ ms }) => ms);
      return `${String(times.length)} ${kind}s ${what} median ${String(median(times))} ms, longest ${String(longest(times))} ms`;
    }).join("; ");
    const waits: number[] = [];
    for (const id of started.slice(inputs + quietInputs)) {
      for (const { events } of await chainHistories(environment.client, id)) {
        const scheduled = new Map(events.filter((event) => event.activityTaskScheduledEventAttributes != null).map((event) => [String(event.eventId), timeOf(event)]));
        for (const event of events) {
          const from = scheduled.get(String(event.activityTaskStartedEventAttributes?.scheduledEventId));
          if (from !== undefined) waits.push(timeOf(event) - from);
        }
      }
    }
    t.diagnostic(`firings: ${String(answeredAfter.length)} of ${String(firings.length)} answered in ${String(firingsMs)} ms, ${JSON.stringify([...kinds])}; ` +
      `${told("before the crowd", quiet)}; ${told("beside it", crowded)}, ${unanswered}, ${String(crowded.filter(({ during }) => during).length)} of ${String(crowded.length)} begun while firings were open; ` +
      `the Activities of those started beside it waited for a place at most ${String(longest(waits))} ms`);
    if (failure !== null) throw failure;
    assert.deepEqual({ inputs: crowded.length, firings: [...kinds] }, { inputs: 2 * inputsOfAKind, firings: [["fanOut", firings.length]] });
  } finally {
    // The ingress first: its end fails the Updates it holds, so what still waits settles.
    await environment.client.workflow.getHandle(populationIngressWorkflowId(population)).terminate("the crowd is over").catch(() => undefined);
    await Promise.all([...firings.map(({ workflowId }) => workflowId), ...started]
      .map((id) => environment.client.workflow.getHandle(id).terminate("the crowd is over").catch(() => undefined)));
    await Promise.all([fired, measured]);
  }
});
