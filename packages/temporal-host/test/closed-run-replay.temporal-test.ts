/**
 * A measurement, on a branch that never lands: what it costs to ask an earlier Run of a chain, closed since, for its
 * publication, and what a Worker does when the replay behind that Query fails. It prints its figures as `MEASURE` lines and
 * asserts only that it measured what it says. It is the gate of the design by which a reader who is behind walks back to the
 * Run that holds the revision it wants (its slice 1).
 *
 * Slice 1 stops, and is compared again with storing each Run's batches where no Worker is needed, if one of these shows:
 *
 * - `page.repeated` has a median above 2,000 ms for either Run. A Run has up to 15 pages and each is read twice, for the
 *   execution and for the occurrences, so its history would take a minute or more, and that of 1,000 Runs most of a day.
 * - `page.first` or any `page.repeated` is above 5,000 ms, half of the 10 s the recovery worker gives one item.
 * - `failure.normal` says that the Worker stopped or no longer served another chain: one unreadable Run would then take the
 *   live ones with it.
 *
 * `failure.timeout` does not stop slice 1 by itself: that a timed-out replay may stop the Worker is TD-008. If it does, the
 * longer pauses between the recovery worker's attempts must land before the walk does. `argument.large` stops nothing: it
 * sets how many Runs one call may walk.
 *
 * The time-out is provoked by load, not by an option of the SDK: a step that takes some seconds alone is replayed while other
 * processes hold every processor. Where the machine is too fast for that, the line says so.
 */
import assert from "node:assert/strict";
import { spawn, type ChildProcess } from "node:child_process";
import { randomUUID } from "node:crypto";
import { cpus } from "node:os";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { DefaultLogger, Runtime, Worker, type WorkerOptions } from "@temporalio/worker";

import { PageKind, ProcessClient, Scheduling, type HostConfig, type JsonValue, type PublicationPage } from "@bpmn-lean/temporal-host/client";
import { chainCapacity } from "@bpmn-lean/temporal-host/host";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { createHostActivities, loadWorkflowBundle } from "@bpmn-lean/temporal-host/worker";

import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { completeTask, continuationCase, instanceId, scenarioProgram } from "./fixtures/capacity-journey.ts";
import { flows, user } from "./fixtures/service-tasks.ts";

const projectRoot = new URL("../../../", import.meta.url);
const queue = "bpmn-lean-closed-run-replay";
/** What the program of the chain whose replay is to fail contains, and no other payload does. */
const unreadableMark = "UnreadableReplay";
const config = (historyEventBudget: number | null): HostConfig =>
  ({ scheduling: Scheduling.External, effectStartToCloseMs: 10_000, historyEventBudget });
const start: JsonValue = { kind: "start", commandId: "start", instanceId, variables: [] };

const measure = (name: string, figures: Readonly<Record<string, unknown>>): void => {
  console.log(`MEASURE ${name} ${JSON.stringify(figures)}`);
};
const rounded = (ms: number): number => Math.round(ms * 10) / 10;
async function timed<T>(work: () => Promise<T>): Promise<Readonly<{ ms: number; value: T }>> {
  const from = performance.now();
  const value = await work();
  return { ms: rounded(performance.now() - from), value };
}
const spread = (all: readonly number[]) => {
  const sorted = [...all].sort((left, right) => left - right);
  return { n: sorted.length, min: sorted[0], median: sorted[Math.floor(sorted.length / 2)], max: sorted.at(-1) };
};
/** What `work` comes to within `ms`: its value, its failure by name and message, or that it did not settle. */
async function within(ms: number, work: () => Promise<unknown>): Promise<Readonly<{ ms: number; came: string }>> {
  let timer: NodeJS.Timeout | undefined;
  const { ms: took, value } = await timed(() => Promise.race([
    work().then(() => "an answer", (error: unknown) => error instanceof Error ? `${error.name}: ${error.message}`.slice(0, 200) : String(error)),
    new Promise<string>((resolve) => { timer = setTimeout(() => { resolve("nothing in time"); }, ms); }),
  ]));
  clearTimeout(timer);
  return { ms: took, came: value };
}

/**
 * A Process that comes back to its User Task `T` each time that is completed, by way of `steps` Tasks without work, and ends
 * by the Message `Stop`, which nobody sends. With none a completion publishes about 1.3 KB, with 50 about 20 KB.
 */
function looping(steps: number, key = "P"): Promise<JsonValue> {
  const passed = Array.from({ length: steps }, (_, index) => `N${String(index)}`);
  const way = ["Again", "T", ...passed, "Again"];
  return wireProgram("message", ["Stop"], [`<bpmn:exclusiveGateway id="Again"/>`, user("T"), ...passed.map((id) => `<bpmn:task id="${id}"/>`),
    `<bpmn:boundaryEvent id="Out" attachedToRef="T"><bpmn:messageEventDefinition id="OutD" messageRef="Stop"/></bpmn:boundaryEvent>`,
    flows(["Start", "Again"], ["Out", "End"], ...way.slice(1).map((to, index) => [way[index]!, to] as const))].join(""), null, { key });
}

let environment: TestWorkflowEnvironment;
let client: ProcessClient;
/** What the SDK logged at WARN or above, for the failures. */
const logged: string[] = [];

/** A Worker of its own cache, and how `run` settled. */
async function serving(options: Partial<WorkerOptions> = {}) {
  const worker = await Worker.create({ connection: environment.nativeConnection, taskQueue: queue, workflowBundle: await loadWorkflowBundle(),
    activities: { ...createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 }) }, ...options });
  let ended: string | null = null;
  const running = worker.run().then(() => { ended = "ended"; }, (error: unknown) => { ended = `failed: ${String(error).slice(0, 200)}`; });
  return {
    worker,
    state: () => ({ state: worker.getState(), run: ended ?? "running" }),
    stop: async () => {
      if (worker.getState() === "RUNNING") worker.shutdown();
      await running;
    },
  };
}

interface ClosedRun { readonly id: string; readonly runId: string; readonly events: number; readonly bytes: number }
const chains = {} as { events: ClosedRun; batches: ClosedRun; unreadable: ClosedRun; heavy: ClosedRun; small: string; large: string };

const runOf = (id: string, runId?: string) => environment.client.workflow.getHandle(id, runId);
const pageOf = ({ id, runId }: Pick<ClosedRun, "id" | "runId">, afterRevision: number): Promise<PublicationPage> =>
  runOf(id, runId).query<PublicationPage, [number, number]>("publication", afterRevision, 100);
const committedStart = async (id: string, program: JsonValue, budget: number | null): Promise<string> => {
  assert.equal((await client.start({ workflowId: id, program, config: config(budget), start })).outcome, "committed");
  return (await runOf(id).describe()).runId;
};

/** A chain of `program` whose User Task is completed, one Update at a time, until its first Run continued as new. */
async function firstRunFilled(id: string, program: JsonValue, budget: number | null = null): Promise<ClosedRun> {
  const stop = Date.now() + 150_000;
  const runId = await committedStart(id, program, budget);
  const closed = async () => (await runOf(id, runId).describe()).status.name !== "RUNNING";
  for (let activation = 1; ;) {
    if (Date.now() > stop) throw new Error(`the first Run of ${id} still runs after ${String(activation)} completions`);
    // A Run that is due to continue takes no Update for a moment, which the client throws.
    const answer = await client.command(id, completeTask(`c-${String(activation)}`, "T", activation)).catch(() => null);
    if (answer?.outcome === "committed") activation += 1;
    if ((answer?.outcome !== "committed" || activation % 25 === 0 || budget !== null) && await closed()) break;
    if (answer?.outcome !== "committed") await new Promise((resolve) => setTimeout(resolve, 50));
  }
  const { historyLength, historySize, status } = await runOf(id, runId).describe();
  assert.equal(status.name, "CONTINUED_AS_NEW");
  return { id, runId, events: historyLength, bytes: historySize ?? 0 };
}

const firstEvent = async (id: string, runId: string, maximumPageSize: number) => {
  const { history } = await environment.client.workflowService.getWorkflowExecutionHistory({
    namespace: environment.client.options.namespace, execution: { workflowId: id, runId }, maximumPageSize });
  const started = history?.events?.[0]?.workflowExecutionStartedEventAttributes;
  assert.ok(started != null);
  return { events: history?.events?.length ?? 0, argumentBytes: started.input?.payloads?.[0]?.data?.length ?? 0 };
};

before(async () => {
  // Core, which stops a Worker, logs past this logger unless it is told to forward.
  Runtime.install({ telemetryOptions: { logging: { filter: "WARN", forward: {} } }, logger: new DefaultLogger("WARN", ({ level, message, meta }) => {
    const cause = meta?.["error"];
    logged.push(`${level} ${message}${cause === undefined ? "" : ` | ${String(cause)}`}`.replaceAll("\n", " ").slice(0, 300));
  }) });
  environment = await createCachedLocalEnvironment({
    identity: queue, downloadDirectory: fileURLToPath(new URL(".cache/temporal-cli/", projectRoot)),
  });
  client = new ProcessClient(environment.client, queue);
  measure("machine", { processor: cpus()[0]?.model, processors: cpus().length, node: process.version });
}, { timeout: 60_000 });

after(async () => { await environment.teardown(); });

test("the chains", { timeout: 200_000 }, async () => {
  const host = await serving();
  const id = (label: string): string => `closed-run-${label}-${randomUUID()}`;
  // Alone, so that its step has the processor: the start is refused for its batch, which closes the Run.
  const heavy = id("heavy");
  const refused = await timed(async () => client.start({ workflowId: heavy, config: config(null),
    program: await scenarioProgram("scenarios/open-rows/cycle-compositions/automatic-loop-tail.bpmn"),
    start: { ...start as object, variables: [["limit", 33_332], ["n", 0], ["tail", 1]].map(([name, value]) => ({ name, value: { kind: "integer", value } })) } as JsonValue }));
  assert.equal(refused.value.code, "host.capacity.publicationBatch");
  const closed = await runOf(heavy).describe();
  chains.heavy = { id: heavy, runId: closed.runId, events: closed.historyLength, bytes: closed.historySize ?? 0 };

  chains.small = id("small");
  await committedStart(chains.small, await looping(0), null);
  chains.large = id("large");
  const { program, inputs, last } = await continuationCase();
  assert.equal((await client.start({ workflowId: chains.large, program, config: config(1), start: inputs[0]! })).outcome, "committed");
  for (const stimulus of [...inputs.slice(1), last(0)]) {
    for (const stop = Date.now() + 30_000; ;) {
      const answer = await client.command(chains.large, stimulus).catch(() => null);
      if (answer?.outcome === "committed") break;
      if (Date.now() > stop) throw new Error(`the large chain refused an input: ${JSON.stringify(answer)}`);
      await new Promise((resolve) => setTimeout(resolve, 50));
    }
  }
  chains.unreadable = await firstRunFilled(id("unreadable"), await looping(0, unreadableMark), 1);
  const filled = await timed(async () => Promise.all([
    looping(0).then((looped) => firstRunFilled(id("events"), looped)),
    looping(50).then((looped) => firstRunFilled(id("batches"), looped)),
  ]));
  [chains.events, chains.batches] = filled.value;
  await host.stop();
  measure("setup", { heavyStartMs: refused.ms, fillMs: filled.ms });
});

test("a page of a closed Run, first on a Worker that does not hold it and then again", { timeout: 150_000 }, async () => {
  const host = await serving();
  try {
    // Another chain first, so that the Worker's own start is not counted.
    await pageOf({ id: chains.small, runId: (await runOf(chains.small).describe()).runId }, 0);
    for (const name of ["events", "batches"] as const) {
      const run = chains[name];
      const held = host.worker.getStatus().numCachedWorkflows;
      const first = await timed(() => pageOf(run, 0));
      assert.ok(first.value.kind === PageKind.Available && first.value.execution[0]?.fromRevision === 0);
      const repeated: number[] = [];
      for (let again = 0; again < 5; again += 1) repeated.push((await timed(() => pageOf(run, 0))).ms);
      // The rest of the Run's pages, for at most 30 s.
      const rest: number[] = [];
      let through = first.value.execution.at(-1)!.throughRevision;
      const { headRevision } = first.value;
      for (const stop = Date.now() + 30_000; through < headRevision && Date.now() < stop;) {
        const { ms, value } = await timed(() => pageOf(run, through));
        assert.ok(value.kind === PageKind.Available && value.execution.length > 0);
        rest.push(ms);
        through = value.execution.at(-1)!.throughRevision;
      }
      const common = { run: name, events: run.events, historyBytes: run.bytes };
      measure("page.first", { ...common, ms: first.ms, inputs: first.value.execution.length, pageBytes: JSON.stringify(first.value).length });
      measure("page.repeated", { ...common, ...spread(repeated) });
      measure("page.rest", { ...common, ...spread(rest), whole: through === headRevision });
      measure("page.cache", { ...common, heldBefore: held, heldAfter: host.worker.getStatus().numCachedWorkflows });
    }
  } finally {
    await host.stop();
  }
});

test("whether a repeated Query replays: the payloads the Worker decodes for each", { timeout: 60_000 }, async () => {
  let decoded = 0;
  const host = await serving({ dataConverter: { payloadCodecs: [{
    encode: async (payloads) => payloads,
    decode: async (payloads) => { decoded += payloads.length; return payloads; },
  }] } });
  try {
    for (const name of ["events", "batches"] as const) {
      const each: number[] = [];
      for (let time = 0; time < 3; time += 1) {
        decoded = 0;
        await pageOf(chains[name], 0);
        each.push(decoded);
      }
      measure("page.decoded", { run: name, payloads: each });
    }
  } finally {
    await host.stop();
  }
});

test("the first Event of a Run, with a large argument and with a small one", { timeout: 60_000 }, async () => {
  const small = (await runOf(chains.events.id).describe()).runId;
  const large = await (async () => {
    for (const stop = Date.now() + 20_000; Date.now() < stop;) {
      const { runId } = await runOf(chains.large).describe();
      if ((await firstEvent(chains.large, runId, 1)).argumentBytes > 0.9 * chainCapacity.continuationBytes) return runId;
      await new Promise((resolve) => setTimeout(resolve, 100));
    }
    throw new Error("no Run of the large chain began with a large argument");
  })();
  for (const [name, id, runId] of [["large", chains.large, large], ["small", chains.events.id, small]] as const) {
    for (const pageSize of [1, 4]) {
      const first = await timed(() => firstEvent(id, runId, pageSize));
      const repeated: number[] = [];
      for (let again = 0; again < 30; again += 1) repeated.push((await timed(() => firstEvent(id, runId, pageSize))).ms);
      measure(`argument.${name}`, { pageSize, ...first.value, firstMs: first.ms, ...spread(repeated) });
    }
  }
});

/** Whether the Worker still serves a chain that has nothing wrong. */
async function servesOthers(): Promise<Readonly<{ query: string; command: string }>> {
  const { runId } = await runOf(chains.small).describe();
  const query = await within(20_000, () => pageOf({ id: chains.small, runId }, 0));
  // A command the kernel refuses takes a Workflow Task all the same and leaves the chain as it was.
  const command = await within(20_000, () => client.command(chains.small, completeTask("none", "T", 99_999)));
  return { query: `${query.came} (${String(query.ms)} ms)`, command: `${command.came} (${String(command.ms)} ms)` };
}

test("a replay that fails: a payload of the Run that cannot be read", { timeout: 90_000 }, async () => {
  const from = logged.length;
  const host = await serving({ dataConverter: { payloadCodecs: [{
    encode: async (payloads) => payloads,
    decode: async (payloads) => {
      if (payloads.some(({ data }) => data != null && Buffer.from(data).includes(unreadableMark))) throw new Error("this payload cannot be read");
      return payloads;
    },
  }] } });
  try {
    const answers: Awaited<ReturnType<typeof within>>[] = [];
    for (let time = 0; time < 10; time += 1) answers.push(await within(5_000, () => pageOf(chains.unreadable, 0)));
    assert.ok(answers.every(({ came }) => came !== "an answer"), "the replay failed");
    measure("failure.normal", { came: [...new Set(answers.map(({ came }) => came))], ...spread(answers.map(({ ms }) => ms)),
      worker: host.state(), others: await servesOthers(), logged: [...new Set(logged.slice(from))].slice(0, 5) });
  } finally {
    await host.stop();
  }
});

// The last test, since it may take its Worker down.
test("a replay that times out, under load", { timeout: 120_000 }, async () => {
  const host = await serving();
  const load: ChildProcess[] = [];
  try {
    await servesOthers();
    const alone = await within(30_000, () => pageOf(chains.heavy, 0));
    measure("failure.timeout.alone", { ...alone, worker: host.state() });
    const from = logged.length;
    for (let process_ = 0; process_ < 4 * cpus().length; process_ += 1) {
      load.push(spawn(process.execPath, ["-e", "const end = Date.now() + 45_000; while (Date.now() < end);"], { stdio: "ignore" }));
    }
    const underLoad = await within(40_000, () => pageOf(chains.heavy, 0));
    for (const one of load) one.kill("SIGKILL");
    await new Promise((resolve) => setTimeout(resolve, 3_000));
    const said = [...new Set(logged.slice(from))];
    measure("failure.timeout", { ...underLoad, provoked: said.some((line) => /didn't yield|timed out after/u.test(line)),
      worker: host.state(), others: await servesOthers(), logged: said.slice(0, 8) });
  } finally {
    for (const one of load) one.kill("SIGKILL");
    await host.stop();
  }
});
