/**
 * A measurement, on a branch that never lands: a Run leaves its publication in its own Event History, as the input of
 * Activities it schedules in the completion that continues it as new and never waits for, and a reader who is behind walks
 * back to that Run and reads them. It is the gate of the design's slice 1. It prints its figures as `MEASURE` lines, and
 * fails where history is lost, doubled or out of order.
 *
 * The design stops, and is compared again with one large Query answer, if one of these shows (`MEASURE stop`):
 *
 * - the record adds more than 250 ms at the median, or 1,000 ms at most, to the first answer after a rollover;
 * - under eight callers without a pause an input waits more than 10 s, or an input is lost, or the chain ends;
 * - reading a Run's record takes more than 100 ms at the median;
 * - a chain does not go on after its Worker was killed at the rollover, or a replay of a captured history fails.
 *
 * No replay is made to time out here: what that does to a Worker is TD-008.
 */
import assert from "node:assert/strict";
import { spawn, type ChildProcess } from "node:child_process";
import { randomUUID } from "node:crypto";
import { cpus } from "node:os";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { DefaultLogger, Runtime, Worker } from "@temporalio/worker";

import { PageKind, ProcessClient, Scheduling, type HostConfig, type JsonValue, type PublicationPage } from "@bpmn-lean/temporal-host/client";
import { canonicalBytes, canonicalJson, chainCapacity } from "@bpmn-lean/temporal-host/host";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { createHostActivities, loadWorkflowBundle, replayHistory } from "@bpmn-lean/temporal-host/worker";

import type { Batch, PublicationRecord } from "../src/publication.ts";
import { completeTask, instanceId, padVariables } from "./fixtures/capacity-journey.ts";
import { loops } from "./fixtures/record-loops.ts";

const projectRoot = new URL("../../../", import.meta.url);
const queue = "bpmn-lean-run-record";
const recordActivity = "keepPublication";
const start: JsonValue = { kind: "start", commandId: "start", instanceId, variables: [] };
const measure = (name: string, figures: Readonly<Record<string, unknown>>): void => { console.log(`MEASURE ${name} ${JSON.stringify(figures)}`); };
const rounded = (ms: number): number => Math.round(ms * 10) / 10;
const spread = (all: readonly number[]) => {
  const sorted = [...all].sort((left, right) => left - right);
  const at = (share: number) => rounded(sorted[Math.min(sorted.length - 1, Math.floor(sorted.length * share))] ?? Number.NaN);
  return { n: sorted.length, min: at(0), median: at(0.5), p90: at(0.9), max: rounded(sorted.at(-1) ?? Number.NaN) };
};
const pause = (ms: number): Promise<void> => new Promise((resolve) => { setTimeout(resolve, ms); });

let environment: TestWorkflowEnvironment;
let client: ProcessClient;
/** How often an Activity that only keeps its input was run after all. */
let ran = 0;
const activities = () => ({
  ...createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 }),
  [recordActivity]: async (): Promise<void> => { ran += 1; },
});

async function serving<T>(work: () => Promise<T>): Promise<T> {
  const worker = await Worker.create({ connection: environment.nativeConnection, taskQueue: queue, workflowBundle: await loadWorkflowBundle(),
    activities: activities() });
  return await worker.runUntil(work);
}

interface Answer { readonly commandId: string; readonly revision: number; readonly ms: number }
interface Chain { readonly id: string; readonly client: ProcessClient; readonly answers: Answer[]; activation: number; sent: number }

async function begun(label: string, program: JsonValue, { record, budget = null, on = client }: {
  readonly record: boolean; readonly budget?: number | null; readonly on?: ProcessClient }): Promise<Chain> {
  const id = `run-record-${label}-${randomUUID()}`;
  const config: HostConfig = { scheduling: Scheduling.External, effectStartToCloseMs: 10_000, historyEventBudget: budget, record };
  const from = performance.now();
  const answer = await on.start({ workflowId: id, program, config, start });
  assert.equal(answer.outcome, "committed", JSON.stringify(answer));
  return { id, client: on, answers: [{ commandId: "start", revision: answer.revision!, ms: performance.now() - from }], activation: 1, sent: 0 };
}

const refusals = new Map<string, number>();
/** Sends one completion until it is answered; a repeat has the same Update ID, so it can commit only once. */
async function completed(chain: Chain, task: string, activation: number, values: readonly JsonValue[] = []): Promise<Answer> {
  chain.sent += 1;
  const commandId = `c-${String(chain.sent)}`;
  const from = performance.now();
  for (;;) {
    const answer = await chain.client.command(chain.id, completeTask(commandId, task, activation, values), commandId).catch((error: unknown) => {
      const name = error instanceof Error ? error.name : String(error);
      refusals.set(name, (refusals.get(name) ?? 0) + 1);
      return null;
    });
    if (answer !== null) {
      assert.equal(answer.outcome, "committed", `${chain.id} ${commandId}: ${JSON.stringify(answer)}`);
      const given = { commandId, revision: answer.revision!, ms: performance.now() - from };
      chain.answers.push(given);
      return given;
    }
    if (performance.now() - from > 60_000) throw new Error(`${commandId} of ${chain.id} had no answer within 60 s`);
    await pause(2);
  }
}
const next = async (chain: Chain, values: readonly JsonValue[] = []): Promise<Answer> => {
  const answer = await completed(chain, "T1", chain.activation, values);
  chain.activation += 1;
  return answer;
};
const currentRun = async (id: string): Promise<string> => (await environment.client.workflow.getHandle(id).describe()).runId;
/** Completes the task until the chain is in another Run and that Run took some inputs, so no rollover falls into a pause. */
async function throughRollover(chain: Chain): Promise<void> {
  const runId = await currentRun(chain.id);
  for (let sent = 1; sent <= 2_000; sent += 1) {
    await next(chain);
    if (sent % 5 === 0 && await currentRun(chain.id) !== runId) return;
  }
  throw new Error(`${chain.id} took 2,000 inputs and did not continue as new`);
}

interface ReadRun { readonly runId: string; readonly base: number; readonly argumentBytes: number; readonly record: PublicationRecord | null; readonly parts: number; readonly bytes: number; readonly ms: number }
const service = () => environment.client.workflowService;
const namespace = (): string => environment.client.options.namespace;
const decoded = (data: Uint8Array): unknown => JSON.parse(Buffer.from(data).toString("utf8"));

/** Where a Run began, and the Run before it. */
async function beginning(id: string, runId: string) {
  const { history } = await service().getWorkflowExecutionHistory({ namespace: namespace(), execution: { workflowId: id, runId }, maximumPageSize: 1 });
  const started = history?.events?.[0]?.workflowExecutionStartedEventAttributes;
  const data = started?.input?.payloads?.[0]?.data;
  assert.ok(started != null && data != null, "a Run begins with its argument");
  const args = decoded(data) as { readonly kind: string; readonly cursor?: { readonly revision: number } };
  return { base: args.kind === "continue" ? args.cursor!.revision : 0, previous: started.continuedExecutionRunId || null, argumentBytes: data.length };
}

/** A closed Run's record, read from its last Event backwards until it reaches the Run's base, as the design's reader does. */
async function recordOf(id: string, runId: string, base: number): Promise<Pick<ReadRun, "record" | "parts" | "bytes" | "ms">> {
  const from = performance.now();
  const parts: PublicationRecord[] = [];
  let bytes = 0;
  let nextPageToken: Uint8Array | undefined;
  do {
    const page = await service().getWorkflowExecutionHistoryReverse({ namespace: namespace(), execution: { workflowId: id, runId }, maximumPageSize: 10,
      ...(nextPageToken === undefined ? {} : { nextPageToken }) });
    for (const { activityTaskScheduledEventAttributes: scheduled } of page.history?.events ?? []) {
      const data = scheduled?.input?.payloads?.[0]?.data;
      if (scheduled?.activityType?.name !== recordActivity || data == null) continue;
      bytes += data.length;
      parts.unshift(decoded(data) as PublicationRecord);
    }
    // The parts stand together before the closing Event, so a Run without one among its last Events left none.
    if (parts.length === 0 || parts[0]?.execution[0]?.fromRevision === base) break;
    nextPageToken = page.nextPageToken?.length ? page.nextPageToken : undefined;
  } while (nextPageToken !== undefined);
  const record = parts.length === 0 ? null
    : { kind: "publicationRecord" as const, execution: parts.flatMap(({ execution }) => execution), occurrences: parts.flatMap(({ occurrences }) => occurrences) };
  return { record, parts: parts.length, bytes, ms: performance.now() - from };
}

/** Every closed Run of the chain, the first one first, by the walk back from the current Run. */
async function walked(id: string): Promise<Readonly<{ current: string; base: number; runs: ReadRun[]; ms: number }>> {
  const from = performance.now();
  const current = await currentRun(id);
  const first = await beginning(id, current);
  const found: (Awaited<ReturnType<typeof beginning>> & { readonly runId: string })[] = [];
  for (let runId = first.previous; runId !== null && found.length < 500;) {
    const run = { ...await beginning(id, runId), runId };
    found.unshift(run);
    runId = run.previous;
  }
  const ms = performance.now() - from;
  const runs: ReadRun[] = [];
  for (const { runId, base, argumentBytes } of found) runs.push({ runId, base, argumentBytes, ...await recordOf(id, runId, base) });
  return { current, base: first.base, runs, ms };
}
async function queried(id: string, runId: string, base: number): Promise<Extract<PublicationPage, { readonly kind: PageKind.Available }>> {
  const execution = [];
  const occurrences = [];
  let headRevision = 0;
  for (let after = base, pages = 0; pages < 40; pages += 1) {
    const page = await environment.client.workflow.getHandle(id, runId).query<PublicationPage, [number, number]>("publication", after, 100);
    assert.ok(page.kind === PageKind.Available);
    ({ headRevision } = page);
    execution.push(...page.execution);
    occurrences.push(...page.occurrences);
    after = page.execution.at(-1)?.throughRevision ?? headRevision;
    if (after === headRevision) break;
  }
  return { kind: PageKind.Available, headRevision, execution, occurrences };
}
/** Reads the chain from revision 0: its closed Runs by their records, the current one by its Query. Fails on a gap or a repeat. */
async function wholeOf(chain: Chain): Promise<Readonly<{ runs: readonly ReadRun[]; commandIds: readonly string[] }>> {
  const { current, base, runs } = await walked(chain.id);
  const head = await queried(chain.id, current, base);
  for (const kind of ["execution", "occurrences"] as const) {
    const batches: readonly Batch<unknown>[] = [...runs.flatMap(({ runId, record }): readonly Batch<unknown>[] => { assert.ok(record !== null, `Run ${runId} left no record`); return record[kind]; }), ...head[kind]];
    let through = 0;
    for (const batch of batches) {
      assert.equal(batch.fromRevision, through, `${chain.id} ${kind} has a hole or a repeat`);
      through = batch.throughRevision;
    }
    assert.equal(through, head.headRevision);
  }
  const commandIds = [...runs.flatMap(({ record }) => record!.execution), ...head.execution].map(({ commandId }) => commandId);
  assert.equal(new Set(commandIds).size, commandIds.length, "an input was published twice");
  return { runs, commandIds };
}
const eventsOf = async (id: string, runId: string) => (await environment.client.workflow.getHandle(id, runId).fetchHistory());
const typesIn = (history: Awaited<ReturnType<typeof eventsOf>>): string[] => (history.events ?? []).map((event) =>
  Object.keys(event).find((key) => key.endsWith("EventAttributes") && (event as unknown as Record<string, unknown>)[key] != null)?.replace("EventAttributes", "") ?? "unknown");

const stops: Record<string, boolean> = {};

before(async () => {
  Runtime.install({ logger: new DefaultLogger("ERROR") });
  environment = await createCachedLocalEnvironment({ identity: queue, downloadDirectory: fileURLToPath(new URL(".cache/temporal-cli/", projectRoot)) });
  client = new ProcessClient(environment.client, queue);
  measure("machine", { processor: cpus()[0]?.model, processors: cpus().length, node: process.version });
}, { timeout: 60_000 });

after(async () => {
  measure("stop", stops);
  measure("refusals", Object.fromEntries(refusals));
  await environment.teardown();
});

test("a rollover with the record and without it, in turns", { timeout: 260_000 }, async () => {
  const program = await loops(1, 50);
  await serving(async () => {
    const kinds = [
      // About 19 KB an input: 280 Events are some 55 inputs, 1 MB; without a budget the 2 MiB a Run may retain end it.
      { name: "1MB", record: false, budget: 280 }, { name: "1MB", record: true, budget: 280 },
      { name: "2MB", record: false, budget: null }, { name: "2MB", record: true, budget: null },
    ] as const;
    const chains = [];
    for (const kind of kinds) chains.push({ ...kind, chain: await begun(`${kind.name}-${String(kind.record)}`, program, kind) });
    const stop = Date.now() + 200_000;
    let rounds = 0;
    // The order turns round, so that neither of a pair always comes first.
    for (; rounds < 21 && Date.now() < stop; rounds += 1) {
      for (const { chain } of rounds % 2 === 0 ? chains : [...chains].reverse()) await throughRollover(chain);
    }
    const medians = new Map<string, ReturnType<typeof spread>>();
    for (const { name, record, chain } of chains) {
      const walk = await walked(chain.id);
      const bases = [...walk.runs.slice(1).map(({ base }) => base), walk.base];
      // The last Run may have begun after the last answer.
      const crossing = bases.flatMap((base) => chain.answers.find(({ revision }) => revision > base) ?? []);
      const ordinary = chain.answers.slice(1).filter((answer) => !crossing.includes(answer));
      medians.set(`${name} ${String(record)}`, spread(crossing.map(({ ms }) => ms)));
      measure("rollover", { size: name, record, rounds, first: spread(crossing.map(({ ms }) => ms)), ordinary: spread(ordinary.map(({ ms }) => ms)),
        inputsPerRun: Math.round(chain.answers.length / (bases.length + 0.5)), walkMsPerRun: rounded(walk.ms / bases.length) });
      if (!record) { assert.ok(walk.runs.every((run) => run.record === null)); continue; }
      const read = await wholeOf(chain);
      assert.ok(canonicalJson(read.commandIds) === canonicalJson(chain.answers.map(({ commandId }) => commandId)), "every input once and in order");
      const reading = spread(read.runs.map(({ ms }) => ms));
      measure("record.read", { size: name, ...reading, bytes: spread(read.runs.map(({ bytes }) => bytes)), parts: spread(read.runs.map(({ parts }) => parts)) });
      stops[`reading ${name}`] = reading.median > 100;
      // What the Run itself answers, by one replay for each page, is what it left.
      const [run] = read.runs;
      const asked = await queried(chain.id, run!.runId, run!.base);
      const whole = ({ execution, occurrences }: Readonly<{ execution: unknown; occurrences: unknown }>) => canonicalJson({ execution, occurrences } as JsonValue);
      assert.ok(whole(run!.record!) === whole(asked), "the record is what the Run answers");
      const history = await eventsOf(chain.id, run!.runId);
      const described = await environment.client.workflow.getHandle(chain.id, run!.runId).describe();
      measure("record.events", { size: name, last: typesIn(history).slice(-7), status: described.status.name,
        pendingActivities: described.raw.pendingActivities?.length ?? 0, historyBytes: described.historySize });
      for (const { runId } of read.runs.slice(0, 2)) await replayHistory(await eventsOf(chain.id, runId), chain.id);
    }
    for (const name of ["1MB", "2MB"]) {
      const plain = medians.get(`${name} false`)!;
      const kept = medians.get(`${name} true`)!;
      measure("record.adds", { size: name, medianMs: rounded(kept.median - plain.median), maxMs: rounded(kept.max - plain.max) });
      stops[`rollover ${name}`] = kept.median - plain.median > 250 || kept.max - plain.max > 1_000 || kept.n < 20;
    }
    measure("record.ran", { times: ran });
  });
});

test("a Run whose publication reaches the bound, with a large argument", { timeout: 60_000 }, async () => {
  const program = await loops(1, 50);
  await serving(async () => {
    const chain = await begun("full", program, { record: true });
    for (let fill = 1; fill <= 5; fill += 1) await next(chain, padVariables(`v${String(fill)}x`, 45_000, 4));
    await throughRollover(chain);
    const { runs, commandIds } = await wholeOf(chain);
    assert.deepEqual(commandIds, chain.answers.map(({ commandId }) => commandId));
    const { argumentBytes } = await beginning(chain.id, await currentRun(chain.id));
    const [run] = runs;
    assert.ok(run!.bytes > chainCapacity.retainedPublicationBytes - 2 * chainCapacity.publicationBatchBytes, "the Run was filled");
    measure("full", { recordBytes: run!.bytes, parts: run!.parts, argumentBytes, completionBytes: run!.bytes + argumentBytes, programBytes: canonicalBytes(program) });
    await replayHistory(await eventsOf(chain.id, run!.runId), chain.id);
  });
});

test("eight callers without a pause, across five rollovers", { timeout: 150_000 }, async () => {
  const program = await loops(8, 25);
  await serving(async () => {
    for (const record of [false, true]) {
      const chain = await begun(`eight-${String(record)}`, program, { record });
      const stop = Date.now() + 60_000;
      const seen = new Set([await currentRun(chain.id)]);
      let going = true;
      const from = performance.now();
      const callers = Array.from({ length: 8 }, async (_, caller) => {
        for (let activation = 1; going; activation += 1) await completed(chain, `T${String(caller + 1)}`, activation);
      });
      const watching = (async () => {
        try {
          while (seen.size < 6 && Date.now() < stop) { await pause(20); seen.add(await currentRun(chain.id)); }
        } finally {
          going = false;
        }
      })();
      await Promise.all([...callers, watching]);
      const ms = performance.now() - from;
      const waited = spread(chain.answers.slice(1).map((answer) => answer.ms));
      const walk = await walked(chain.id);
      let failedTasks = 0;
      for (const { runId } of walk.runs) {
        failedTasks += typesIn(await eventsOf(chain.id, runId)).filter((type) => type === "workflowTaskFailed" || type === "workflowTaskTimedOut").length;
      }
      measure("eight", { record, rollovers: walk.runs.length, inputs: chain.answers.length - 1, perSecond: Math.round((chain.answers.length - 1) / ms * 1_000), waited, failedTasks });
      if (!record) continue;
      const { runs, commandIds } = await wholeOf(chain);
      assert.deepEqual([...commandIds].sort(), chain.answers.map(({ commandId }) => commandId).sort());
      measure("eight.records", { parts: spread(runs.map(({ parts }) => parts)), bytes: spread(runs.map(({ bytes }) => bytes)) });
      stops["eight callers"] = waited.max > 10_000 || walk.runs.length < 5;
      for (const { runId } of runs.slice(0, 2)) await replayHistory(await eventsOf(chain.id, runId), chain.id);
    }
  });
});

test("a Worker killed at the moment of the rollover", { timeout: 150_000 }, async () => {
  const program = await loops(1, 50);
  for (const moment of ["beforeSending", "afterClosing"] as const) {
    const taskQueue = `${queue}-${moment}`;
    const processes: ChildProcess[] = [];
    const deaths: (string | null)[] = [];
    let over = false;
    const launch = (dies: string): Promise<void> => new Promise((serves, failed) => {
      const child = spawn(process.execPath, [fileURLToPath(new URL("./fixtures/record-worker.ts", import.meta.url)), environment.address, namespace(), taskQueue, dies],
        { stdio: ["ignore", "pipe", "inherit"], cwd: fileURLToPath(projectRoot) });
      processes.push(child);
      child.stdout.on("data", (text: Buffer) => { if (text.toString().includes("serving")) serves(); });
      child.on("exit", (code, signal) => {
        failed(new Error(`the Worker ended with ${String(code)} ${String(signal)}`));
        if (over) return;
        deaths.push(signal);
        // A Worker that ends otherwise is a fault of the measurement, which the count below shows.
        if (deaths.length < 3) launch("never").catch(() => undefined);
      });
    });
    try {
      await launch(moment);
      const chain = await begun(moment, program, { record: true, budget: 100, on: new ProcessClient(environment.client, taskQueue) });
      await throughRollover(chain);
      await throughRollover(chain);
      const { runs, commandIds } = await wholeOf(chain);
      assert.deepEqual(commandIds, chain.answers.map(({ commandId }) => commandId));
      assert.deepEqual(deaths, ["SIGKILL"], "the Worker died once, at that moment");
      assert.ok(runs.every(({ parts }) => parts === 1));
      measure("killed", { moment, waited: spread(chain.answers.slice(1).map(({ ms }) => ms)), rollovers: runs.length });
      stops[`killed ${moment}`] = false;
    } catch (error) {
      stops[`killed ${moment}`] = true;
      throw error;
    } finally {
      over = true;
      for (const child of processes) child.kill("SIGKILL");
    }
  }
});

/** Resets `runId` to the end of its Workflow Task `after` its first ones, without the inputs that came later. */
async function reset(chain: Chain, runId: string): Promise<Readonly<{ runId: string; kept: number }>> {
  const history = await eventsOf(chain.id, runId);
  const completions = (history.events ?? []).filter((event) => event.workflowTaskCompletedEventAttributes != null);
  const at = completions[Math.floor(completions.length / 2)]!;
  const { runId: began } = await service().resetWorkflowExecution({ namespace: namespace(), workflowExecution: { workflowId: chain.id, runId },
    reason: "a measurement", workflowTaskFinishEventId: at.eventId!, requestId: randomUUID(),
    // RESET_REAPPLY_EXCLUDE_TYPE_SIGNAL and _UPDATE (`temporal/api/enums/v1/reset.proto`).
    resetReapplyExcludeTypes: [1, 2] });
  const stop = Date.now() + 30_000;
  for (;;) {
    const view = await chain.client.hostView(chain.id).catch(() => null);
    const wait = view?.view?.openWaits.find(({ id }) => id.elementId === "T1");
    if (view !== null && wait !== undefined && await currentRun(chain.id) === began) {
      chain.activation = wait.id.activation;
      return { runId: began, kept: view.revision };
    }
    if (Date.now() > stop) throw new Error(`${chain.id} was reset and does not answer`);
    await pause(50);
  }
}

test("a Reset of the current Run and one of an earlier Run, each read from 0", { timeout: 90_000 }, async () => {
  const program = await loops(1, 50);
  await serving(async () => {
    const chain = await begun("reset", program, { record: true, budget: 100 });
    for (let rollovers = 0; rollovers < 3; rollovers += 1) await throughRollover(chain);
    for (const which of ["current", "earlier"] as const) {
      for (let more = 0; more < 6; more += 1) await next(chain);
      const before = await walked(chain.id);
      const target = which === "current" ? before.current : before.runs[1]!.runId;
      const { runId, kept } = await reset(chain, target);
      const retained = chain.answers.filter(({ revision }) => revision <= kept);
      const abandoned = chain.answers.length - retained.length;
      chain.answers.splice(0, chain.answers.length, ...retained);
      await throughRollover(chain);
      const { runs, commandIds } = await wholeOf(chain);
      assert.deepEqual(commandIds, chain.answers.map(({ commandId }) => commandId));
      assert.ok(runs.some((run) => run.runId === runId), "the Run the Reset began is an ancestor");
      assert.ok(!runs.some((run) => run.runId === target), "the Run that was reset is none");
      assert.ok(abandoned > 0, "the Reset gave up inputs");
      measure("reset", { which, abandoned, runs: runs.length, inputs: commandIds.length });
    }
  });
});
