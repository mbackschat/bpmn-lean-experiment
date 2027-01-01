/**
 * A probe on a branch that is never merged: what the real server does when more Updates are unfinished in one Run than it has
 * places for, what a poll by the Update's ID then answers, and what happens when the server is told to keep no such limit.
 *
 * `PART` chooses the test and `PLACES` the server: "10" leaves its default, "0" passes `history.maxInFlightUpdates=0`, which
 * Server 1.31.2 reads as no limit (`service/history/workflow/update/registry.go`, `checkInFlightLimit`).
 *
 * Expected from that source, written before the first run:
 *   1. With ten places the eleventh Update is refused, and the server then drops every Update that no Workflow Task had accepted yet. A call that waits for
 *      one ends as unavailable, "workflow update was aborted", unless the server's own two repetitions brought it in again.
 *   2. A poll for a dropped Update, for a refused one and for one that never was ends at once as "not found"; it does not wait, does not begin the
 *      Update and drops nothing. A poll that already waited when its Update was dropped ends the same way.
 *   3. A poll for an accepted Update survives the drop. For one that still waits for its Task it returns empty after about 20 s.
 *   4. An Update that an ordinary Task had already taken along may be carried out though its poll said "not found". This is the exception
 *      on which the meaning of "not found" depends, so `ordinary` rounds look for it.
 *   5. Without a limit nothing is refused, dropped or lost at 32, 100 and 300, and two or three Tasks answer all of them.
 *
 * A slow Task is imitated: the Worker waits before it hands a Task's Updates to the Workflow, without using the processor. The server, the SDK and,
 * in the part `ingress`, the population's ingress, its instance and the client with its pauses are real. In that part only the ingress is slowed.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { readFile, readdir } from "node:fs/promises";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import { Client, Connection, ServiceError, WorkflowUpdateFailedError, WorkflowUpdateStage, isGrpcServiceError } from "@temporalio/client";
import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { DefaultLogger, Worker, bundleWorkflowCode, type WorkerOptions } from "@temporalio/worker";

import { ProcessClient, Scheduling, processInstanceWorkflowId } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";

import { createdPopulation } from "../fixtures/created-population.ts";
import { keep, letGo, names, nudge, places, take } from "../fixtures/places-workflow.ts";
import { settlement } from "../fixtures/settlement.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { openEngineWorker } = await load("engine-worker") as typeof import("../../src/engine-worker.ts");
const { loadWorkflowBundle, workerParts } = await load("worker") as typeof import("../../src/worker.ts");
const { populationIngressWorkflowId } = await load("population-address") as typeof import("../../src/population-address.ts");

const part = process.env["PART"] ?? "";
const limit = process.env["PLACES"] ?? "10";
/** Of its own for each part, so that a server which outlives a part that was cut off is not read in the next one. */
const metricsPort = 9_476 + ["drops", "crowds", "ingress"].indexOf(part) * 2 + (limit === "10" ? 0 : 1);
const taskQueue = "places-probe";
/** `temporal.api.enums.v1.UpdateWorkflowExecutionLifecycleStage`. */
const [accepted, completed] = [2, 3];
/** After this a caller is told that no answer came. The server itself lets go of a waiting call after about 20 s. */
const patienceMs = 25_000;
const slowTaskMs = 800;

const sleep = (ms: number): Promise<void> => new Promise((resolve) => setTimeout(resolve, ms));
const reading = (what: string, told: object): void => { console.log(`READING ${part}, places ${limit}: ${what} ${JSON.stringify(told)}`); };

/** Makes each Task of `workflowId` that brings a payload wait `pauseMs` before the Workflow sees it. */
const slowed = { workflowId: "", pauseMs: 0 };
let pausing: Promise<void> | undefined;
type Codec = NonNullable<NonNullable<WorkerOptions["dataConverter"]>["payloadCodecs"]>[number];
const codec: Codec = {
  encode: (payloads) => Promise.resolve(payloads),
  async decode(payloads, context) {
    if (slowed.pauseMs > 0 && context?.type === "workflow" && context.workflowId === slowed.workflowId) {
      // The SDK decodes twenty payloads of a Task at a time, the next right after the last, so they share one pause.
      pausing ??= sleep(slowed.pauseMs).then(() => { setImmediate(() => { pausing = undefined; }); });
      await pausing;
    }
    return payloads;
  },
};

let environment: TestWorkflowEnvironment;
/** A client whose calls are not repeated, so that each answer is the server's own. */
let direct: Client;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: taskQueue,
    downloadDirectory: fileURLToPath(new URL("../../../../.cache/temporal-cli/", import.meta.url)),
    serverArguments: ["--metrics-port", String(metricsPort), ...limit === "10" ? [] : ["--dynamic-config-value", `history.maxInFlightUpdates=${limit}`]] });
  direct = new Client({ connection: await Connection.connect({ address: environment.address, interceptors: [] }) });
}, { timeout: 60_000 });
after(async () => {
  await direct.connection.close();
  await environment.teardown();
}, { timeout: 30_000 });

/** How often the server dropped what it held of a Workflow, and the Updates it refused or aborted with that, in all Workflows. */
async function dropped(): Promise<ReadonlyMap<string, number>> {
  const sums = new Map<string, number>();
  const told = await fetch(`http://127.0.0.1:${String(metricsPort)}/metrics`, { signal: AbortSignal.timeout(5_000) }).then((answer) => answer.text(), () => "");
  if (told === "") return new Map([["the counters could not be read", 1]]);
  for (const line of told.split("\n")) {
    const name = /^[a-z_]*workflow_(?:context_cleared|update_aborted|update_request_rate_limited|update_too_many)(?:_total)?(?=[ {])/u.exec(line)?.[0];
    if (name !== undefined) sums.set(name, (sums.get(name) ?? 0) + Number(line.slice(line.lastIndexOf(" ") + 1)));
  }
  return sums;
}
const grown = (earlier: ReadonlyMap<string, number>, later: ReadonlyMap<string, number>): object =>
  Object.fromEntries([...later].map(([key, value]) => [key, value - (earlier.get(key) ?? 0)] as const).filter(([, value]) => value !== 0));

/** The server's resident memory now and at its highest, in MiB, as Linux tells it; `null` elsewhere. */
async function serverMemory(): Promise<object | null> {
  const processes = await readdir("/proc").catch(() => []);
  for (const pid of processes) {
    if (!/^\d+$/u.test(pid)) continue;
    const command = await readFile(`/proc/${pid}/cmdline`, "utf8").catch(() => "");
    if (!command.includes("start-dev") || !command.includes(String(metricsPort))) continue;
    const status = await readFile(`/proc/${pid}/status`, "utf8").catch(() => "");
    const mebibytes = (field: string) => Math.round(Number(new RegExp(`^${field}:\\s+(\\d+) kB`, "mu").exec(status)?.[1] ?? Number.NaN) / 1_024);
    return { nowMiB: mebibytes("VmRSS"), highestMiB: mebibytes("VmHWM") };
  }
  return null;
}

/** The status and message of a call that the server did not serve. */
function wordOf(error: unknown): string {
  if (error instanceof WorkflowUpdateFailedError) return `refused by the Workflow: ${error.cause?.message ?? ""}`;
  const cause = error instanceof Error && !isGrpcServiceError(error) && error.cause !== undefined ? error.cause : error;
  return isGrpcServiceError(cause) ? `${String(cause.code)} ${cause.details}` : String(cause);
}
/** The message without the ID it names, so that equal ones are counted together. */
const kindOf = (word: string): string => word.replace(/"[^"]*"/u, "(ID)").slice(0, 160);

type Ended = Readonly<{ id: string; ms: number; word: string }>;
async function ended(id: string, call: () => Promise<string>, fromMs = performance.now(), withinMs = patienceMs): Promise<Ended> {
  const word = await direct.connection.withDeadline(Date.now() + withinMs, call).catch(wordOf);
  return { id, ms: Math.round(performance.now() - fromMs), word };
}
function counted(all: readonly Ended[]): object {
  const kinds: Record<string, { n: number; firstMs: number; lastMs: number }> = {};
  for (const { ms, word } of all) {
    const kind = kinds[kindOf(word)] ??= { n: 0, firstMs: ms, lastMs: ms };
    kind.n += 1;
    kind.firstMs = Math.min(kind.firstMs, ms);
    kind.lastMs = Math.max(kind.lastMs, ms);
  }
  return kinds;
}

interface Target { readonly workflowId: string; readonly runId: string }
/** A new Workflow that has done its first Task and is slowed from then on. */
async function begun(pauseMs: number): Promise<Target> {
  const workflowId = `places-${randomUUID()}`;
  slowed.pauseMs = 0;
  const { firstExecutionRunId: runId } = await environment.client.workflow.start(places, { taskQueue, workflowId });
  assert.equal((await environment.client.workflow.getHandle(workflowId).query(names)).length, 0);
  Object.assign(slowed, { workflowId, pauseMs });
  return { workflowId, runId };
}

const taken = (client: Client, { workflowId, runId }: Target, id: string, body: string) => async (): Promise<string> => {
  await client.workflow.getHandle(workflowId, runId).executeUpdate(take, { args: [id, body], updateId: id });
  return "answered";
};

/** One poll by the Update's ID, which begins nothing. */
const poll = ({ workflowId, runId }: Target, updateId: string, stage = completed, withinMs = patienceMs) => ended(updateId, async () => {
  const { outcome, stage: reached } = await direct.workflowService.pollWorkflowExecutionUpdate({ namespace: "default", identity: taskQueue,
    updateRef: { workflowExecution: { workflowId, runId }, updateId }, waitPolicy: { lifecycleStage: stage } });
  return outcome?.success ? "its answer" : outcome?.failure ? "its refusal" : `no answer yet, stage ${String(reached)}`;
}, performance.now(), withinMs);

/** The Workflow's own word on which Updates it carried out; `null` when it gives none within ten seconds, as one whose Tasks fail. */
const carriedOut = ({ workflowId }: Target): Promise<ReadonlySet<string> | null> => direct.connection.withDeadline(Date.now() + 10_000,
  async () => new Set(await direct.workflow.getHandle(workflowId).query(names))).catch(() => null);

/** The Workflow Tasks of the Run as its history tells them: how many, how many failed, and how long those that ended took at most. */
async function tasks({ workflowId, runId }: Target): Promise<object> {
  const { events } = await environment.client.workflow.getHandle(workflowId, runId).fetchHistory();
  const at = new Map((events ?? []).map(({ eventId, eventTime }) => [String(eventId), Number(eventTime?.seconds ?? 0) * 1_000 + (eventTime?.nanos ?? 0) / 1e6]));
  const took: number[] = [];
  let failed = 0;
  for (const { eventTime, workflowTaskCompletedEventAttributes: done, workflowTaskFailedEventAttributes: lost, workflowTaskTimedOutEventAttributes: late } of events ?? []) {
    if (lost || late) failed += 1;
    if (done) took.push(Number(eventTime?.seconds ?? 0) * 1_000 + (eventTime?.nanos ?? 0) / 1e6 - at.get(String(done.startedEventId))!);
  }
  return { completed: took.length, failed, longestMs: Math.round(Math.max(...took)) };
}

/** `count` Updates at once, each call sent a single time. Those that got no answer are polled for, and the Workflow is asked what it carried out. */
async function burst(what: string, count: number, pauseMs: number, bodyBytes = 0): Promise<void> {
  const target = await begun(pauseMs);
  const earlier = await dropped();
  const body = "x".repeat(bodyBytes);
  const from = performance.now();
  const calls = await Promise.all(Array.from({ length: count }, (_, at) => ended(`u-${String(at)}`, taken(direct, target, `u-${String(at)}`, body), from)));
  const without = calls.filter(({ word }) => word !== "answered");
  const polls = await Promise.all(without.slice(0, 40).map(({ id }) => poll(target, id, completed, 5_000)));
  const memory = await serverMemory();
  await sleep(2 * pauseMs + 500);
  const done = await carriedOut(target);
  reading(what, { sent: count, taskSlowedMs: pauseMs, bodyBytes, calls: counted(calls), polledAfterwards: counted(polls),
    notAnsweredButCarriedOut: done && without.filter(({ id }) => done.has(id)).length, answeredButNotCarriedOut: done && calls.filter(({ id, word }) => word === "answered" && !done.has(id)).length,
    dropped: grown(earlier, await dropped()), tasks: await tasks(target), serverMemory: memory });
}

/**
 * Ten places filled on purpose, with a poll open for each Update when the eleventh comes; afterwards polls for the accepted one, for one that its validator refused,
 * for the eleventh and for each dropped one at several times. In an `ordinary` round the Updates stand in a Task that an Event asked for. Where the callers are
 * `gone`, each gave up after 150 ms, before its Update was answered: nobody can bring it in again, as the server does for a caller that waits.
 */
async function watched(round: number, { ordinary, gone }: Readonly<{ ordinary: boolean; gone: boolean }>): Promise<void> {
  const target = await begun(slowTaskMs);
  const { workflowId, runId } = target;
  const handle = direct.workflow.getHandle(workflowId, runId);
  await handle.startUpdate(keep, { args: ["kept"], updateId: "kept", waitForStage: WorkflowUpdateStage.ACCEPTED });
  const refused = await ended("refused-1", taken(direct, target, "refused-1", ""));
  const quiet = { refusedByTheWorkflow: refused.word, pollForIt: await poll(target, "refused-1"), pollForOneThatNeverWas: await poll(target, "never"), pollForTheAccepted: await poll(target, "kept", accepted) };

  if (ordinary) {
    await handle.signal(nudge, "first");
    await sleep(100);
  }
  const nine = Array.from({ length: 9 }, (_, at) => `nine-${String(at)}`);
  const calls = nine.map((id) => ended(id, taken(direct, target, id, ""), performance.now(), gone ? 150 : patienceMs));
  if (ordinary) {
    // While the first Signal's Task goes on, so that the next one is ordinary and takes the nine along.
    await sleep(100);
    await handle.signal(nudge, "second");
    await sleep(slowTaskMs + 100);
  } else await sleep(200);
  const open = [...nine, "kept"].map((id) => poll(target, id));
  await sleep(100);
  const earlier = await dropped();
  const eleventh = await ended("eleventh", taken(direct, target, "eleventh", ""));
  const fromMs = performance.now();
  const later: Record<string, object> = {};
  for (const atMs of [0, 500, 2_000, 5_000]) {
    await sleep(Math.max(0, atMs - (performance.now() - fromMs)));
    later[`after ${String(atMs)} ms`] = { nine: counted(await Promise.all(nine.map((id) => poll(target, id)))), eleventh: (await poll(target, "eleventh")).word, kept: (await poll(target, "kept", accepted)).word };
  }
  await handle.signal(letGo);
  const keptAtTheEnd = await poll(target, "kept");
  const endedCalls = await Promise.all(calls);
  const endedPolls = await Promise.all(open);
  const done = await carriedOut(target);
  reading(`round ${String(round)}, ${ordinary ? "an ordinary" : "a speculative"} Task, callers ${gone ? "gone" : "waiting"}`, { quiet, eleventh, dropped: grown(earlier, await dropped()), callsOfTheNine: counted(endedCalls),
    pollsOpenAtTheDrop: counted(endedPolls.slice(0, 9)), pollOpenForTheAccepted: endedPolls[9], later, acceptedAfterItsEnd: keptAtTheEnd,
    carriedOutOfTheNine: done && nine.filter((id) => done.has(id)).length, notAnsweredButCarriedOut: done && endedCalls.filter(({ id, word }) => word !== "answered" && done.has(id)).length });
}

/** As the engine's client sends: a call the server did not serve is repeated by the SDK, with its pauses. */
async function repeated(count: number): Promise<void> {
  const target = await begun(slowTaskMs);
  const earlier = await dropped();
  const from = performance.now();
  const calls = await Promise.all(Array.from({ length: count }, async (_, at): Promise<Ended> => {
    const id = `r-${String(at)}`;
    const word = await environment.client.connection.withDeadline(Date.now() + 50_000, taken(environment.client, target, id, "")).catch(wordOf);
    return { id, ms: Math.round(performance.now() - from), word };
  }));
  reading("with the SDK's repetitions", { sent: count, calls: counted(calls), dropped: grown(earlier, await dropped()), tasks: await tasks(target) });
}

async function withWorker(work: () => Promise<void>): Promise<void> {
  const worker = await Worker.create({ connection: environment.nativeConnection, taskQueue, dataConverter: { payloadCodecs: [codec] },
    workflowBundle: await bundleWorkflowCode({ workflowsPath: fileURLToPath(new URL("../fixtures/places-workflow.ts", import.meta.url)), logger: new DefaultLogger("ERROR") }) });
  await worker.runUntil(work);
}

test("more Updates than places, and polls for what the server dropped", { skip: part !== "drops", timeout: 125_000 }, async () => {
  await withWorker(async () => {
    for (const round of [1, 2]) await burst(`32 at once, round ${String(round)}`, 32, slowTaskMs);
    const [speculative, ordinary] = [{ ordinary: false, gone: true }, { ordinary: true, gone: true }];
    for (const [round, way] of [speculative, ordinary, { ordinary: false, gone: false }, speculative, ordinary].entries()) await watched(round + 1, way);
    await repeated(32);
  });
});

test("many Updates at once without a limit", { skip: part !== "crowds", timeout: 115_000 }, async () => {
  await withWorker(async () => {
    reading("the server before", { serverMemory: await serverMemory() });
    for (const count of [32, 100, 300]) {
      await burst(`${String(count)} at once, slow Tasks`, count, slowTaskMs);
      await burst(`${String(count)} at once, Tasks as they are`, count, 0);
    }
    // A command of the ingress may have 64 KiB; no Task had to carry more than ten such Updates before.
    for (const count of [32, 100, 300]) await burst(`${String(count)} at once with long bodies`, count, 0, 60 * 1_024);
  });
});

test("32 Messages to one waiting instance", { skip: part !== "ingress", timeout: 85_000 }, async () => {
  const name = `places-${randomUUID()}`;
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
    const longestMs = 40_000;
    for (const [round, pauseMs] of [0, slowTaskMs].entries()) {
      slowed.pauseMs = 0;
      const [id, key] = [`i-${String(round)}`, `R-${String(round)}`];
      const started = await processes.start({ workflowId: processInstanceWorkflowId(name, id), program: model.program, config, population: { population: name, deploymentId: 1 },
        start: { kind: "start", commandId: `start-${id}`, instanceId: id, variables: model.variables(key) } });
      assert.equal(started.outcome, "committed");
      for (let tries = 0; (await population.standing()).waiting?.instances.held !== 1; tries += 1) {
        assert.ok(tries < 100, "the instance's wait is not in the registry");
        await sleep(100);
      }
      Object.assign(slowed, { workflowId: populationIngressWorkflowId(name), pauseMs });
      const earlier = await dropped();
      const from = performance.now();
      let sentAgain = 0;
      const calls: Ended[] = [];
      const sending = Promise.all(Array.from({ length: 32 }, async (_, at): Promise<void> => {
        const commandId = `m-${String(round)}-${String(at)}`;
        const ofOne = (word: string): void => { calls.push({ id: commandId, ms: Math.round(performance.now() - from), word }); };
        for (;;) {
          try {
            const answer = await population.command("publish", model.publication(commandId, 1, key));
            return ofOne("resolution" in answer ? `answered: ${(answer.resolution as Readonly<{ kind: string }>).kind}` : `answered: ${JSON.stringify(answer).slice(0, 80)}`);
          } catch (error) {
            // The ingress had no room; the same command is sent again, as the platform asks its caller to.
            if (error instanceof Error && error.name === "NotTakenError" && performance.now() - from < longestMs) {
              sentAgain += 1;
              await sleep(500);
              continue;
            }
            return ofOne(`failed: ${error instanceof ServiceError ? wordOf(error) : String(error)}`);
          }
        }
      }));
      // What is still on its way then is told as such, and no further round begins.
      await Promise.race([sending, sleep(longestMs)]);
      reading(`32 Messages, ${pauseMs === 0 ? "Tasks as they are" : "the ingress's Tasks slowed"}`, { taskSlowedMs: pauseMs, secondsToTheLast: Math.round(Math.max(...calls.map(({ ms }) => ms)) / 100) / 10,
        calls: counted(calls), stillWaiting: 32 - calls.length, failedCalls: calls.filter(({ word }) => word.startsWith("failed")).length, notTakenAndSentAgain: sentAgain, dropped: grown(earlier, await dropped()), serverMemory: await serverMemory() });
      if (calls.length < 32) return;
    }
  }));
});
