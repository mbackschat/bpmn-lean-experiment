/**
 * How many inputs one silent instance takes, and how long Temporal keeps those whose caller has gone (`.github/completions-beside.md` has the question, the parts and the bars).
 * usage: node silent-inputs.measure.ts model|temporal. `model` compiles the Process and completes a task of it without a server.
 * A figure begins with READING, a verdict with RESULT.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { setTimeout as pause } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import {
  EngineDefinitionStartStatus, EngineIncidentObservationStatus, EngineIncidentOperationKind, EngineOpenWorkStatus, cancelEngineProcess, completeWork, createEngineHostRuntime,
  engineProcessLocatorForCanonicalProcess, observeEngineProcessIncidents, observeOpenWork, startBpmnDefinitionVersion, submitEngineIncidentOperation,
  type EngineCommandResult, type EngineHost,
} from "@bpmn-lean/engine-api";
import { servesEverything } from "@bpmn-lean/engine-api/testing";
import { setUpEnginePopulation } from "@bpmn-lean/temporal-host/client";
import { NotTakenError, sendingOnce } from "@bpmn-lean/temporal-host/host";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { EffectResultKind, createHostWorker } from "@bpmn-lean/temporal-host/worker";

import { flows, retried, user } from "../../temporal-host/test/fixtures/service-tasks.ts";
import { probe } from "../../temporal-host/test/fixtures/live-instance.ts";
import { cibProfile, deployed, limits, sha256, testHost, testPopulation } from "./support.ts";

const mode = process.argv[2];
assert.ok(mode === "model" || mode === "temporal");

const results = new Map(["T1", "T2", "T3", "T4", "T5", "T6"].map((name) => [name, "NOT MEASURED"]));
const tell = (text: string) => { console.log(`READING temporal: ${text}`); };
const bar = (name: string, holds: boolean, figures: string, isRedWanted = false) => {
  results.set(name, `${holds ? "HOLDS" : "FALLS"}: ${figures}`);
  console.log(`RESULT temporal${isRedWanted ? " (ten Retries as without the limit, RED IS WANTED HERE)" : ""}: ${name}: ${results.get(name)!}`);
};
const s = (ms: number): string => `${(ms / 1_000).toFixed(1)} s`;

/** Twelve service steps whose call fails and twelve tasks, all at once. */
const many = 12;
const failing = Array.from({ length: many }, (_, index) => `Call${String(index + 1)}`);
const tasks = Array.from({ length: many }, (_, index) => `Task${String(index + 1)}`);
const model = new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?><bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL"
  xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:silent-inputs"><bpmn:process id="Silent" isExecutable="true" camunda:historyTimeToLive="P1D">
  <bpmn:startEvent id="Start"/><bpmn:parallelGateway id="Split"/>${failing.map((id) => retried(id, "PT1S")).join("")}${tasks.map(user).join("")}
  ${[...failing, ...tasks].map((id) => `<bpmn:endEvent id="End${id}"/>`).join("")}
  ${flows(["Start", "Split"], ...[...failing, ...tasks].flatMap((id) => [["Split", id], [id, `End${id}`]] as const))}</bpmn:process></bpmn:definitions>`);

const instance = "silent-instance";
const at = (elementId: string) => ({ processInstanceId: instance, elementId, activation: 1 });

async function started(host: EngineHost): Promise<void> {
  const start = await startBpmnDefinitionVersion(await deployed({
    host, bytes: model, sourceId: "silent", expectedSha256: await sha256(model), profile: await cibProfile(), expectedProcessId: "Silent", version: 1, processInstanceId: instance, initialVariables: [], limits,
  }));
  assert.equal(start.status, EngineDefinitionStartStatus.Started, JSON.stringify(start));
}

/** The inputs, each as the platform's gateway sends it. */
function inputsOf(host: EngineHost, population: string) {
  const to = { host, locator: engineProcessLocatorForCanonicalProcess(population, instance), hostingProcessInstanceId: instance };
  return {
    to,
    retry: (place: number) => ({ id: `retry-${failing[place]!}`, send: async (before: number) => await submitEngineIncidentOperation({
      ...to, operation: { kind: EngineIncidentOperationKind.RetryIncident, commandId: `retry-${failing[place]!}`, incident: { occurrence: at(failing[place]!), generation: 1 } } }, before) }),
    cancel: { id: "cancel", send: async (before: number) => await cancelEngineProcess({ ...to, commandId: "cancel" }, before) },
    complete: (place: number, suffix = "") => ({ id: `complete-${tasks[place]!}${suffix}`, send: async (before: number) => await completeWork({
      ...to, completion: { commandId: `complete-${tasks[place]!}${suffix}`, taskId: at(tasks[place]!), values: [] } }, before) }),
  };
}
type Input = Readonly<{ id: string; send: (before: number) => Promise<EngineCommandResult> }>;

async function checkModel(): Promise<void> {
  const host = testHost();
  await started(host);
  const { to, complete } = inputsOf(host, testPopulation);
  const open = await observeOpenWork(to);
  assert.ok(open.status === EngineOpenWorkStatus.Open && open.openUserTasks.length === many, JSON.stringify(open).slice(0, 500));
  const answer = await complete(0).send(Infinity);
  assert.ok(answer.kind === "semantic" && answer.outcome === "committed", JSON.stringify(answer));
  tell(`the model compiles and starts, ${String(many)} tasks are open and one was completed, without a server`);
}

/** What one sending came to. `noPlace` is the server's own refusal, which leaves nothing of the input there. */
type End = Readonly<{ id: string; end: "answered" | "noPlace" | "busy" | "silent"; ms: number; text: string }>;

/** Sends once and waits 7.5 seconds at most, as an attempt of the recovery Worker does. */
async function sent({ id, send }: Input, waitMs = 7_500): Promise<End> {
  const began = Date.now();
  const end = (kind: End["end"], text: string): End => ({ id, end: kind, ms: Date.now() - began, text });
  const sending = sendingOnce(async () => await send(began + waitMs)).then(
    (answer) => answer.kind === "notTaken" ? end("busy", answer.code) : end("answered", answer.kind === "semantic" ? answer.outcome : answer.kind),
    (error: unknown) => {
      const told: string[] = [];
      let code: unknown;
      for (let cause = error; cause instanceof Error; cause = cause.cause) {
        if (typeof (cause as { code?: unknown }).code === "number") code ??= (cause as { code?: unknown }).code;
        told.push(`${cause.name}: ${cause.message.slice(0, 160)}`);
      }
      // gRPC's RESOURCE_EXHAUSTED.
      return end(code === 8 ? "noPlace" : error instanceof NotTakenError ? "busy" : "silent", `gRPC ${String(code)}; ${told.join("; ")}`);
    });
  return await Promise.race([sending, pause(waitMs + 1_000).then(() => end("silent", "its caller has gone, the call goes on"))]);
}
const counts = (ends: readonly End[]): string => JSON.stringify(Object.fromEntries([...new Set(ends.map(({ end }) => end))].map((kind) => [kind, ends.filter(({ end }) => end === kind).map(({ id }) => id)])));

type Environment = Awaited<ReturnType<typeof createCachedLocalEnvironment>>;

/** Takes every Task of `queue` and answers none, as a Worker that hangs, until `signal`. */
async function hanging(environment: Environment, queue: string, signal: AbortSignal): Promise<number> {
  const { connection, workflowService, options: { namespace } } = environment.client;
  let taken = 0;
  while (!signal.aborted) {
    try {
      const { workflowExecution } = await connection.withAbortSignal(signal, () => connection.withDeadline(Date.now() + 30_000, () =>
        workflowService.pollWorkflowTaskQueue({ namespace, taskQueue: { name: queue }, identity: "hangs" })));
      if ((workflowExecution?.workflowId ?? "") !== "") taken += 1;
    } catch (error) {
      if (!signal.aborted) { tell(`the Worker that hangs could not ask: ${String(error).slice(0, 200)}`); await pause(1_000); }
    }
  }
  return taken;
}

/** One instance with twelve incidents and twelve tasks on a queue of its own, whose Worker can be taken away and given back. */
async function scene(environment: Environment, name: string) {
  const queue = `silent-inputs-${name}-${randomUUID()}`;
  const calls = new Map<string, number>();
  let isMended = false;
  const serve = async (): Promise<() => Promise<void>> => {
    const worker = await createHostWorker({ connection: environment.nativeConnection, taskQueue: queue, scriptTimeoutMs: 1_000, callsPerHandler: many, effects: [{ ...probe, timeoutMs: 10_000,
      handler: async ({ occurrence }) => {
        calls.set(occurrence.elementId, (calls.get(occurrence.elementId) ?? 0) + 1);
        return await Promise.resolve(isMended ? { kind: EffectResultKind.Success, outputs: [] } : { kind: EffectResultKind.TechnicalFailure });
      } }] });
    const running = worker.run();
    return async () => { worker.shutdown(); await running; };
  };
  let end = await serve();
  await setUpEnginePopulation(environment.client, queue);
  const runtime = createEngineHostRuntime({ address: environment.address, tls: null, namespace: environment.namespace ?? "default", connectTimeoutMs: 10_000,
    served: servesEverything, taskQueue: queue, reportFailure: () => undefined });
  const { host } = runtime;
  await started(host);
  const inputs = inputsOf(host, host.population.population);
  const ready = async (): Promise<readonly [number, number]> => {
    const [incidents, work] = [await observeEngineProcessIncidents(inputs.to), await observeOpenWork(inputs.to)];
    return [incidents.status === EngineIncidentObservationStatus.Observed ? incidents.incidents.length : -1, work.status === EngineOpenWorkStatus.Open ? work.openUserTasks.length : -1];
  };
  let open = await ready();
  for (const stop = Date.now() + 60_000; open[0] !== many || open[1] !== many; open = await ready()) {
    assert.ok(Date.now() < stop, `THE FILL IS WRONG, nothing was measured: ${String(open[0])} incidents and ${String(open[1])} tasks are open`);
    await pause(200);
  }
  isMended = true;
  tell(`${name}: ${String(open[0])} incidents and ${String(open[1])} tasks are open, as the engine itself tells`);
  let over = new AbortController();
  let hangs: Promise<number> = Promise.resolve(0);
  return { ...inputs, calls, ready,
    /** From now on nobody answers: nobody asks for Tasks, or somebody takes them and hangs. */
    fallSilent: async (how: "away" | "hangs"): Promise<void> => {
      await end();
      end = async () => await Promise.resolve();
      over = new AbortController();
      if (how === "hangs") hangs = hanging(environment, queue, over.signal);
    },
    wake: async (): Promise<void> => {
      over.abort();
      tell(`${name}: the Worker that hung had taken ${String(await hangs)} Tasks`);
      end = await serve();
    },
    close: async (): Promise<void> => { over.abort(); await hangs; await runtime.close(); await end(); } };
}

/** Sends all at once in this order, a moment apart so that the order holds. */
async function burst(inputs: readonly Input[]): Promise<readonly End[]> {
  const ends: Promise<End>[] = [];
  for (const input of inputs) { ends.push(sent(input)); await pause(50); }
  return await Promise.all(ends);
}
const range = (first: number, count: number): number[] => Array.from({ length: count }, (_, index) => first + index);

/** Three Retries as the platform allows, a Cancel, then completions until the server has no place, and how long it stays so once every caller has gone. */
async function keeps(environment: Environment, how: "away" | "hangs", name: string): Promise<void> {
  const own = await scene(environment, name);
  try {
    await own.fallSilent(how);
    const first = await burst([...range(0, 3).map(own.retry), own.cancel, ...range(0, 9).map((place) => own.complete(place))]);
    tell(`${name}: ${counts(first)}; the first without a place was told: ${first.find(({ end }) => end === "noPlace")?.text ?? "none"}`);
    const places = first.filter(({ end }) => end === "silent").length;
    const completions = first.filter(({ id, end }) => id.startsWith("complete") && end === "silent").length;
    const hasCancel = first.some(({ id, end }) => id === "cancel" && end === "silent");
    bar(how === "away" ? "T1" : "T2", hasCancel && completions >= 1, `${name}: beside three Retries without an answer the Cancel ${hasCancel ? "found" : "did not find"} a place, and so did ${String(completions)} completions; ${String(places)} places in all`);
    // One more is asked for every ten seconds, each under an identifier of its own. It stays there once it finds a place.
    const began = Date.now();
    let foundAfter: number | null = null;
    for (let number = 1; Date.now() - began < 300_000; number += 1) {
      const { end, text } = await sent(own.complete(11, `-${String(number)}`), 2_000);
      if (number === 1) tell(`${name}: one more, 1 s after the callers had gone: ${end}, ${text}`);
      if (end !== "noPlace") { foundAfter = Date.now() - began; tell(`${name}: one more found a place after ${s(foundAfter)}: ${end}, ${text}`); break; }
      await pause(8_000);
    }
    tell(`${name}: how long Temporal keeps inputs whose caller has gone: ${foundAfter === null ? "all through the 300 s in which it was asked" : `until ${s(foundAfter)} after the last caller had gone`}`);
    await own.wake();
    const again = await burst([...range(0, 3).map(own.retry), own.cancel, ...range(0, 9).map((place) => own.complete(place))]);
    tell(`${name}: sent again under the same identifiers once the Worker was back: ${again.map(({ id, end, ms, text }) => `${id} ${end} ${s(ms)} ${text.slice(0, 60)}`).join(" | ")}`);
  } finally { await own.close(); }
}

/** Three Retries and seven completions wait, the Worker comes back, and the platform sends all again with one new completion of a person. */
async function wakes(environment: Environment): Promise<void> {
  const own = await scene(environment, "wakes");
  try {
    await own.fallSilent("away");
    const waiting = [...range(0, 3).map(own.retry), ...range(0, 7).map((place) => own.complete(place))];
    tell(`wakes: before the Worker is back: ${counts(await burst(waiting))}`);
    await own.wake();
    let open: readonly Input[] = [...waiting, own.complete(7)];
    let [busyPersons, rounds] = [0, 0];
    const busy: string[] = [];
    for (; open.length > 0 && rounds < 10; rounds += 1) {
      const ends = await burst(open);
      if (rounds === 0) tell(`wakes: the first answers: ${ends.map(({ id, end, ms, text }) => `${id} ${end} ${s(ms)} ${text.slice(0, 60)}`).join(" | ")}`);
      for (const { id, end } of ends) if (end === "busy" || end === "noPlace") { busy.push(`${id} in round ${String(rounds + 1)}`); if (id.startsWith("complete")) busyPersons += 1; }
      open = open.filter(({ id }) => ends.find((each) => each.id === id)?.end !== "answered");
      if (open.length > 0) await pause(1_000);
    }
    tell(`wakes: completions answered "busy": ${String(busyPersons)} of 8; all that were: ${JSON.stringify(busy)}; rounds: ${String(rounds)}`);
    bar("T3", open.length === 0 && rounds <= 3, `${String(waiting.length + 1 - open.length)} of ${String(waiting.length + 1)} had their answer after ${String(rounds)} rounds; at most 3 rounds are allowed`);
    let state = await own.ready();
    for (const stop = Date.now() + 20_000; Date.now() < stop && (state[0] !== many - 3 || state[1] !== many - 8); state = await own.ready()) await pause(500);
    const called = range(0, many).map((place) => own.calls.get(failing[place]!) ?? 0);
    bar("T4", state[0] === many - 3 && state[1] === many - 8 && called.every((times, place) => times === (place < 3 ? 4 : 3)),
      `${String(state[0])} incidents and ${String(state[1])} tasks are open, ${String(many - 3)} and ${String(many - 8)} are wanted; the steps were called ${called.join(", ")} times, 4 for the three that were retried and 3 for the others are wanted`);
  } finally { await own.close(); }
}

/** Ten Retries without the platform's limit of three, and then the Cancel and a person's completion. */
async function unlimited(environment: Environment): Promise<void> {
  const own = await scene(environment, "unlimited");
  try {
    await own.fallSilent("away");
    const first = await burst([...range(0, 10).map(own.retry), own.cancel, own.complete(0)]);
    tell(`unlimited: ${counts(first)}`);
    const found = (id: string) => first.some((each) => each.id === id && each.end === "silent");
    bar("T5", found("cancel"), `after ten Retries the Cancel ${found("cancel") ? "found" : "did not find"} a place`, true);
    bar("T6", found(own.complete(0).id), `after ten Retries a person's completion ${found(own.complete(0).id) ? "found" : "did not find"} a place`, true);
  } finally { await own.close(); }
}

await checkModel();
if (mode === "temporal") {
  const environment = await createCachedLocalEnvironment({ identity: "silent-inputs", downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
  const parts = { away: async () => { await keeps(environment, "away", "away"); }, hangs: async () => { await keeps(environment, "hangs", "hangs"); }, wakes: async () => { await wakes(environment); }, unlimited: async () => { await unlimited(environment); } };
  await Promise.all(Object.entries(parts).map(async ([name, run], place) => {
    await pause(place * 5_000);
    await Promise.race([run(), pause(600_000).then(() => { throw new Error("cut off after 600 s"); })])
      .catch((error: unknown) => { tell(`PART NOT WHOLE, ${name}: ${String(error instanceof Error ? error.stack : error).slice(0, 900)}`); });
  }));
  for (const [name, result] of results) if (result === "NOT MEASURED") console.log(`RESULT temporal: ${name}: NOT MEASURED`);
  await Promise.race([environment.teardown(), pause(20_000)]);
  process.exit([...results.values()].includes("NOT MEASURED") ? 1 : 0);
}
