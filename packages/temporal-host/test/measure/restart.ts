/**
 * What a customer notices when the engine's only Worker is stopped and started (`RESTART-1.md`), and whether a Message that was
 * answered stands in its instance's history (`RESTART-2.md`). It runs on the mainline's code.
 *   small   one restart with little to do; it proves the arrangement, and the arms begin only if it stands.
 *   run     the arm that SHARE, WAITING and BY name, with one restart for each of LOADS (quiet or load).
 * Never merged.
 */
import { randomUUID } from "node:crypto";

import { Client, Connection, WorkflowNotFoundError } from "@temporalio/client";

import { PopulationClient, ProcessClient, Scheduling, processInstanceWorkflowId, setUpEnginePopulation } from "@bpmn-lean/temporal-host/client";

import { Held, Kind, deliveredWord, lost, nobody, noticed, storedDelivery, sums, tasksSince, word, type Asked, type Delivered } from "./restart-rows.ts";
import { runOf, type Run } from "./task-rows.ts";
import { kindOf, sleep } from "./throughput-load.ts";
import { keyOf, keyedPublicationOf, paid, publicationOf, standing as model, startOf } from "./throughput-model.ts";
import { Workers, address, docker, grown, logsOf, namespace, output, period, prepared, refusals, sampled } from "./throughput-parts.ts";

const { populationIngressWorkflowId } = await import(new URL("../../dist/population-address.js", import.meta.url).href) as typeof import("../../src/population-address.ts");

const isSmall = process.argv[2] === "small";
const share = Number(process.env["SHARE"] ?? "0") || null;
const waiting = isSmall ? 10 : Number(process.env["WAITING"] ?? "30");
const by = process.env["BY"] ?? "key";
if (by !== "key" && by !== "variable") throw new Error(`no such way: ${by}`);
const arm = isSmall ? "SMALL ROUND, NOT A RESULT" : `${share === null ? "no limit" : `${String(share)} of a processor`}, ${String(waiting)} waiting, by ${by}`;
const endMs = Date.now() + Number(process.env["SECONDS_LEFT"] ?? "700") * 1_000;
const secondsLeft = (): number => Math.round((endMs - Date.now()) / 1_000);
const seconds = (ms: number): number => Math.round(ms / 100) / 10;
const print = (head: "READING" | "RESULT", what: string, told: unknown): void => { console.log(`${isSmall && head === "RESULT" ? "READING" : head} ${arm}, ${what}: ${typeof told === "string" ? told : JSON.stringify(told)}`); };
const faults: string[] = [];
/** A fact about the arrangement, without which no number means anything. */
const fact = (what: string, isSo: boolean, found: unknown): void => { if (!isSo) faults.push(`${what}: ${JSON.stringify(found)}`); print("READING", `fact: ${what}`, `${JSON.stringify(found)} ${isSo ? "as it must be" : "WRONG"}`); };
async function until(limitS: number, reached: () => Promise<boolean> | boolean): Promise<boolean> {
  for (const end = Date.now() + limitS * 1_000; Date.now() < end; await sleep(200)) if (await reached()) return true;
  return false;
}

const name = `restart-${randomUUID().slice(0, 8)}`;
const client = new Client({ connection: await Connection.connect({ address }), namespace });
const ingress = client.workflow.getHandle(populationIngressWorkflowId(name));
const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
const [population, processes, workers] = [new PopulationClient(client, name, config), new ProcessClient(client, name), new Workers(process.env["WORKER_IMAGE"] ?? "")];
const worker = "worker-1";

/** Everything that was ever asked, and the instances whose start was answered and for which no Message was sent, the oldest first. */
const book: Asked[] = [];
const free: string[] = [];
let isOver = false;
const open = new Set<Promise<void>>();
let deploymentId = 0;
let program: Awaited<ReturnType<typeof model>>;

/** Sends until there is the right answer, as the platform does, and keeps every other word. */
function ask(kind: Kind, instance: string, attempt: () => Promise<{ readonly isRight: boolean; readonly told: string }>, then: () => void = () => undefined): Asked {
  const asked: Asked = { kind, instance, sentMs: Date.now(), answeredMs: null, refusals: [], failures: new Map(), last: null };
  book.push(asked);
  const done = (async () => {
    while (!isOver) {
      try {
        const { isRight, told } = await attempt();
        if (isRight) { asked.answeredMs = Date.now(); then(); return; }
        asked.refusals.push(told);
        asked.last = told;
        if (told === nobody) return;
      } catch (error) {
        asked.last = kindOf(error);
        asked.failures.set(asked.last, (asked.failures.get(asked.last) ?? 0) + 1);
      }
      await sleep(500);
    }
  })().finally(() => { open.delete(done); });
  open.add(done);
  return asked;
}
function start(instance: string): Asked {
  const workflowId = processInstanceWorkflowId(name, instance);
  return ask(Kind.Start, instance, async () => {
    const { outcome, code } = await processes.start({ workflowId, program, config, population: { population: name, deploymentId }, start: startOf(instance) });
    if (outcome === "committed") return { isRight: true, told: "committed" };
    if (code !== "workflow-already-started") return { isRight: false, told: `${outcome} ${String(code)}` };
    // Its first answer was lost on the way; it counts once the engine says that it was given.
    if (!(await processes.hostView(workflowId)).startAnswered) throw new Error("started, and not answered yet");
    return { isRight: true, told: "committed" };
  }, () => { free.push(instance); });
}
function message(instance: string, way: string): Asked {
  const command = way === "key" ? keyedPublicationOf(`to-${instance}`, paid, keyOf(instance)) : publicationOf(`to-${instance}`, paid, instance);
  return ask(Kind.Message, instance, async () => {
    const answer = await population.command("publish", command);
    const told = "resolution" in answer ? String((answer.resolution as { readonly kind?: string }).kind) : `refused ${JSON.stringify(answer).slice(0, 120)}`;
    return { isRight: told === "committed", told };
  });
}

/** What the server itself holds of an instance; it asks no Worker. */
async function heldOf(instance: string): Promise<Held> {
  try {
    const { status: { name: status } } = await client.workflow.getHandle(processInstanceWorkflowId(name, instance)).describe();
    return status === "RUNNING" ? Held.Waits : status === "COMPLETED" ? Held.Ended : Held.Other;
  } catch (error) {
    if (error instanceof WorkflowNotFoundError) return Held.Absent;
    throw error;
  }
}
async function heldOfAll(instances: readonly string[]): Promise<ReadonlyMap<string, Held>> {
  const [held, left] = [new Map<string, Held>(), [...instances]];
  await Promise.all(Array.from({ length: 16 }, async () => {
    for (let next = left.pop(); next !== undefined; next = left.pop()) {
      const instance = next;
      for (let attempt = 1; !held.has(instance); attempt += 1) await heldOf(instance).then((each) => { held.set(instance, each); }, async (error: unknown) => { if (attempt === 5) throw error; await sleep(500); });
    }
  }));
  return held;
}
const runningByServer = async (): Promise<number> => (await client.workflow.count(`WorkflowId STARTS_WITH "bpmn-process-sha256:" AND ExecutionStatus = "Running"`)).count;

/** The ingress's Runs from `runId` on. */
async function runsFrom(firstRunId: string): Promise<readonly Run[]> {
  const runs: Run[] = [];
  for (let runId: string | null = firstRunId; runId !== null;) {
    const events: NonNullable<Awaited<ReturnType<typeof ingress.fetchHistory>>["events"]> = (await client.workflow.getHandle(ingress.workflowId, runId).fetchHistory()).events ?? [];
    runs.push(runOf(runId, events));
    runId = events.at(-1)?.workflowExecutionContinuedAsNewEventAttributes?.newExecutionRunId ?? null;
  }
  return runs;
}
const cpuS = async (): Promise<number> => (await sampled([worker])).used.get(worker)?.cpuS ?? 0;

/** What stands at the ingress while nobody is answered, by the server and by itself. */
async function standsNow(): Promise<unknown> {
  const { raw: { pendingWorkflowTask: task, pendingActivities } } = await ingress.describe();
  const said = async (what: () => Promise<unknown>): Promise<unknown> => Promise.race([what().catch((error: unknown) => kindOf(error)), sleep(8_000).then(() => "silent for 8 s")]);
  return { task: task == null ? null : { attempt: task.attempt, state: task.state }, activities: (pendingActivities ?? []).slice(0, 8).map(({ activityType, attempt, lastFailure }) => [activityType?.name, attempt, lastFailure?.message?.slice(0, 120)]),
    backlog: await said(() => population.backlog()), sighting: JSON.stringify(await said(() => population.sighting())).slice(0, 500) };
}

async function restart(round: number, isLoaded: boolean): Promise<void> {
  const what = `restart ${String(round)} ${isLoaded ? "under load" : "with little to do"}`;
  await docker("update", "--cpu-period", String(period.usual), "--cpu-quota", "-1", worker);
  const filledMs = Date.now();
  let filling = 0;
  const begun = free.length;
  const wanted = Math.max(0, waiting - begun);
  while (filling < wanted && Date.now() - filledMs < Math.min(150, secondsLeft() - 130) * 1_000) {
    if (open.size < 10) { filling += 1; start(`f${String(round)}-${String(filling)}`); } else await sleep(20);
  }
  await until(30, () => open.size === 0);
  let counted = -1;
  const expected = free.length;
  await until(20, async () => (counted = await runningByServer().catch(() => -1)) === expected);
  const fill = { waiting: expected, byTheServer: counted, seconds: seconds(Date.now() - filledMs) };
  print("READING", `${what}: filled`, fill);
  if (isSmall) {
    fact("waiting instances by this program and by the server", expected === counted && expected >= waiting, fill);
    let events: readonly number[] = [];
    // A Task of its own may end between the two reads.
    const isSame = await until(15, async () => { events = [(await ingress.describe()).historyLength, (await ingress.fetchHistory()).events?.length ?? 0]; return events[0] === events[1]; });
    fact("Events of the ingress by the server and in its history", isSame, events);
  }

  let isTraffic = true;
  const everyMs = isLoaded ? 500 : 2_000;
  const from = book.length;
  const traffic = (async () => {
    const beganMs = Date.now();
    for (let at = 0; isTraffic; at += 1) {
      start(`p${String(round)}-${String(at)}`);
      const target = free.shift();
      if (target !== undefined) message(target, isSmall ? at % 2 === 0 ? "key" : "variable" : by);
      await sleep(beganMs + (at + 1) * everyMs - Date.now());
    }
  })();
  await sleep(20_000);
  const its = (): readonly Asked[] => book.slice(from);
  if (isSmall) {
    const answered = (kind: Kind): number => its().filter((asked) => asked.kind === kind && asked.answeredMs !== null).length;
    await until(40, () => answered(Kind.Start) >= 2 && answered(Kind.Message) >= 4);
    fact("starts and Messages, by key and by a variable in turn, that were answered before the stop", answered(Kind.Start) >= 2 && answered(Kind.Message) >= 4, [answered(Kind.Start), answered(Kind.Message)]);
  }

  const before = await refusals();
  const { runId } = await ingress.describe();
  const underWay = its().filter(({ answeredMs }) => answeredMs === null).length;
  const stopMs = Date.now();
  await docker("stop", "-t", "10", worker);
  const stoppedMs = Date.now();
  const exitCode = Number(await docker("inspect", "--format", "{{.State.ExitCode}}", worker));
  if (share !== null) await docker("update", "--cpu-period", String(period.usual), "--cpu-quota", String(Math.round(share * period.usual)), worker);
  const startMs = Date.now();
  await docker("start", worker);
  const isReady = await until(Math.min(240, secondsLeft() - 60), () => fetch("http://127.0.0.1:9101/readyz", { signal: AbortSignal.timeout(5_000) }).then(({ status }) => status === 204, () => false));
  const readyMs = Date.now();
  const startCpuS = await cpuS();
  fact(`${what}: the Worker is ready again, and its processor time can be read`, isReady && startCpuS > 0, [isReady, startCpuS]);
  const times = { stopMs, stoppedMs, readyMs };
  const firstOf = (kind: Kind): number | null => noticed(its(), kind, times).readyToFirstS;
  let [lookedMs, firstCpuS] = [readyMs, null as number | null];
  const limitMs = readyMs + Math.min(180, secondsLeft() - 75) * 1_000;
  while (Date.now() < limitMs && (firstOf(Kind.Message) === null || firstOf(Kind.Start) === null)) {
    await sleep(200);
    if (Date.now() - lookedMs > 10_000) { lookedMs = Date.now(); print("READING", `${what}: ${String(seconds(lookedMs - readyMs))} s after ready, and not both kinds answered`, await standsNow().catch(kindOf)); }
  }
  firstCpuS = Math.round((await cpuS()) * 10) / 10;
  // The traffic goes on for a while as it was, and then all that is under way is waited for.
  await sleep(Math.max(0, Math.min(15_000, (secondsLeft() - 70) * 1_000)));
  isTraffic = false;
  await traffic;
  const isSettled = await until(Math.max(5, Math.min(60, secondsLeft() - 50)), () => open.size === 0);
  const readMs = Date.now();
  const tasks = tasksSince(await runsFrom(runId), stopMs, readMs);
  const all = its();
  // Everything that was ever answered is looked at again, also what was answered before the stop.
  const inst = [...new Set(book.map(({ instance }) => instance))];
  let gone = lost(book, await heldOfAll(inst));
  if (gone.length > 0) { await sleep(5_000); gone = lost(book, await heldOfAll(inst)); }
  const [messages, starts] = [noticed(all, Kind.Message, times), noticed(all, Kind.Start, times)];
  print("RESULT", what, { word: word([messages.readyToFirstS, starts.readyToFirstS], gone, share === null), stopToFirstMessageS: messages.stopToFirstS, stopToFirstStartS: starts.stopToFirstS,
    readyToFirstMessageS: messages.readyToFirstS, readyToFirstStartS: starts.readyToFirstS, longestWaitOfAMessageS: messages.longestWaitS, longestWaitOfAStartS: starts.longestWaitS, lost: gone.length, neverAnswered: messages.neverAnswered + starts.neverAnswered,
    refusedForGood: sums(all, ({ refusals: told }) => told.map((each) => [each, 1] as const)), stopS: seconds(stoppedMs - stopMs), exitCode, startToReadyS: seconds(readyMs - startMs), startProcessorS: Math.round(startCpuS * 10) / 10 });
  print("READING", `${what}: more`, { sent: [messages.sent, starts.sent], underWayAtTheStop: underWay, everythingAnswered: isSettled, processorSUpToTheFirstAnswers: firstCpuS, secondsUpToThem: seconds(Date.now() - startMs), lostAre: gone.slice(0, 10),
    failedAttempts: sums(all, ({ failures }) => failures), unansweredLast: sums(all.filter(({ answeredMs }) => answeredMs === null), ({ last }) => [[String(last), 1] as const]), waitingAtTheEnd: free.length });
  print("READING", `${what}: Workflow Tasks of the ingress since the stop, in seconds from it`, { count: tasks.length, notCompleted: tasks.filter(({ end }) => end !== "completed").slice(0, 20), first: tasks.slice(0, 12), last: tasks.slice(-2) });
  print("READING", `${what}: Temporal refused or dropped`, grown(before, await refusals()));
  const lines = (await logsOf(worker, stopMs)).split("\n").map((line) => line.replaceAll(/\u001b\[[0-9;]*m/gu, "")).filter((line) => line.trim() !== "");
  const kinds = new Map<string, number>();
  for (const line of lines) { const kind = kindOf(line.slice(0, 220)); kinds.set(kind, (kinds.get(kind) ?? 0) + 1); }
  print("READING", `${what}: what the Worker wrote, ${String(lines.length)} lines`, Object.fromEntries([...kinds].sort(([, left], [, right]) => right - left).slice(0, 15)));
}

/** Reads of every Message that was ever answered whether the server's history of its instance holds it, lifts the limit and waits for their ends. */
async function deliveries(): Promise<void> {
  isOver = true;
  const answered = book.filter(({ kind, answeredMs }) => kind === Kind.Message && answeredMs !== null).map(({ instance }) => instance);
  const read = new Map<string, ReturnType<typeof storedDelivery>>();
  const left = [...answered];
  await Promise.all(Array.from({ length: 8 }, async () => {
    for (let next = left.pop(); next !== undefined; next = left.pop()) {
      const workflowId = processInstanceWorkflowId(name, next);
      // The newest Run first; where it took none, those before it.
      for (let runId: string | undefined = undefined, runs = 0; runs < 5; runs += 1) {
        const events: Parameters<typeof storedDelivery>[0] = (await client.workflow.getHandle(workflowId, runId).fetchHistory()).events ?? [];
        const told = storedDelivery(events);
        if (runs === 0 || told.word !== null) read.set(next, told);
        runId = events[0]?.workflowExecutionStartedEventAttributes?.continuedExecutionRunId || undefined;
        if (told.word !== null || runId === undefined) break;
      }
    }
  }));
  // Without this an answer that this program cannot read would look like a loss.
  if (isSmall) fact("an answered Message is read from its instance's history", answered.length > 0 && answered.every((instance) => read.get(instance)?.word === "committed"), [...read].slice(0, 2));
  const heldAtFirst = await heldOfAll(answered);
  const open = answered.filter((instance) => heldAtFirst.get(instance) !== Held.Ended);
  print("READING", "answered Messages, as the limit still holds", { answered: answered.length, notEnded: open.map((instance) => [instance, heldAtFirst.get(instance), read.get(instance)]) });
  await docker("update", "--cpu-period", String(period.usual), "--cpu-quota", "-1", worker);
  const liftedMs = Date.now();
  let held = heldAtFirst;
  const allEnded = await until(Math.max(20, Math.min(180, secondsLeft() - 30)), async () => { await sleep(2_000); held = await heldOfAll(open); return open.every((instance) => held.get(instance) === Held.Ended); });
  const rows: readonly Delivered[] = answered.map((instance) => ({ instance, word: read.get(instance)?.word ?? null, waitsFor: read.get(instance)?.waitsFor ?? [], ended: (held.get(instance) ?? heldAtFirst.get(instance)) === Held.Ended }));
  print("RESULT", "a Message that was answered", { word: deliveredWord(rows), secondsWithoutLimit: seconds(Date.now() - liftedMs), allEnded, notAsItShould: rows.filter(({ word: told, ended }) => told !== "committed" || !ended).slice(0, 20) });
}

try {
  await prepared();
  await setUpEnginePopulation(client, name);
  await workers.start(name, 1);
  program = await model();
  const deployed = await population.registerDeployment({ deploymentRequestId: "waits", label: null, digest: "waits", program });
  if (!("deploymentId" in deployed)) throw new Error(`the engine refuses the model: ${JSON.stringify(deployed)}`);
  deploymentId = deployed.deploymentId;
  for (const [at, isLoaded] of (isSmall ? [false] : (process.env["LOADS"] ?? "quiet,load").split(",").map((each) => each === "load")).entries()) {
    const needsS = at === 0 ? 0 : share === null ? 170 : 300;
    if (secondsLeft() < needsS) { print("RESULT", `restart ${String(at + 1)} ${isLoaded ? "under load" : "with little to do"}`, `DID NOT RUN, ${String(secondsLeft())} s were left`); continue; }
    await restart(at + 1, isLoaded);
  }
  await deliveries();
  if (isSmall) {
    const ended = book.find(({ kind, answeredMs }) => kind === Kind.Message && answeredMs !== null)?.instance;
    const told = [free[0], ended, "never-was"].map(async (instance) => instance === undefined ? "none" : heldOf(instance));
    fact("one that waits, one that ended and one that never was, as the server tells them", JSON.stringify(await Promise.all(told)) === JSON.stringify([Held.Waits, Held.Ended, Held.Absent]), await Promise.all(told));
  }
} catch (error) {
  faults.push(`FAILED: ${kindOf(error)}`);
  print("RESULT", "FAILED", error instanceof Error ? `${error.message} ${String(error.cause ?? "")}`.replaceAll("\n", " ").slice(0, 900) : String(error));
  process.exitCode = 1;
} finally {
  isOver = true;
  await workers.stop().catch(() => undefined);
}
if (isSmall) {
  console.log(`RESULT THE ARRANGEMENT: ${faults.length === 0 ? "STANDS, the arms may begin" : `DOES NOT STAND, NO ARM RUNS: ${JSON.stringify(faults)}`}`);
  output("stands", String(faults.length === 0));
} else if (faults.length > 0) print("RESULT", "facts that were wrong", faults);
process.exit();
