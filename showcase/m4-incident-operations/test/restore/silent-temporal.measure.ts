/**
 * What people are told, and what becomes of it, while Temporal itself gives no answer, gives one late, or comes back (`.github/silent-temporal-1.md`).
 * usage: node silent-temporal.measure.ts. A figure begins with READING, a verdict with RESULT.
 * The platform's server and its recovery Worker are the built programs over PostgreSQL. They reach a real Temporal through a line of this program, which can hold
 * or delay what goes either way. The engine's Worker has a connection of its own, so the engine works on.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { connect, createServer } from "node:net";
import type { AddressInfo, Socket } from "node:net";
import { fileURLToPath } from "node:url";
import { setTimeout as pause } from "node:timers/promises";

import { engineDefinitionScheduleId, engineProcessWorkflowId } from "@bpmn-lean/engine-api";
import {
  definitionScheduleOccurrencesPath, definitionSchedulePath, definitionSchedulesPath, definitionTimerStartPath, definitionVersionStartPath, failingInstancesPath, messageStartPublicationPath, timerStartsPath,
} from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";

import { createCachedLocalEnvironment, environmentNamespace, noEffects, ShowcaseWorker } from "../../src/host-worker.ts";
import { migrate, withDatabase, withPlatform } from "./restore-support.ts";
import type { Platform, Temporal } from "./restore-support.ts";

const names = ["B0", "S1", "S2", "S3", "R1", "W1", "L1", "L2", "L3"] as const;
type Name = typeof names[number];
const results = new Map<string, string>(names.map((name) => [name, "NOT MEASURED"]));
const tell = (text: string) => { console.log(`READING silent: ${text}`); };
const bar = (name: Name, holds: boolean, figures: string) => {
  results.set(name, `${holds ? "HOLDS" : "FALLS"}: ${figures}`);
  console.log(`RESULT silent: ${name}: ${results.get(name)!}`);
};
const s = (ms: number): string => `${(ms / 1_000).toFixed(1)} s`;

const base = process.env.BPMN_TEST_POSTGRES_URL!;
const databaseName = `bpmn_silent_${String(process.pid)}`;
const databaseUrl = new URL(base);
databaseUrl.pathname = `/${databaseName}`;
const database = databaseUrl.toString();
/** The queue that `withPlatform` names to the platform. */
const taskQueue = "bpmn-semantic";

/** What goes one way, each part with when it may arrive; an end of the connection goes the same way. */
class Way {
  isHeld = false;
  delayMs = 0;
  readonly #underWay: { at: number; to: Socket; bytes: Buffer | null }[] = [];

  give(to: Socket, bytes: Buffer | null): void {
    this.#underWay.push({ at: Date.now() + this.delayMs, to, bytes });
    this.pass();
  }

  pass(): void {
    while (!this.isHeld && this.#underWay[0] !== undefined && this.#underWay[0].at <= Date.now()) {
      const { to, bytes } = this.#underWay.shift()!;
      if (bytes === null) to.destroy();
      else if (!to.destroyed) to.write(bytes);
    }
  }
}

/** The line between the platform and Temporal. */
async function line(address: string) {
  const [asked, answered] = [new Way(), new Way()];
  const [host, port] = address.split(":") as [string, string];
  const open = new Set<Socket>();
  const carry = (from: Socket, to: Socket, way: Way): void => {
    open.add(from);
    from.on("data", (bytes: Buffer) => { way.give(to, bytes); }).on("error", () => undefined).on("close", () => { open.delete(from); way.give(to, null); });
  };
  const server = createServer((near) => {
    const far = connect({ host, port: Number(port) });
    carry(near, far, asked);
    carry(far, near, answered);
  });
  await new Promise<void>((resolve, reject) => { server.once("error", reject).listen(0, "127.0.0.1", resolve); });
  const passing = setInterval(() => { asked.pass(); answered.pass(); }, 5);
  return {
    address: `127.0.0.1:${String((server.address() as AddressInfo).port)}`, asked, answered,
    close: () => { clearInterval(passing); server.close(); for (const socket of open) socket.destroy(); },
  };
}
type Line = Awaited<ReturnType<typeof line>>;

const definitions = (processId: string, inside: string) => `<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:silent"><process id="${processId}" isExecutable="true">${inside}</process></definitions>`;
/** A timer that is not due while the trial runs. */
const timed = (processId: string, timer: string, name = "one") => definitions(processId, `<startEvent id="S" name="${name}"><timerEventDefinition id="T">${timer}</timerEventDefinition></startEvent><sequenceFlow id="F" sourceRef="S" targetRef="E"/><endEvent id="E"/>`);
const daily = (name = "one") => timed("Daily", "<timeCycle>R/P1D</timeCycle>", name);
const later = () => timed("Later", "<timeDuration>PT6H</timeDuration>");
const byHand = () => definitions("Hand", `<startEvent id="S"/><sequenceFlow id="F" sourceRef="S" targetRef="Task"/><userTask id="Task" camunda:candidateGroups="reviewers"/><sequenceFlow id="G" sourceRef="Task" targetRef="E"/><endEvent id="E"/>`);

const environment = await createCachedLocalEnvironment({ identity: "silent-temporal", downloadDirectory: fileURLToPath(new URL("../../../../.cache/temporal-cli/", import.meta.url)) });
const namespace = environmentNamespace(environment);

async function until(what: string, limitMs: number, isSo: () => Promise<boolean>, everyMs = 500): Promise<boolean> {
  for (const stop = Date.now() + limitMs; Date.now() < stop; await pause(everyMs)) if (await isSo()) return true;
  tell(`${what} was not seen within ${s(limitMs)}`);
  return false;
}

// The rest of the name is a checksum over the population and the instance.
const processPrefix = `${engineProcessWorkflowId(taskQueue, "x").split(":")[0]!}:`;
/** Every instance that Temporal itself has, whatever the platform was told. */
async function instances(): Promise<ReadonlySet<string>> {
  const found = new Set<string>();
  for await (const { workflowId } of environment.client.workflow.list()) if (workflowId.startsWith(processPrefix)) found.add(workflowId);
  return found;
}
const without = (now: ReadonlySet<string>, before: ReadonlySet<string>) => [...now].filter((id) => !before.has(id));

type Told = Readonly<{ id: string; status: number; code: string; state: string; pending: boolean | null; instance: string | null; words: string; tookMs: number; answeredAt: number }>;
type Press = Readonly<{ id: string; give: () => Promise<Told> }>;
const words = ({ id, status, code, state, pending, tookMs }: Told): string => `${id} ${String(status)} ${code || state}${pending === null ? "" : pending ? " pending" : " confirmed"} ${s(tookMs)}`;

async function play(platform: Platform, wire: Line): Promise<void> {
  const press = async (id: string, method: string, path: string, body?: string, type = "application/json"): Promise<Told> => {
    const began = Date.now();
    const response = await fetch(`${platform.address}${path}`, { method, signal: AbortSignal.timeout(40_000), ...(body === undefined ? {} : { body, headers: { "content-type": type } }) });
    const read = await response.json() as Readonly<{
      error?: Readonly<{ code: string; message: string }>; status?: string; timerStart?: Readonly<{ pending: boolean }>; instance?: Readonly<{ processInstanceId: string }> | null; definition?: DeployedDefinitionVersion;
    }>;
    return {
      id, status: response.status, code: read.error?.code ?? "", state: read.status ?? "", pending: read.timerStart?.pending ?? null, instance: read.instance?.processInstanceId ?? null, words: read.error?.message ?? "",
      tookMs: Date.now() - began, answeredAt: Date.now(),
    };
  };
  const deploy = async (sourceId: string, source: string): Promise<DeployedDefinitionVersion> => {
    const { status, body } = await platform.ask("POST", `/api/v1/definitions?sourceId=${sourceId}&semanticProfile=cibseven-2.2.0`, { type: "application/bpmn+xml", content: source });
    assert.equal(status, 201, JSON.stringify(body));
    return (body as Readonly<{ definition: DeployedDefinitionVersion }>).definition;
  };
  await deploy("daily.bpmn", daily());
  await deploy("later.bpmn", later());
  await deploy("hand.bpmn", byHand());
  const message = await deploy("message.bpmn", await readFile(new URL("../../../../scenarios/message-start-event/process.bpmn", import.meta.url), "utf8"));
  const dates = definitionScheduleOccurrencesPath("Later", 1);
  const { dueAt } = ((await platform.ask("GET", dates)).body as Readonly<{ occurrences: readonly Readonly<{ dueAt: string }>[] }>).occurrences[0]!;

  const byHandPress = (name: string): Press => ({ id: name, give: async () => await press(name, "PUT", definitionVersionStartPath("Hand", 1, name), JSON.stringify({ initialVariables: [] })) });
  const messagePress = (name: string): Press => ({ id: name, give: async () => await press(name, "PUT", messageStartPublicationPath(name), JSON.stringify({ definition: { processId: message.processId, version: message.version }, messageStart: message.startCapabilities.messageStarts[0] })) });
  const planPress = (name: string): Press => ({ id: name, give: async () => await press(name, "PUT", definitionSchedulePath("Later", 1, name), JSON.stringify({ dueAt })) });
  const cancelPress = (name: string): Press => ({ id: `cancel-${name}`, give: async () => await press(`cancel-${name}`, "DELETE", definitionSchedulePath("Later", 1, name)) });
  const timerPress = (state: "held" | "active", revision: number, name: string): Press => ({ id: name, give: async () => await press(name, "PUT", definitionTimerStartPath("Daily", 1), JSON.stringify({ state, revision })) });
  const reading = (name: string, path: string): Press => ({ id: name, give: async () => await press(name, "GET", path) });
  const all = async (presses: readonly Press[]) => await Promise.all(presses.map(async ({ give }) => await give()));
  /** Presses again what has no end yet, as a person does, until all have one. */
  const toTheEnd = async (presses: readonly Press[], isEnd: (told: Told) => boolean, limitMs: number): Promise<Map<string, Told>> => {
    const ended = new Map<string, Told>();
    for (const stop = Date.now() + limitMs; ended.size < presses.length && Date.now() < stop;) {
      for (const told of await all(presses.filter(({ id }) => !ended.has(id)))) if (isEnd(told)) ended.set(told.id, told);
      if (ended.size < presses.length) await pause(2_000);
    }
    tell(`pressed again to the end: ${presses.map(({ id }) => ended.has(id) ? words(ended.get(id)!) : `${id} HAS NO END`).join(" | ")}`);
    return ended;
  };
  const isDone = ({ status, state, pending }: Told): boolean => (status === 200 || status === 201) && pending !== true && !["pending", "indeterminate"].includes(state);
  const fits = (told: Told, wanted: readonly (string | number | boolean)[]): boolean => wanted.every((one) => one === told.status || one === told.code || one === told.state || one === told.pending);

  // Everything once while Temporal answers as usual, so that later times can be compared.
  const usual = await all([byHandPress("usual-hand"), messagePress("usual-message"), timerPress("held", 1, "usual-hold"), reading("usual-dates", dates), reading("usual-failing", failingInstancesPath()), planPress("kept")]);
  const usualEnd = await toTheEnd([timerPress("active", 2, "usual-resume")], isDone, 60_000);
  tell(`as usual: ${usual.map(words).join(" | ")}`);
  const seen = await instances();
  bar("B0", usual.every(isDone) && usualEnd.size === 1 && seen.size === 2, `${String(usual.filter(isDone).length)} of ${String(usual.length)} presses have their usual answer and the timer was resumed; the trial sees ${String(seen.size)} instances in Temporal, 2 are wanted`);

  // 1. Temporal hangs: nothing that is asked reaches it before the line opens.
  // One answer about the failing instances serves everybody for a moment, so the one from above has to be over.
  await pause(11_000);
  const before = await instances();
  wire.asked.isHeld = wire.answered.isHeld = true;
  const silentSince = Date.now();
  const silent: readonly (readonly [Press, ...(string | number | boolean)[]])[] = [
    [byHandPress("silent-hand"), 503, "startUndecided"], [messagePress("silent-message"), 503, "startUndecided"], [timerPress("held", 3, "silent-hold"), 200, true],
    [planPress("silent-plan"), 503, "engineUnanswered"], [cancelPress("kept"), 503, "startUndecided"], [reading("silent-planned", definitionSchedulesPath("Later", 1)), 503, "engineUnanswered"],
    [reading("silent-dates", dates), 503, "engineUnanswered"], [reading("silent-failing", failingInstancesPath()), 503, "engineUnanswered"],
  ];
  // A deployment has a limit of its own, which this change leaves as it is.
  const besides = press("silent-deployment", "POST", "/api/v1/definitions?sourceId=other.bpmn&semanticProfile=cibseven-2.2.0", timed("Other", "<timeCycle>R/P1D</timeCycle>"), "application/bpmn+xml");
  const told = await all(silent.map(([one]) => one));
  tell(`while Temporal was silent: ${told.map(words).join(" | ")}`);
  tell(`what they read: ${told.filter(({ words: read }) => read !== "").map(({ id, words: read }) => `${id}: ${read}`).join(" | ")}`);
  tell(`a deployment meanwhile: ${words(await besides)}`);
  const unfit = told.filter((one, place) => !fits(one, silent[place]!.slice(1) as (string | number | boolean)[]));
  const late = told.filter(({ tookMs }) => tookMs > 26_000);
  bar("S1", unfit.length === 0 && late.length === 0, `of ${String(told.length)} answers ${String(unfit.length)} are not the wanted ones${unfit.length === 0 ? "" : ` (${unfit.map(words).join(", ")})`} and ${String(late.length)} came after more than 26 s`);
  wire.asked.isHeld = wire.answered.isHeld = false;
  tell(`Temporal was silent for ${s(Date.now() - silentSince)}`);
  const plannedIds = async () => ((await platform.ask("GET", definitionSchedulesPath("Later", 1))).body as Readonly<{ schedules?: readonly Readonly<{ scheduleId: string; status: string }>[] }>).schedules?.map(({ scheduleId, status }) => `${scheduleId} ${status}`) ?? null;
  await pause(20_000);
  let listed: readonly string[] | null = null;
  await until("the list of planned starts", 60_000, async () => { listed = await plannedIds(); return listed !== null; });
  if (listed !== null) bar("S3", !(listed as readonly string[]).some((one) => one.startsWith("silent-plan")), `20 s after Temporal answered again the planned starts are: ${(listed as readonly string[]).join(", ") || "none"}; "silent-plan", of which its person read that nothing was planned, is not wanted`);
  const again = await toTheEnd([byHandPress("silent-hand"), messagePress("silent-message"), timerPress("held", 3, "silent-hold"), cancelPress("kept")], isDone, 120_000);
  const replanned = await toTheEnd([planPress("silent-plan")], isDone, 60_000);
  await pause(5_000);
  const begun = without(await instances(), before);
  bar("S2", again.size === 4 && again.get("cancel-kept")?.state === "cancelled" && replanned.get("silent-plan")?.state === "scheduled" && begun.length === 2,
    `${String(again.size + replanned.size)} of 5 have their end after the same press again; Temporal has ${String(begun.length)} new instances, 2 are wanted, one by hand and one by the Message`);
  await toTheEnd([cancelPress("silent-plan")], isDone, 60_000);

  // 2. Temporal stops for 15 s while people wait, and comes back.
  const beforeStop = await instances();
  wire.asked.isHeld = wire.answered.isHeld = true;
  const waiting = all([byHandPress("stop-hand"), messagePress("stop-message"), timerPress("active", 4, "stop-resume"), planPress("stop-plan"), reading("stop-dates", dates), reading("stop-failing", failingInstancesPath())]);
  await pause(15_000);
  wire.asked.isHeld = wire.answered.isHeld = false;
  const stopped = await waiting;
  await pause(3_000);
  const begunByStop = without(await instances(), beforeStop);
  bar("R1", stopped.every(isDone) && stopped.every(({ tookMs }) => tookMs <= 26_000) && begunByStop.length === 2,
    `after a stop of 15 s ${String(stopped.filter(isDone).length)} of ${String(stopped.length)} presses have their usual answer without a second press: ${stopped.map(words).join(" | ")}; ${String(begunByStop.length)} new instances, 2 are wanted`);
  await toTheEnd([byHandPress("stop-hand"), messagePress("stop-message"), timerPress("active", 4, "stop-resume"), cancelPress("stop-plan")], isDone, 120_000);

  // 3. Every answer of Temporal comes 1 s late.
  wire.answered.delayMs = 1_000;
  const slow = await all([byHandPress("slow-hand"), messagePress("slow-message"), timerPress("held", 5, "slow-hold"), planPress("slow-plan"), reading("slow-dates", dates), reading("slow-failing", failingInstancesPath())]);
  const slowCancel = (await all([cancelPress("slow-plan")]))[0]!;
  wire.answered.delayMs = 0;
  bar("W1", [...slow, slowCancel].every(isDone), `with each answer of Temporal 1 s late ${String([...slow, slowCancel].filter(isDone).length)} of 7 presses have their usual answer: ${[...slow, slowCancel].map(words).join(" | ")}`);
  await toTheEnd([timerPress("held", 5, "slow-hold"), cancelPress("slow-plan")], isDone, 60_000);

  // 4. Temporal takes a start, and its answer gets lost: the answers are 3 s late, and are held as soon as Temporal itself shows the instance.
  const lost = async (presses: readonly Press[], isTaken: () => Promise<boolean>): Promise<Readonly<{ isTaken: boolean; told: readonly Told[]; again: readonly Told[] }>> => {
    wire.answered.delayMs = 3_000;
    const answers = all(presses);
    const taken = await until("what Temporal took", 22_000, isTaken, 100);
    wire.answered.isHeld = true;
    const heldAt = Date.now();
    const first = await answers;
    // An answer before the line was held was not lost.
    const wasLost = taken && first.every(({ answeredAt }) => answeredAt > heldAt + 500);
    const second = await all(presses);
    wire.answered.isHeld = false;
    wire.answered.delayMs = 0;
    return { isTaken: wasLost, told: first, again: second };
  };
  for (const [bars, name, starts] of [["L1", "a start by hand", [byHandPress("lost-hand")]], ["L2", "a Message start", [messagePress("lost-message")]]] as const) {
    const had = await instances();
    const found = await lost(starts, async () => without(await instances(), had).length === starts.length);
    tell(`${name}, taken by Temporal, whose answers were lost: ${[...found.told, ...found.again].map(words).join(" | ")}`);
    const ends = await toTheEnd(starts, isDone, 120_000);
    await pause(5_000);
    const now = without(await instances(), had);
    const named = [...ends.values()].map(({ instance }) => instance === null ? "none" : engineProcessWorkflowId(taskQueue, instance));
    const figures = `${String(now.length)} new instances in Temporal, ${String(starts.length)} are wanted; the same presses again named ${String(named.filter((id) => now.includes(id)).length)} of them; while the answers were lost ${String([...found.told, ...found.again].filter((one) => fits(one, [503, "startUndecided"])).length)} of ${String(starts.length * 2)} were told 503 startUndecided`;
    if (found.isTaken) bar(bars, now.length === starts.length && named.every((id) => now.includes(id)) && [...found.told, ...found.again].every((one) => fits(one, [503, "startUndecided"])), figures);
    else tell(`${bars} had no case of its own: ${figures}`);
  }
  const hostId = engineDefinitionScheduleId({ processId: "Later", version: 1, scheduleId: "lost-plan" });
  const stands = async (): Promise<boolean> => await environment.client.schedule.getHandle(hostId).describe().then(() => true, () => false);
  const plan = await lost([planPress("lost-plan")], stands);
  const planEnd = await toTheEnd([planPress("lost-plan")], isDone, 120_000);
  const planFigures = `while its answer was lost it was told ${[...plan.told, ...plan.again].map(words).join(" | ")}, 503 startUndecided is wanted; the same press again tells ${planEnd.get("lost-plan")?.state ?? "no end"}, and the list ${(await plannedIds())?.join(", ") ?? "nothing"}`;
  if (plan.isTaken) bar("L3", [...plan.told, ...plan.again].every((one) => fits(one, [503, "startUndecided"])) && planEnd.get("lost-plan")?.state === "scheduled" && ((await plannedIds()) ?? []).filter((one) => one === "lost-plan scheduled").length === 1, planFigures);
  else tell(`L3 had no case of its own: ${planFigures}`);
  tell(`the timers at the end: ${JSON.stringify((await platform.ask("GET", timerStartsPath())).body).slice(0, 900)}`);
  const lines = platform.output().split("\n").filter((one) => /"event":"(serviceFailure|requestFailure|internalFailure)"/u.test(one));
  tell(`the platform's log has ${String(lines.length)} lines of failures: ${lines.slice(0, 12).map((one) => one.slice(0, 260)).join(" | ")}`);
}

let worker: ShowcaseWorker | null = null;
let wire: Line | null = null;
const limit = setTimeout(() => { console.log("READING silent: PART NOT WHOLE, cut off after 1100 s"); process.exit(1); }, 1_100_000);
try {
  await withDatabase(base, async (sql) => await sql(`CREATE DATABASE ${databaseName}`));
  await migrate(database);
  worker = await ShowcaseWorker.start(environment, { taskQueue, identity: "silent-temporal-worker", effects: noEffects });
  wire = await line(environment.address);
  const through = wire;
  await withPlatform(database, { address: wire.address, namespace } as Temporal, async (platform) => { await play(platform, through); });
} catch (error) {
  tell(`PART NOT WHOLE: ${String(error instanceof Error ? error.stack : error).slice(0, 3_000)}`);
}
clearTimeout(limit);
for (const [name, result] of results) if (result === "NOT MEASURED") console.log(`RESULT silent: ${name}: NOT MEASURED`);
wire?.close();
await Promise.race([(async () => { await worker?.shutdown(); await environment.teardown(); })().catch(() => undefined), pause(20_000)]);
process.exit([...results.values()].includes("NOT MEASURED") ? 1 : 0);
