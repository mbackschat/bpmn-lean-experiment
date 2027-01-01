/**
 * The probe of the scalable intake, version 5, stage 1, on a branch that is never merged. `node intake.ts <mode>`, settings below:
 *
 *   growth   1, 2 and 4 Workers, each with SHARE of a processor: the Process with its Messages (KIND) directly behind and directly before
 *            the same Process without them, which is the comparison. ORDER is the order of the Workers.
 *   brake    the comparison alone with the usual and the finer periods of Docker's brake, against the baseline of 1 January 2027.
 *   counting starts at fixed rates, 1 and 4 Workers: requests to Temporal's matching part, Events and processor time of one instance, and the
 *            Events a second of the busiest Workflow of each type. A number for one instance, or for one Workflow, that grows with the
 *            rate or the Workers refutes the design, whatever the machine could carry.
 *   premises what the design takes for granted of Temporal: the closed name (rule 17), the order of Signals (rule 1), the answer of a Query
 *            whose Workflow Task is refused (rule 7), and what one registration costs.
 *   ceilings how many entries a second one part takes, and how many Messages by variable one name takes.
 *
 * The lines that begin with READING are the result; a bad number is a result, and no failure.
 */
import { randomUUID } from "node:crypto";
import { execFileSync } from "node:child_process";
import { availableParallelism, totalmem } from "node:os";

import { Client, Connection, WorkflowExecutionAlreadyStartedError } from "@temporalio/client";

import { PopulationClient, ProcessClient, Scheduling, inputUpdateId, processInstanceWorkflowId, setUpEnginePopulation } from "@bpmn-lean/temporal-host/client";

import type { CommandOutcome, EntriesMessage, PartArgs } from "../../src/intake.ts";
import { Load, crowding, kindOf, sleep, steadily, type Deployed, type Engine } from "./throughput-load.ts";
import { called, ordinary, person, publicationOf, startOf, waiter, type Kind } from "./throughput-model.ts";
import { Workers, address, grown, namespace, period, refusals, requests, sampled, useOf, workerEnvironment, workerProgram, type Use } from "./throughput-parts.ts";
import { spread, windowOf, type Window } from "./throughput-statistics.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { sendMessage } = await load("intake-client") as typeof import("../../src/intake-client.ts");
const { replayHistory } = await load("worker") as typeof import("../../src/worker.ts");
const { intakeQueue } = await load("handler-queue") as typeof import("../../src/handler-queue.ts");
const { entriesSignal, lookQuery, partId, standingQuery, trialGoSignal, trialNumberSignal, trialSeenQuery } = await load("intake") as typeof import("../../src/intake.ts");

const setting = (name: string, otherwise: string): string => process.env[name] ?? otherwise;
const mode = process.argv[2] ?? "";
const kind = setting("KIND", "message") as Kind;
const share = Number(setting("SHARE", "0.125"));
const counts = setting("ORDER", "1,2,4").split(",").map(Number);
const rates = setting("RATES", "60,120,240").split(",").map(Number);
const image = setting("WORKER_IMAGE", "");
/** Set where a part takes something out on purpose, so that its bad result is the good one. */
const wanted = setting("RED_IS_WANTED", "") === "" ? "" : " RED IS WANTED HERE";
const endMs = Date.now() + Number(setting("SECONDS_LEFT", "840")) * 1_000;
const services = ["temporal", ...setting("STORE", "postgresql") === "postgresql" ? ["postgresql"] : []];
const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
/** What one host of Temporal's matching part serves in a second before it refuses (`matching.rps`, server 1.31.2). */
const matchingHost = 1_200;

const reading = (what: string, told: unknown): void => { console.log(`READING ${what}${wanted} ${typeof told === "string" ? told : JSON.stringify(told)}`); };
const secondsLeft = (): number => Math.round((endMs - Date.now()) / 1_000);
const rounded = (value: number, digits = 2): number => Math.round(value * 10 ** digits) / 10 ** digits;
const mean = (values: readonly number[]): number | null => values.length === 0 ? null : rounded(values.reduce((sum, value) => sum + value, 0) / values.length);

/** One population of its own with its Workers, clients and deployment, so that no phase inherits what another left. */
class World {
  readonly name: string;
  readonly kind: Kind;
  readonly workers = new Workers(image);
  readonly client: Client;
  readonly population: PopulationClient;
  readonly processes: ProcessClient;
  deployed: Deployed | undefined;
  #isOver = false;

  private constructor(name: string, of: Kind, connection: Connection) {
    [this.name, this.kind] = [name, of];
    this.client = new Client({ connection, namespace });
    this.population = new PopulationClient(this.client, name, config);
    this.processes = new ProcessClient(this.client, name);
  }

  static async open(what: string, of: Kind, workers: number, part: number, every?: number): Promise<World> {
    const world = new World(`${what}-${randomUUID().slice(0, 8)}`, of, await Connection.connect({ address }));
    try {
      await setUpEnginePopulation(world.client, world.name);
      await world.workers.start(world.name, workers);
      world.deployed = await world.deploy("ordinary", await ordinary(of));
      await world.workers.limit(part, every);
    } catch (error) {
      await world.close();
      throw error;
    }
    return world;
  }

  async deploy(request: string, program: Deployed["program"]): Promise<Deployed> {
    const answer = await this.population.registerDeployment({ deploymentRequestId: request, label: null, digest: request, program });
    if (!("deploymentId" in answer)) throw new Error(`the engine refuses the model ${request}: ${JSON.stringify(answer)}`);
    return { program, population: this.name, deploymentId: answer.deploymentId, config };
  }

  readonly send = (command: Parameters<typeof sendMessage>[3]): Promise<CommandOutcome> => sendMessage(this.client, this.name, this.name, command);

  load(name: string): Load {
    const engine: Engine = { processes: this.processes, send: this.send,
      workflowIdOf: (instanceId) => processInstanceWorkflowId(this.name, instanceId), updateIdOf: (stimulus) => inputUpdateId("command", stimulus) };
    return new Load(engine, this.deployed!, this.kind, name, () => this.#isOver);
  }

  async start(deployed: Deployed, instanceId: string): Promise<string> {
    const workflowId = processInstanceWorkflowId(this.name, instanceId);
    const { outcome, code } = await this.processes.start({ workflowId, program: deployed.program, config,
      population: { population: this.name, deploymentId: deployed.deploymentId }, start: startOf(instanceId) });
    if (outcome !== "committed" && code !== "workflow-already-started") throw new Error(`the start of ${instanceId}: ${outcome} ${String(code)}`);
    return workflowId;
  }

  readonly sample = () => sampled([...services, ...this.workers.names]);

  /** Every Run of Workflows whose identifier begins with `prefix`, with the Events each has now; Temporal's list knows them of closed ones alone. */
  async runs(prefix: string) {
    const found: { readonly workflowId: string; readonly events: number; readonly seconds: number | null }[] = [];
    for await (const run of this.client.workflow.list({ query: `WorkflowId STARTS_WITH "${prefix}"` })) {
      const isOpen = run.status.name === "RUNNING";
      const events = isOpen ? (await this.client.workflow.getHandle(run.workflowId, run.runId).describe()).historyLength : run.historyLength;
      found.push({ workflowId: run.workflowId, events, seconds: run.closeTime === undefined ? null : (run.closeTime.getTime() - run.startTime.getTime()) / 1_000 });
    }
    return found;
  }

  /** The Events of each part, all its Runs together. */
  async parts(): Promise<ReadonlyMap<string, number>> {
    const sums = new Map<string, number>();
    for (const { workflowId, events } of await this.runs(`intake-part:${this.name}:`)) sums.set(workflowId, (sums.get(workflowId) ?? 0) + events);
    return sums;
  }

  async close(): Promise<void> {
    this.#isOver = true;
    if (this.workers.names.length > 0) reading(`${this.name}: what the Workers said, a Query without an answer included:`, await this.workers.words().catch((error: unknown) => kindOf(error)));
    await this.workers.stop();
    // The connection stays open until this process ends: a call that the client library is about to repeat throws from its timer on a closed one.
    await sleep(1_000);
  }
}

interface Measured { readonly window: Window; readonly use: Use; readonly requests: Readonly<Record<string, number>>; readonly seconds: number; readonly partEvents: Readonly<Record<string, number>> }

/** What the commands that had an outcome did to find their instances. */
function effortOf(load: Load) {
  return Object.fromEntries((["key", "variable"] as const).map((way) => {
    const outcomes = load.book.efforts.filter((effort) => effort.way === way).map(({ outcome }) => outcome);
    const of = (name: keyof CommandOutcome["effort"]) => mean(outcomes.map(({ effort }) => effort[name]));
    return [way, { commands: outcomes.length, looks: of("looks"), partsAsked: of("parts"), questions: of("questions"), againInAll: outcomes.reduce((sum, { effort }) => sum + effort.again, 0),
      queriesWithoutAnswer: outcomes.reduce((sum, { effort }) => sum + effort.unanswered, 0), mostQuestions: outcomes.reduce((most, { effort }) => Math.max(most, effort.questions), 0),
      turnMs: spread(outcomes.map(({ turnMs }) => turnMs)), findMs: spread(outcomes.map(({ findMs }) => findMs)), deliverMs: spread(outcomes.map(({ deliverMs }) => deliverMs)) }];
  }));
}

/** What happens to `load` and to all parts in the next `seconds`. */
async function measured(name: string, world: World, load: Load, seconds: number): Promise<Measured> {
  const [partsBefore, refusedBefore, requestsBefore] = [await world.parts(), await refusals(), await requests()];
  const from = await world.sample();
  await sleep(seconds * 1_000);
  const to = await world.sample();
  const requestsAfter = await requests();
  const partsAfter = await world.parts();
  const window = windowOf(load.book, from.atMs, to.atMs);
  const use = useOf(from, to, share);
  const { troubles, times, ...numbers } = window;
  reading(`${name}: numbers`, numbers);
  reading(`${name}: times`, times);
  reading(`${name}: use`, use);
  reading(`${name}: errors and repeats`, { ...troubles });
  reading(`${name}: Temporal refused or dropped`, grown(refusedBefore, await refusals()));
  reading(`${name}: what finding an instance took`, effortOf(load));
  const partEvents = Object.fromEntries([...partsAfter].map(([id, events]) => [id.replace(world.name, "P"), rounded((events - (partsBefore.get(id) ?? 0)) / seconds)]));
  reading(`${name}: Events a second of each part`, partEvents);
  if (use.full === "the machine" || use.full === "the senders") reading(`${name}: NO MEASUREMENT OF THE ENGINE:`, `${use.full} was full first`);
  return { window, use, requests: grown(requestsBefore, requestsAfter), seconds: (to.atMs - from.atMs) / 1_000, partEvents };
}

/** Instances under way, raised until the Workers use nearly all of their share, for `warm` seconds and at most 80 for each Worker. */
async function saturated(name: string, world: World, part: number, warm: number, seconds: number): Promise<Measured> {
  const load = world.load("c");
  let isOver = false;
  const workers = world.workers.names.length;
  let under = 20 * workers;
  void crowding(load, () => under, () => isOver);
  const until = Date.now() + warm * 1_000;
  for (let before = await world.sample(); Date.now() < until;) {
    await sleep(Math.min(5_000, Math.max(1, until - Date.now())));
    const now = await world.sample();
    const used = useOf(before, now, part).workersOfTheirSharePercent;
    if (Math.min(...used) < 95 && under < 80 * workers && until - Date.now() > 10_000) under += 10 * workers;
    before = now;
  }
  reading(`${name}: instances under way`, String(under));
  const result = await measured(name, world, load, seconds);
  isOver = true;
  return result;
}

async function mostOf(name: string, of: Kind, count: number, part: number, warm: number, seconds: number, every?: number): Promise<Measured> {
  const world = await World.open("most", of, count, part, every);
  try { return await saturated(name, world, part, warm, seconds); } finally { await world.close(); }
}

async function within(name: string, seconds: number, work: () => Promise<void>): Promise<void> {
  if (secondsLeft() < seconds) { reading(`${name}:`, `DID NOT RUN, ${String(secondsLeft())} s were left and it takes ${String(seconds)}`); return; }
  try {
    await work();
  } catch (error) {
    reading(`${name}: FAILED`, error instanceof Error ? `${error.message} ${String(error.cause ?? "")}`.slice(0, 1_500) : String(error));
    process.exitCode = 1;
  }
}

/** Below this the server, the store and the machine are no brake (design, "Valid only if"). */
const free = { machinePercent: 60, processors: 0.7 * availableParallelism() };

async function growth(): Promise<void> {
  const found: { readonly count: number; readonly of: Kind; readonly result: Measured }[] = [];
  for (const count of counts) for (const [at, of] of (["plain", kind, "plain"] as const).entries()) {
    const name = `growth ${String(count)} worker(s), ${of === "plain" ? `comparison ${at === 0 ? "before" : "after"}` : of}`;
    await within(name, 220, async () => { found.push({ count, of, result: await mostOf(name, of, count, share, 70, 110) }); });
  }
  const perMinute = (count: number, plain: boolean): number | null => mean(found.filter((each) => each.count === count && (each.of === "plain") === plain).map(({ result }) => result.window.finishedPerMinute));
  for (const [few, many] of [[1, 2], [2, 4]] as const) {
    const [without, withIt] = [true, false].map((plain) => {
      const [less, more] = [perMinute(few, plain), perMinute(many, plain)];
      return less === null || more === null || less === 0 ? null : rounded(more / less);
    });
    const points = found.filter(({ count }) => count === few || count === many);
    const over = points.flatMap(({ count, of, result: { use } }) => [
      ...use.full === "the senders" ? [`the senders with ${String(count)} ${of}`] : [],
      ...use.machinePercent >= free.machinePercent ? [`machine ${String(use.machinePercent)} % with ${String(count)} ${of}`] : [],
      ...use.parts.filter(({ name, processors }) => !name.startsWith("worker-") && processors >= free.processors).map(({ name, processors }) => `${name} ${String(processors)} processors with ${String(count)} ${of}`)]);
    const isValid = without != null && without >= 1.7 && over.length === 0;
    const ratio = without == null || withIt == null ? null : rounded(withIt / without);
    reading(`GROWTH ${kind} from ${String(few)} to ${String(many)} workers:`, { comparison: without, withMessages: withIt, ratio, isValid, tooFull: over,
      verdict: !isValid || ratio === null ? "SAYS NOTHING" : ratio >= 0.9 ? "NOT REFUTED" : "REFUTED" });
  }
  reading(`GROWTH ${kind} a minute:`, [1, 2, 4].map((count) => ({ workers: count, comparison: perMinute(count, true), withMessages: perMinute(count, false) })));
}

async function brake(): Promise<void> {
  const part = 0.25;
  for (const count of [1, 2]) for (const [which, every] of Object.entries(period)) {
    await within(`brake ${which}, ${String(count)}`, 235, async () => { await mostOf(`brake of ${which} periods, ${String(count)} worker(s) of ${String(part)}, comparison`, "plain", count, part, 75, 120, every); });
  }
  reading("the baseline of 1 January 2027, usual periods, one step less:", { one: 389.3, two: 708 });
}

/** Requests to matching: all, and by what was asked, without what the same Workers ask when nothing happens. */
function matchingOf(all: Readonly<Record<string, number>>, seconds: number, idlePerSecond: Readonly<Record<string, number>>) {
  const own = Object.entries(all).filter(([name]) => name.startsWith("matching ")).map(([name, count]) => [name.slice(9), count - (idlePerSecond[name] ?? 0) * seconds] as const);
  return { all: own.reduce((sum, [, count]) => sum + count, 0), by: own };
}

async function idle(world: World, seconds: number): Promise<Readonly<Record<string, number>>> {
  const before = await requests();
  const from = Date.now();
  await sleep(seconds * 1_000);
  const passed = (Date.now() - from) / 1_000;
  const asked = Object.fromEntries(Object.entries(grown(before, await requests())).map(([name, count]) => [name, count / passed]));
  reading(`${world.name}: matching requests a second when nothing happens:`, String(rounded(matchingOf(asked, 0, {}).all)));
  return asked;
}

/** Whether what the Workers wrote replays: each Workflow lives on only as long as it does. */
async function replays(name: string, world: World): Promise<void> {
  const told: Record<string, object> = {};
  const prefixes = { instance: `TaskQueue = "${world.name}" AND WorkflowType = "runProcess"`, ...Object.fromEntries(["command", "key", "part"].map((type) => [type, `WorkflowId STARTS_WITH "intake-${type}:${world.name}:"`])) };
  for (const [type, query] of Object.entries(prefixes)) {
    let [replayed, failed, example] = [0, 0, ""];
    for await (const run of world.client.workflow.list({ query, pageSize: 10 })) {
      if (replayed + failed === 10) break;
      try {
        await replayHistory(await world.client.workflow.getHandle(run.workflowId, run.runId).fetchHistory(), run.workflowId);
        replayed += 1;
      } catch (error) { failed += 1; example = kindOf(error); }
    }
    told[type] = { replayed, failed, example };
  }
  reading(`${name}: histories that replay`, told);
}

async function counting(): Promise<void> {
  const rows: object[] = [];
  for (const count of counts) for (const rate of rates) {
    const name = `counting ${kind}, ${String(rate)} a minute, ${String(count)} worker(s) of ${String(share)}`;
    await within(name, 290, async () => {
      const world = await World.open("counted", kind, count, share);
      try {
        const nothing = await idle(world, 20);
        const load = world.load("s");
        let isOver = false;
        void steadily(load, rate, () => isOver);
        await sleep(70_000);
        const result = await measured(name, world, load, 120);
        isOver = true;
        reading(`${name}: ${result.window.held ? "HELD" : "DID NOT HOLD"}`, result.window.whyNot);
        const until = Date.now() + 25_000;
        while (Date.now() < until && load.book.journeys.some(({ finishedMs, lostMs }) => finishedMs === null && lostMs === null)) await sleep(250);
        // Temporal's list follows a little behind.
        await sleep(3_000);
        const finished = Math.max(1, result.window.finishedPerMinute * result.window.minutes);
        const matching = matchingOf(result.requests, result.seconds, nothing);
        const perInstance = rounded(matching.all / finished, 1);
        reading(`${name}: matching requests for one instance`, { all: perInstance, by: Object.fromEntries(matching.by.map(([of, number]) => [of, rounded(number / finished, 1)]).filter(([, number]) => number !== 0)),
          aSecondAt300: rounded(perInstance * 5, 0), aSecondAt600: rounded(perInstance * 10, 0), hostsAt600: rounded(perInstance * 10 / matchingHost) });
        const others = new Map<string, number>();
        for (const [of, number] of Object.entries(result.requests)) { const [service = ""] = of.split(" "); if (service !== "matching") others.set(service, (others.get(service) ?? 0) + number); }
        reading(`${name}: requests to the other parts of Temporal for one instance`, Object.fromEntries([...others].map(([service, number]) => [service, rounded(number / finished, 1)])));
        // All Workflows of the phase by type, each instance's whole life, and the busiest one of each.
        const journeys = Math.max(1, load.book.journeys.filter(({ finishedMs }) => finishedMs !== null).length);
        const types: Record<string, object> = {};
        const ordinaryRuns: number[] = [];
        for await (const run of world.client.workflow.list({ query: `TaskQueue = "${world.name}" AND WorkflowType = "runProcess" AND ExecutionStatus = "Completed"` })) ordinaryRuns.push(run.historyLength);
        types["instance"] = { workflows: ordinaryRuns.length, events: spread(ordinaryRuns).medianMs, most: spread(ordinaryRuns).maxMs };
        for (const [type, prefix] of [["command", "intake-command"], ["key", "intake-key"]] as const) {
          const runs = await world.runs(`${prefix}:${world.name}:`);
          const lasting = runs.flatMap(({ events, seconds }) => seconds === null ? [] : [events / Math.max(1, seconds)]);
          types[type] = { workflows: runs.length, open: runs.filter(({ seconds }) => seconds === null).length, events: spread(runs.map(({ events }) => events)).medianMs, most: spread(runs.map(({ events }) => events)).maxMs,
            busiestEventsASecond: lasting.reduce((most, value) => Math.max(most, rounded(value, 1)), 0), eventsForOneInstance: rounded(runs.reduce((sum, { events }) => sum + events, 0) / journeys, 1) };
        }
        const busiest = Math.max(0, ...Object.values(result.partEvents));
        types["part"] = { workflows: Object.keys(result.partEvents).length, busiestEventsASecond: busiest, eventsForOneInstance: rounded(Object.values(result.partEvents).reduce((sum, value) => sum + value, 0) * result.seconds / finished, 1) };
        reading(`${name}: Events by type`, types);
        if (rate === rates[0]) await replays(name, world);
        const workers = result.use.parts.filter((part) => part.name.startsWith("worker-")).reduce((sum, { processors }) => sum + processors, 0);
        const processor = (who: string): number => Math.round((result.use.parts.find((part) => part.name === who)?.processors ?? 0) * result.seconds / finished * 1_000);
        rows.push({ workers: count, rate, held: result.window.held, matching: perInstance, workerMs: Math.round(workers * result.seconds / finished * 1_000), temporalMs: processor("temporal"), postgresqlMs: processor("postgresql"),
          busiestPart: busiest, busiestPartForAnInstanceAMinute: rounded(busiest / rate, 4) });
      } finally {
        await world.close();
      }
    });
  }
  reading(`COUNTED ${kind}, for one instance by rate and Workers:`, rows);
}

const partArgs: PartArgs = { limits: { most: 1_000_000, rest: 1_000_000, perSecond: 1_000_000 }, bit: -1, entries: [], children: null, nextId: 0, cleared: 0 };
const openPart = (world: World, id: string, message: EntriesMessage) => world.client.workflow.signalWithStart("runIntakePart", { workflowId: id, taskQueue: intakeQueue(world.name),
  signal: entriesSignal, signalArgs: [message], args: [partArgs], workflowIdReusePolicy: "REJECT_DUPLICATE", workflowIdConflictPolicy: "USE_EXISTING" });
const entry = (instance: string, revision: number, name = called) => ({ instance, revision, wait: "Waits 1 ", name, key: `key-${instance}`, vars: [] });

/** Rule 17: one request signals an open part, opens a new one and refuses the name of a closed one. */
async function closedName(world: World): Promise<void> {
  const id = `intake-part:${world.name}:trial`;
  const put = (revision: number): Promise<string> => openPart(world, id, { from: "nobody", puts: [{ id: revision, entry: entry("i", revision) }], removals: [] })
    .then(() => "taken", (error: unknown) => error instanceof WorkflowExecutionAlreadyStartedError ? "REFUSED as already started" : `OTHER: ${kindOf(error)}`);
  const [first, second] = [await put(1), await put(2)];
  const handle = world.client.workflow.getHandle(id);
  const { taken } = await handle.query(standingQuery);
  await handle.terminate("the trial of a closed name");
  const third = await put(3);
  const status = (await handle.describe()).status.name;
  reading("RULE 17, one request on a new, an open and a closed name:", { first, second, takenByTheOpenOne: taken, third, statusAfter: status,
    holds: first === "taken" && second === "taken" && taken === 2 && third.startsWith("REFUSED") && status === "TERMINATED" });
}

/** Rule 1: whether Signals of one Workflow to another keep their order, sent one after the other and all at once. */
async function orderOfSignals(world: World): Promise<void> {
  for (const awaits of [true, false]) {
    const pairs = await Promise.all(Array.from({ length: 30 }, async (_, at) => {
      const [to, count] = [`trial-receiver-${world.name}-${String(awaits)}-${String(at)}`, awaits ? 40 : 200];
      const receiver = await world.client.workflow.start("runTrialReceiver", { workflowId: to, taskQueue: intakeQueue(world.name) });
      const began = Date.now();
      await world.client.workflow.execute("runTrialSender", { workflowId: `trial-sender-${to}`, taskQueue: intakeQueue(world.name), args: [{ to, count, awaits }] });
      const tookMs = Date.now() - began;
      const seen = await receiver.query(trialSeenQuery);
      await receiver.signal(trialNumberSignal, -1);
      return { arrived: seen.length, of: count, outOfOrder: seen.filter((number, place) => place > 0 && number < seen[place - 1]!).length, tookMs };
    }));
    reading(`RULE 1, ${awaits ? "each Signal after the one before was stored" : "all Signals at once"}:`, { pairs: pairs.length, lost: pairs.reduce((sum, { arrived, of }) => sum + of - arrived, 0),
      pairsOutOfOrder: pairs.filter(({ outOfOrder }) => outOfOrder > 0).length, overtaken: pairs.reduce((sum, { outOfOrder }) => sum + outOfOrder, 0), msForOne: spread(pairs.map(({ tookMs, of }) => tookMs / of)) });
  }
}

/** Whether a Query may tell what never became true: it waits beside a Workflow Task whose end the server refuses. */
async function untrueAnswers(world: World): Promise<void> {
  const told = { rounds: 0, answeredAsItBecame: 0, UNTRUE: 0, withoutAnswer: 0, taskWasRefused: 0 };
  const examples: object[] = [];
  for (let round = 0; round < 15; round += 1) {
    const handle = await world.client.workflow.start("runTrialUntrue", { workflowId: `trial-untrue-${world.name}-${String(round)}`, taskQueue: intakeQueue(world.name), args: [{ rounds: 300_000_000 }] });
    await handle.query(trialSeenQuery);
    await world.workers.pause(true);
    await handle.signal(trialGoSignal);
    const asked = handle.query(trialSeenQuery).then(([noted]) => noted ?? null, (error: unknown) => kindOf(error));
    await sleep(400);
    await world.workers.pause(false);
    for (let more = 0; more < 12; more += 1) { await sleep(60); await handle.signal(trialNumberSignal, more).catch(() => undefined); }
    const answer = await asked;
    const became = await handle.result() as number;
    const history = await handle.fetchHistory();
    const refused = (history.events ?? []).some(({ workflowTaskFailedEventAttributes: failed }) => failed != null);
    told.rounds += 1;
    if (refused) told.taskWasRefused += 1;
    if (typeof answer !== "number") told.withoutAnswer += 1; else if (answer === became) told.answeredAsItBecame += 1; else told.UNTRUE += 1;
    if (examples.length < 4) examples.push({ answer, became, refused });
  }
  reading(`THE ANSWER OF A QUERY WHOSE WORKFLOW TASK IS REFUSED${told.taskWasRefused === 0 ? ", NOT TRIED since no task was refused" : ""}:`, { ...told, examples });
}

/** What the registration of one wait costs matching: starts of a Process that waits for a Message against starts of one that waits for a person. */
async function registration(world: World): Promise<void> {
  const nothing = await idle(world, 20);
  const cost = async (deployed: Deployed, name: string): Promise<number> => {
    const before = await requests();
    const from = Date.now();
    for (let at = 0; at < 150; at += 1) {
      await world.start(deployed, `${name}-${String(at)}`);
      await sleep(Math.max(0, from + (at + 1) * 300 - Date.now()));
    }
    await sleep(3_000);
    return matchingOf(grown(before, await requests()), (Date.now() - from) / 1_000, nothing).all / 150;
  };
  const other = await cost(await world.deploy("person", await person()), "person");
  const message = await cost(await world.deploy("waiter", await waiter(called, "Waiter")), "waiter");
  reading("ONE REGISTRATION, matching requests:", { startThatWaitsForAMessage: rounded(message, 1), startThatWaitsForAPerson: rounded(other, 1),
    registration: rounded(message - other, 1), stop: 16 });
}

async function premises(): Promise<void> {
  const trials = { closedName, orderOfSignals, untrueAnswers, registration };
  for (const [name, trial] of Object.entries(trials)) {
    await within(name, 120, async () => {
      const world = await World.open("premises", "plain", trial === untrueAnswers ? 1 : 2, 1);
      try { await trial(world); } finally { await world.close(); }
    });
  }
}

/** Rising rates of entries for one name into one part that never divides. */
async function entriesOfOnePart(world: World): Promise<void> {
  const deployed = await world.deploy("waiter", await waiter("elsewhere", "Waiter"));
  // Real instances hear that the entry is stored, each seldom, so that none of them is the brake.
  const instances = await Promise.all(Array.from({ length: 100 }, (_, at) => world.start(deployed, `sink-${String(at)}`)));
  const id = partId(world.name, called);
  await openPart(world, id, { from: instances[0]!, puts: [{ id: 0, entry: entry("first", 1) }], removals: [] });
  const part = world.client.workflow.getHandle(id);
  for (const perSecond of [5, 10, 20, 40, 80, 120]) {
    if (secondsLeft() < 60) { reading(`ENTRIES INTO ONE PART, ${String(perSecond)} a second:`, "DID NOT RUN"); continue; }
    const [before, from, used] = [await part.query(standingQuery), Date.now(), await world.sample()];
    const [sending, looks]: [Promise<unknown>[], number[]] = [[], []];
    let failed = 0;
    for (let sent = 0; Date.now() < from + 30_000; sent += 1) {
      const instance = instances[sent % instances.length]!;
      sending.push(part.signal(entriesSignal, { from: instance, puts: [{ id: 1_000_000 + sent, entry: entry(instance, 1_000 * perSecond + sent) }], removals: [] }).catch(() => { failed += 1; }));
      if (sent % perSecond === 0) { const asked = Date.now(); sending.push(part.query(lookQuery, { name: called, key: "nobody", vars: [] }).then(() => { looks.push(Date.now() - asked); }, () => { failed += 1; })); }
      await sleep(Math.max(0, from + (sent + 1) * 1_000 / perSecond - Date.now()));
    }
    const seconds = (Date.now() - from) / 1_000;
    const atEnd = await part.query(standingQuery).catch(() => null);
    const use = useOf(used, await world.sample(), 1);
    await Promise.all(sending);
    let drainedMs = 0;
    for (const since = Date.now(); drainedMs < 20_000; drainedMs = Date.now() - since) { if ((await part.query(standingQuery).catch(() => null))?.isBusy === false) break; await sleep(100); }
    const { historyLength } = await part.describe();
    reading(`ENTRIES INTO ONE PART, ${String(perSecond)} a second:`, { sent: Math.round(seconds * perSecond), taken: atEnd === null ? null : atEnd.taken < before.taken ? "began a new Run" : atEnd.taken - before.taken,
      lookMs: spread(looks), untilAllHeardMs: drainedMs, failed, eventsNow: historyLength, machinePercent: use.machinePercent, workersPercent: use.workersOfTheirSharePercent });
  }
}

/** Messages by variable for one name, more and more at a time, most of which find nobody, so that the part alone is asked. */
async function messagesOfOneName(world: World): Promise<void> {
  const deployed = await world.deploy("crowd", await waiter(called, "Crowd"));
  const members: string[] = [];
  await Promise.all(Array.from({ length: 16 }, async (_, line) => { for (let at = line; at < 300; at += 16) { await world.start(deployed, `crowd-${String(at)}`); members.push(`crowd-${String(at)}`); } }));
  reading("instances that wait for the one name:", String(members.length));
  for (const atATime of [1, 4, 8, 16, 32, 64]) {
    if (secondsLeft() < 50) { reading(`MESSAGES BY VARIABLE FOR ONE NAME, ${String(atATime)} at a time:`, "DID NOT RUN"); continue; }
    const [refusedBefore, requestsBefore, from, used] = [await refusals(), await requests(), Date.now(), await world.sample()];
    const outcomes: { readonly outcome: CommandOutcome; readonly tookMs: number; readonly wasThere: boolean }[] = [];
    let failed = 0;
    await Promise.all(Array.from({ length: atATime }, async (_, line) => {
      for (let sent = 0; Date.now() < from + 25_000; sent += 1) {
        const member = sent % 10 === 5 ? members.pop() : undefined;
        const began = Date.now();
        await world.send(publicationOf(`v-${String(atATime)}-${String(line)}-${String(sent)}`, called, member ?? "nobody"))
          .then((outcome) => { outcomes.push({ outcome, tookMs: Date.now() - began, wasThere: member !== undefined }); }, () => { failed += 1; });
      }
    }));
    const seconds = (Date.now() - from) / 1_000;
    const use = useOf(used, await world.sample(), 1);
    const asked = grown(requestsBefore, await requests());
    const parts = outcomes.reduce((sum, { outcome: { effort } }) => sum + effort.parts + effort.questions, 0);
    reading(`MESSAGES BY VARIABLE FOR ONE NAME, ${String(atATime)} at a time:`, { aMinute: Math.round(outcomes.length / seconds * 60), tookMs: spread(outcomes.map(({ tookMs }) => tookMs)), findMs: spread(outcomes.map(({ outcome }) => outcome.findMs)),
      wrong: outcomes.filter(({ outcome, wasThere }) => outcome.kind !== (wasThere ? "committed" : "noMatch")).length, failed, queriesAnswered: parts,
      queriesSentToTheServer: asked["frontend QueryWorkflow"] ?? null, withoutAnswer: outcomes.reduce((sum, { outcome: { effort } }) => sum + effort.unanswered, 0),
      refused: grown(refusedBefore, await refusals()), matchingForOne: rounded(matchingOf(asked, 0, {}).all / Math.max(1, outcomes.length), 1), machinePercent: use.machinePercent, workersPercent: use.workersOfTheirSharePercent });
  }
}

async function ceilings(): Promise<void> {
  for (const [name, trial, seconds] of [["entries of one part", entriesOfOnePart, 420], ["Messages of one name", messagesOfOneName, 420]] as const) {
    await within(name, seconds, async () => {
      const world = await World.open("ceilings", "plain", 2, 1);
      try { await trial(world); } finally { await world.close(); }
    });
  }
}

reading("machine", { processors: availableParallelism(), memoryMiB: Math.round(totalmem() / 1_048_576), node: process.version, store: setting("STORE", "postgresql"), mode, kind, share, counts, rates });
execFileSync(process.execPath, [workerProgram, "initialize-fresh-namespace", "--retention-seconds", "86400"], { env: { PATH: process.env["PATH"], ...workerEnvironment("first", 0) }, stdio: "inherit", timeout: 120_000 });
// A Namespace is known to all parts of the server only after its next refresh.
await sleep(5_000);
const modes: Readonly<Record<string, () => Promise<void>>> = { growth, brake, counting, premises, ceilings };
if (modes[mode] === undefined) throw new Error("usage: see the head of this file");
await modes[mode]();
// Calls of a phase that is over may still hold a timer.
process.exit(process.exitCode ?? 0);
