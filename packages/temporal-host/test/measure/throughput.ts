/**
 * A measurement on a branch that is never merged: how many instances of an ordinary Process the engine carries in a minute, and
 * whether more engine Workers carry more. `node throughput.ts <mode>` with the settings below in its environment:
 *
 *   capacity   for each number of Workers, as many instances under way as keep them busy: finished in a minute, and the factor
 *              of 2 and 4 Workers against 1. Once with the Message, once without it, in jobs of their own (KIND).
 *   rates      for one number of Workers, starts at a steady rate for each of RATES: does the rate hold?
 *   isolation  two Workers at 60 % of what they just carried, for a while alone and then beside one special instance (BESIDE).
 *   proof      whether the measurement sees a brake: the same rate with Workers that stand still half of the time.
 *
 * Each engine Worker has SHARE of one processor, so that it is what is full and not the machine. Each line of use says which part
 * was full first. Where it was the machine or the senders, the line is no measurement of the engine and says so.
 * With the Message and nothing full, something of the engine's own or a limit of Temporal holds it up, whatever Workers there are.
 *
 * The lines that begin with READING are the result; a bad number is a result, and no failure. It uses the engine's published
 * clients and the product's own Worker alone, so that it runs again against another version.
 */
import { randomUUID } from "node:crypto";
import { execFileSync } from "node:child_process";
import { availableParallelism, totalmem } from "node:os";

import { Client, Connection } from "@temporalio/client";

import { PopulationClient, ProcessClient, Scheduling, inputUpdateId, processInstanceWorkflowId, setUpEnginePopulation } from "@bpmn-lean/temporal-host/client";

import { Load, bulk, crowding, kindOf, sleep, steadily, type Deployed, type Engine } from "./throughput-load.ts";
import { called, completionOf, confirmed, growing, ordinary, publicationOf, startOf, waiter, type Kind } from "./throughput-model.ts";
import { Workers, address, docker, grown, namespace, refusals, sampled, useOf, workerEnvironment, workerProgram, type Use } from "./throughput-parts.ts";
import { windowOf, type Window } from "./throughput-statistics.ts";

const { populationIngressWorkflowId } = await import(new URL("../../dist/population-address.js", import.meta.url).href) as typeof import("../../src/population-address.ts");

const setting = (name: string, otherwise: string): string => process.env[name] ?? otherwise;
const mode = process.argv[2] ?? "";
const kind: Kind = setting("KIND", "message") === "plain" ? "plain" : "message";
const share = Number(setting("SHARE", "0.5"));
const counts = setting("WORKERS", "1,2,4").split(",").map(Number);
const rates = setting("RATES", "100,200,300").split(",").map(Number);
const beside = setting("BESIDE", "nothing");
const image = setting("WORKER_IMAGE", "");
const endMs = Date.now() + Number(setting("SECONDS_LEFT", "840")) * 1_000;
const services = ["temporal", ...setting("STORE", "postgresql") === "postgresql" ? ["postgresql"] : []];
const config = { scheduling: Scheduling.Durable, historyEventBudget: null };

const reading = (what: string, told: unknown): void => { console.log(`READING ${what} ${typeof told === "string" ? told : JSON.stringify(told)}`); };
const secondsLeft = (): number => Math.round((endMs - Date.now()) / 1_000);

/** One population of its own with its Workers, clients and deployment, so that no phase inherits what another left. */
class World {
  readonly name: string;
  readonly workers = new Workers(image);
  readonly client: Client;
  readonly population: PopulationClient;
  readonly processes: ProcessClient;
  #deployed: Deployed | undefined;
  #isOver = false;

  private constructor(name: string, connection: Connection) {
    this.name = name;
    this.client = new Client({ connection, namespace });
    this.population = new PopulationClient(this.client, name, config);
    this.processes = new ProcessClient(this.client, name);
  }

  static async open(what: string, workers: number): Promise<World> {
    const world = new World(`${what}-${randomUUID().slice(0, 8)}`, await Connection.connect({ address }));
    try {
      await setUpEnginePopulation(world.client, world.name);
      await world.workers.start(world.name, workers);
      world.#deployed = await world.deploy("ordinary", await ordinary(kind));
      await world.workers.limit(share);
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

  load(name: string): Load {
    const engine: Engine = { processes: this.processes, population: this.population,
      workflowIdOf: (instanceId) => processInstanceWorkflowId(this.name, instanceId), updateIdOf: (stimulus) => inputUpdateId("command", stimulus) };
    return new Load(engine, this.#deployed!, kind, name, () => this.#isOver);
  }

  async start(deployed: Deployed, instanceId: string, through: ProcessClient = this.processes): Promise<string> {
    const workflowId = processInstanceWorkflowId(this.name, instanceId);
    const { outcome, code } = await through.start({ workflowId, program: deployed.program, config,
      population: { population: this.name, deploymentId: deployed.deploymentId }, start: startOf(instanceId) });
    if (outcome !== "committed" && code !== "workflow-already-started") throw new Error(`the start of ${instanceId}: ${outcome} ${String(code)}`);
    return workflowId;
  }

  readonly sample = () => sampled([...services, ...this.workers.names]);

  /** How many Events the population's ingress wrote, by which it shows whether the load meets it; of its current Run alone. */
  async ingress() {
    const { runId, historyLength } = await this.client.workflow.getHandle(populationIngressWorkflowId(this.name)).describe();
    return { runId, historyLength };
  }

  async close(): Promise<void> {
    this.#isOver = true;
    await this.workers.stop();
    // The connection stays open until this process ends: a call that the client library is about to repeat throws from its timer on a
    // closed one, which ended 16 of 19 parts after their first phase (run 53157187558). What still waits ends at its own deadline.
    await sleep(1_000);
  }
}

interface Measured { readonly window: Window; readonly use: Use }

/** What happens to `load` and to all parts in the next `seconds`. */
async function measured(name: string, world: World, load: Load, seconds: number): Promise<Measured> {
  const [from, refusedBefore, ingressBefore] = [await world.sample(), await refusals(), await world.ingress()];
  await sleep(seconds * 1_000);
  const to = await world.sample();
  const window = windowOf(load.book, from.atMs, to.atMs);
  const use = useOf(from, to, share);
  const ingressAfter = await world.ingress().catch(() => null);
  const { troubles, times, ...numbers } = window;
  reading(`${name}: numbers`, numbers);
  reading(`${name}: times`, times);
  reading(`${name}: use`, use);
  reading(`${name}: errors and repeats`, { ...troubles });
  reading(`${name}: Temporal refused or dropped`, grown(refusedBefore, await refusals()));
  reading(`${name}: Events of the population's ingress`, ingressAfter === null ? "not known"
    : ingressAfter.runId === ingressBefore.runId ? { written: ingressAfter.historyLength - ingressBefore.historyLength } : { continuedAsNew: true, nowHolds: ingressAfter.historyLength });
  if (use.full === "the machine" || use.full === "the senders") reading(`${name}: NO MEASUREMENT OF THE ENGINE:`, `${use.full} was full first`);
  return { window, use };
}

/** Counts by Temporal's own list what is still open, beside what this process believes. */
async function leftOpen(name: string, world: World, load: Load): Promise<void> {
  const open = load.book.journeys.filter(({ finishedMs }) => finishedMs === null).length;
  const listed = await world.client.workflow.count(`TaskQueue = "${world.name}" AND WorkflowType = "runProcess" AND ExecutionStatus = "Running"`).then(({ count }) => count, (error: unknown) => kindOf(error));
  reading(`${name}: left open after the end`, { bySenders: open, byTemporal: listed });
}

/** Instances under way, raised until the Workers use nearly all of their share, for `warm` seconds and at most 80 for each Worker. */
async function saturated(name: string, world: World, warm: number, seconds: number): Promise<Measured> {
  const load = world.load("c");
  let isOver = false;
  const workers = world.workers.names.length;
  let wanted = 20 * workers;
  void crowding(load, () => wanted, () => isOver);
  const until = Date.now() + warm * 1_000;
  for (let before = await world.sample(); Date.now() < until;) {
    await sleep(Math.min(5_000, Math.max(1, until - Date.now())));
    const now = await world.sample();
    const used = useOf(before, now, share).workersOfTheirSharePercent;
    if (Math.min(...used) < 95 && wanted < 80 * workers && until - Date.now() > 10_000) wanted += 10 * workers;
    before = now;
  }
  reading(`${name}: instances under way`, String(wanted));
  const result = await measured(name, world, load, seconds);
  isOver = true;
  return result;
}

/** What `count` Workers carry at most, in a population that is closed after it, so that its leftovers burden nobody. */
async function mostOf(name: string, count: number, warm: number, seconds: number): Promise<Measured> {
  const world = await World.open("most", count);
  try { return await saturated(name, world, warm, seconds); } finally { await world.close(); }
}

/** Starts at `perMinute` for `warm` seconds and then for `seconds` more, which are measured. */
async function steady(name: string, world: World, perMinute: number, warm: number, seconds: number, drain: number): Promise<Measured> {
  const load = world.load(`s${String(Date.now() % 100_000)}`);
  let isOver = false;
  void steadily(load, perMinute, () => isOver);
  await sleep(warm * 1_000);
  const result = await measured(name, world, load, seconds);
  isOver = true;
  reading(`${name}: ${result.window.held ? "HELD" : "DID NOT HOLD"}`, result.window.whyNot);
  await quiet(load, drain);
  await leftOpen(name, world, load);
  return result;
}

const quiet = async (load: Load, seconds: number): Promise<void> => {
  const until = Date.now() + seconds * 1_000;
  while (Date.now() < until && load.book.journeys.some(({ finishedMs, lostMs }) => finishedMs === null && lostMs === null)) await sleep(250);
};

async function within(name: string, seconds: number, work: () => Promise<void>): Promise<void> {
  if (secondsLeft() < seconds) { reading(`${name}:`, `DID NOT RUN, ${String(secondsLeft())} s were left and it takes ${String(seconds)}`); return; }
  try {
    await work();
  } catch (error) {
    reading(`${name}: FAILED`, error instanceof Error ? error.message.slice(0, 1_500) : String(error));
    process.exitCode = 1;
  }
}

async function capacity(): Promise<void> {
  const found = new Map<number, Measured>();
  for (const count of counts) {
    const name = `${kind}, ${String(count)} worker(s) of ${String(share)}`;
    await within(name, 245, async () => {
      found.set(count, await mostOf(name, count, 60, 150));
    });
  }
  const one = found.get(1);
  for (const count of counts.filter((each) => each > 1)) {
    const more = found.get(count);
    if (one === undefined || more === undefined) { reading(`FACTOR ${kind} ${String(count)} against 1:`, "not measured"); continue; }
    const spoiled = [one, more].some(({ use: { full } }) => full === "the machine" || full === "the senders");
    reading(`FACTOR ${kind}, share ${String(share)}, ${String(count)} workers against 1:`, { factor: Math.round(more.window.finishedPerMinute / one.window.finishedPerMinute * 100) / 100,
      finishedPerMinute: [one.window.finishedPerMinute, more.window.finishedPerMinute], full: [one.use.full, more.use.full], isMeasurement: !spoiled });
  }
}

async function steadyRates(): Promise<void> {
  for (const count of counts) for (const rate of rates) {
    const name = `${kind}, ${String(rate)} a minute, ${String(count)} worker(s) of ${String(share)}`;
    await within(name, 265, async () => {
      const world = await World.open("rates", count);
      try { await steady(name, world, rate, 30, 180, 20); } finally { await world.close(); }
    });
  }
}

/** What the special instance goes on doing beside the load until `over`, once it is there. */
type Disturbing = (over: () => boolean) => Promise<void>;

/** A Worker of its own serves the instance until it waits, and is then taken away: nobody answers for it any more. */
async function silent(world: World): Promise<Disturbing> {
  const [queue, host] = [`${world.name}-alone`, "silent-host"];
  const deployed = await world.deploy("silent", await waiter(confirmed, "Silent"));
  await docker("run", "--detach", "--init", "--name", host, "--network", "host", "--volume", `${process.cwd()}:${process.cwd()}`, "--workdir", process.cwd(),
    ...Object.entries(workerEnvironment(queue, 9)).flatMap(([key, value]) => ["--env", `${key}=${value}`]), image, "node", workerProgram);
  const through = new ProcessClient(world.client, queue);
  const workflowId = await world.start(deployed, "silent", through);
  await docker("rm", "--force", host);
  const isOpen = await world.client.workflow.getHandle(workflowId).describe().then(({ status }) => status.name);
  reading("beside: the silent instance is", isOpen);
  return () => Promise.resolve();
}

/** An instance that is filled until the engine refuses more, and then goes on taking small inputs. */
async function large(world: World): Promise<Disturbing> {
  const workflowId = await world.start(await world.deploy("growing", await growing()), "large");
  let activation = 1;
  const fill = async (values: Parameters<typeof completionOf>[3]) => {
    const stimulus = completionOf("large", "Fill", activation, values);
    const answer = await world.processes.command(workflowId, stimulus, inputUpdateId("command", stimulus));
    if (answer.outcome === "committed") activation += 1;
    return answer;
  };
  let [held, refused] = [0, ""];
  for (let [size, at] = [44_000, 0]; size > 2_000 && at < 40; at += 1) {
    const answer = await fill(bulk(`d${String(at)}x`, size)).catch((error: unknown) => ({ outcome: "failed", code: kindOf(error) }));
    if (answer.outcome === "committed") held += size;
    else { size = Math.floor(size / 2); refused = String(answer.code); }
  }
  reading("beside: the large instance", { charactersHeld: held, inputsTaken: activation - 1, lastRefusal: refused });
  return async (over) => {
    const times: number[] = [];
    const troubles: string[] = [];
    while (!over()) {
      await sleep(2_000);
      const began = Date.now();
      await fill([{ name: "customer", value: { kind: "string", value: `Changed ${String(began)}` } }])
        .then(({ outcome, code }) => { if (outcome === "committed") times.push(Date.now() - began); else troubles.push(String(code)); }, (error: unknown) => { troubles.push(kindOf(error)); });
    }
    reading("beside: inputs of the large instance", { times: times.slice(-30), troubles: troubles.slice(0, 10) });
  };
}

/** 1,000 instances that wait for one name, and every ten seconds a Message for one of them. */
async function crowd(world: World): Promise<Disturbing> {
  const deployed = await world.deploy("crowd", await waiter(called, "Crowd"));
  const [until, members] = [Date.now() + 170_000, [] as string[]];
  let next = 0;
  // The ingress has ten places for what is unfinished, and each start takes one for its registration.
  await Promise.all(Array.from({ length: 8 }, async () => {
    while (next < 1_000 && Date.now() < until) {
      const id = `crowd-${String(next += 1).padStart(4, "0")}`;
      for (;;) {
        try { await world.start(deployed, id); members.push(id); break; } catch (error) {
          if (Date.now() > until) break;
          if (!(error instanceof Error) || error.name !== "NotTakenError") reading("beside: a start of the crowd failed", kindOf(error));
          await sleep(1_000);
        }
      }
    }
  }));
  reading("beside: the crowd that waits for one name", String(members.length));
  return async (over) => {
    const told: object[] = [];
    for (let at = 0; !over(); at += 1) {
      const began = Date.now();
      const command = publicationOf(`crowd-message-${String(at)}`, called, members[at] ?? "");
      const answer = await world.population.command("publish", command).then((taken) => "resolution" in taken ? (taken.resolution as { kind?: string }).kind : JSON.stringify(taken), (error: unknown) => kindOf(error));
      told.push({ tookMs: Date.now() - began, answer });
      while (Date.now() < began + 10_000 && !over()) await sleep(200);
    }
    reading("beside: Messages to the crowd", told);
  };
}

async function isolation(): Promise<void> {
  const name = `${kind} beside ${beside}`;
  const most = await mostOf(`${name}: most`, counts[0]!, 40, 80);
  const world = await World.open("isolation", counts[0]!);
  try {
    const rate = Math.max(6, Math.round(most.window.finishedPerMinute * 0.6));
    reading(`${name}: the rate is`, { perMinute: rate, ofMost: most.window.finishedPerMinute });
    const alone = await steady(`${name}: ALONE`, world, rate, 20, 120, 20);
    await world.workers.limit(2);
    const disturb = beside === "silent" ? await silent(world) : beside === "large" ? await large(world) : beside === "crowd" ? await crowd(world) : () => Promise.resolve();
    await world.workers.limit(share);
    let isOver = false;
    const disturbing = disturb(() => isOver).catch((error: unknown) => { reading(`${name}: what stands beside FAILED`, kindOf(error)); });
    const both = await steady(`${name}: BESIDE`, world, rate, 20, 150, 20);
    isOver = true;
    await Promise.race([disturbing, sleep(15_000)]);
    const part = (of: Measured) => ({ finishedPerMinute: of.window.finishedPerMinute, held: of.window.held, full: of.use.full,
      ...Object.fromEntries(Object.entries(of.window.times).map(([step, { medianMs, p95Ms }]) => [step, [medianMs, p95Ms]])) });
    reading(`ISOLATION ${name}: alone, then beside it [median, 95 %] ms`, { alone: part(alone), beside: part(both) });
  } finally {
    await world.close();
    await docker("rm", "--force", "silent-host").catch(() => "");
  }
}

/** The measurement must see a brake: Workers that stand still half of the time cannot carry 70 % of what they carried before. */
async function proof(): Promise<void> {
  const most = await mostOf("proof: most", 1, 50, 90);
  const world = await World.open("proof", 1);
  try {
    const rate = Math.max(6, Math.round(most.window.finishedPerMinute * 0.7));
    const free = await steady("proof: free", world, rate, 20, 120, 20);
    let isOver = false;
    const braking = (async () => {
      while (!isOver) {
        await world.workers.pause(true);
        await sleep(2_500);
        await world.workers.pause(false);
        await sleep(2_500);
      }
    })();
    const braked = await steady("proof: braked", world, rate, 20, 120, 5);
    isOver = true;
    await braking;
    const grows = (braked.window.times.start?.medianMs ?? 0) > (free.window.times.start?.medianMs ?? 0);
    reading("PROOF", { theFreeRateHeld: free.window.held, theBrakeShows: !braked.window.held && grows, startMedianMs: [free.window.times.start?.medianMs, braked.window.times.start?.medianMs] });
    if (!free.window.held || braked.window.held || !grows) process.exitCode = 1;
  } finally {
    await world.close();
  }
}

reading("machine", { processors: availableParallelism(), memoryMiB: Math.round(totalmem() / 1_048_576), node: process.version, store: setting("STORE", "postgresql"),
  version: setting("MEASURED", "unknown"), mode, kind, share, counts, beside });
execFileSync(process.execPath, [workerProgram, "initialize-fresh-namespace", "--retention-seconds", "86400"], { env: { PATH: process.env["PATH"], ...workerEnvironment("first", 0) }, stdio: "inherit", timeout: 120_000 });
// A Namespace is known to all parts of the server only after its next refresh.
await sleep(5_000);
const modes: Readonly<Record<string, () => Promise<void>>> = { capacity, rates: steadyRates, isolation: () => within(`${kind} beside ${beside}`, 600, isolation), proof: () => within("proof", 400, proof) };
if (modes[mode] === undefined) throw new Error("usage: see the head of this file");
await modes[mode]();
// Calls of a phase that is over may still hold a timer.
process.exit(process.exitCode ?? 0);
