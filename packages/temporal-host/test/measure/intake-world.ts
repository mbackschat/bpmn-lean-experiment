/** What all modes of the intake's probe share: settings, one population under test with its Workers, and one measured window. Never merged. */
import { randomUUID } from "node:crypto";

import { Client, Connection } from "@temporalio/client";

import { PopulationClient, ProcessClient, Scheduling, inputUpdateId, processInstanceWorkflowId, setUpEnginePopulation } from "@bpmn-lean/temporal-host/client";

import type { CommandOutcome } from "../../src/intake.ts";
import { Load, crowding, kindOf, sleep, type Deployed, type Engine, type People } from "./throughput-load.ts";
import { modelsOfIntake, ordinary, startOf, suffixesOf, type Kind } from "./throughput-model.ts";
import { Workers, address, grown, namespace, output, refusals, requests, sampled, useOf, type Shares, type Use } from "./throughput-parts.ts";
import { spread, windowOf, type Window } from "./throughput-statistics.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { sendMessage } = await load("intake-client") as typeof import("../../src/intake-client.ts");
const { partNumber } = await load("intake") as typeof import("../../src/intake.ts");

export const setting = (name: string, otherwise: string): string => process.env[name] ?? otherwise;
export const mode = process.argv[2] ?? "";
export const kind = setting("KIND", "message") as Kind;
export const share = Number(setting("SHARE", "0.125"));
export const counts = setting("ORDER", "1,2,4").split(",").map(Number);
export const rates = setting("RATES", "60,120,240").split(",").map(Number);
const image = setting("WORKER_IMAGE", "");
/** Set where a part takes something out on purpose, so that its bad result is the good one. */
const wanted = setting("RED_IS_WANTED", "") === "" ? "" : " RED IS WANTED HERE";
const endMs = Date.now() + Number(setting("SECONDS_LEFT", "840")) * 1_000;
const services = ["temporal", ...setting("STORE", "postgresql") === "postgresql" ? ["postgresql"] : []];
export const config = { scheduling: Scheduling.Durable, historyEventBudget: null };

export const reading = (what: string, told: unknown): void => { console.log(`READING ${what}${wanted} ${typeof told === "string" ? told : JSON.stringify(told)}`); };
export { output };
export const secondsLeft = (): number => Math.round((endMs - Date.now()) / 1_000);
export const rounded = (value: number, digits = 2): number => Math.round(value * 10 ** digits) / 10 ** digits;
export const mean = (values: readonly number[]): number | null => values.length === 0 ? null : rounded(values.reduce((sum, value) => sum + value, 0) / values.length);

/** How a population runs where it is not as in the first trial. */
export interface Setup {
  /** Looks by the rules for a busy part. */
  readonly isCured?: boolean;
  /** Questions to an instance by the same rules. */
  readonly sharesAsks?: boolean;
  /** So many models, each with Message names of its own. */
  readonly names?: number;
  readonly people?: People;
  /** The last so many Workers serve the parts, keys and commands alone, and the others the instances alone. */
  readonly ownWorkers?: number;
  /** Instances under way for each Worker throughout, instead of as many as fill it. */
  readonly crowd?: number;
  readonly every?: number;
  /** What the trial itself adds to the environment of each Worker. */
  readonly adds?: (index: number) => Readonly<Record<string, string>>;
  /** Each Worker writes every clean-up of its memory into its log. */
  readonly tellsCleanUps?: boolean;
}
const usual: Setup = { isCured: setting("CURE", "") === "1", names: Number(setting("NAMES", "1")), ...setting("CROWD", "") === "" ? {} : { crowd: Number(setting("CROWD", "")) } };

/** One population of its own with its Workers, clients and deployment, so that no phase inherits what another left. */
export class World {
  readonly name: string;
  readonly kind: Kind;
  readonly workers = new Workers(image);
  readonly client: Client;
  readonly population: PopulationClient;
  readonly processes: ProcessClient;
  readonly setup: Setup;
  deployed: readonly Deployed[] = [];
  #isOver = false;

  private constructor(name: string, of: Kind, connection: Connection, setup: Setup) {
    [this.name, this.kind, this.setup] = [name, of, setup];
    this.client = new Client({ connection, namespace });
    this.population = new PopulationClient(this.client, name, config);
    this.processes = new ProcessClient(this.client, name);
  }

  static async open(what: string, of: Kind, workers: number, part: Shares, more: Setup = {}): Promise<World> {
    const world = new World(`${what}-${randomUUID().slice(0, 8)}`, of, await Connection.connect({ address }), { ...usual, ...more });
    try {
      await setUpEnginePopulation(world.client, world.name);
      const { names = 1, ownWorkers = 0, every, tellsCleanUps = false } = world.setup;
      await world.workers.start(world.name, workers, (index) => world.#as(ownWorkers === 0 ? "all" : index > workers - ownWorkers ? "parts" : "instances", index), undefined, tellsCleanUps ? ["--trace-gc"] : []);
      const suffixes = names === 1 ? [""] : suffixesOf(of === "plain" ? 1 : names, partNumber);
      // One after the other: the population takes a few at a time and refuses the rest.
      const deployed: Deployed[] = [];
      for (const suffix of suffixes) deployed.push({ ...await world.deploy(`ordinary${suffix}`, await (suffix !== "" ? ordinary(of, suffix) : of === "key" ? modelsOfIntake.ordinaryWithKey() : of === "plain" ? modelsOfIntake.ordinaryPlain() : ordinary(of))), suffix });
      world.deployed = deployed;
      await world.workers.limit(part, every);
    } catch (error) {
      await world.close();
      throw error;
    }
    return world;
  }

  #as(role: "all" | "parts" | "instances", index: number): Readonly<Record<string, string>> {
    const { isCured = false, sharesAsks = false, adds = () => ({}) } = this.setup;
    return { ...adds(index), INTAKE_CURE: isCured ? "1" : "", INTAKE_ASKS: sharesAsks ? "1" : "", INTAKE_ROLE: role };
  }
  /** One more Worker, and its name; all have `part` of a processor afterwards. */
  async joined(role: "parts" | "instances", part: Shares): Promise<string> {
    await this.workers.start(this.name, 1, (index) => this.#as(role, index));
    await this.workers.limit(part, this.setup.every);
    return this.workers.names.at(-1)!;
  }

  async deploy(request: string, program: Deployed["program"]): Promise<Deployed> {
    const answer = await this.population.registerDeployment({ deploymentRequestId: request, label: null, digest: request, program });
    if (!("deploymentId" in answer)) throw new Error(`the engine refuses the model ${request}: ${JSON.stringify(answer)}`);
    return { program, population: this.name, deploymentId: answer.deploymentId, config };
  }

  /** As a program should: while nobody knows yet, or whether it was accepted at all, it asks again under the same identifier. */
  readonly send = async (command: Parameters<typeof sendMessage>[3]): Promise<CommandOutcome> => {
    for (;;) {
      const outcome = await sendMessage(this.client, this.name, this.name, command, this.setup.isCured);
      if (outcome.kind !== "pending" && outcome.code !== "send-again") return outcome;
      if (outcome.kind !== "pending") await new Promise((resolve) => { setTimeout(resolve, 1_000); });
    }
  };

  load(name: string, of: Kind | "short" = this.kind): Load {
    const engine: Engine = { processes: this.processes, send: this.send,
      workflowIdOf: (instanceId) => processInstanceWorkflowId(this.name, instanceId), updateIdOf: (stimulus) => inputUpdateId("command", stimulus) };
    return new Load(engine, this.deployed, of, name, () => this.#isOver, this.setup.people);
  }

  workflowIdOf(instanceId: string): string { return processInstanceWorkflowId(this.name, instanceId); }

  async start(deployed: Deployed, instanceId: string): Promise<string> {
    const workflowId = this.workflowIdOf(instanceId);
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

  /** The Worker that took the last Workflow Task of this Workflow. */
  async homeOf(workflowId: string): Promise<string> {
    const { history } = await this.client.workflowService.getWorkflowExecutionHistoryReverse({ namespace, execution: { workflowId }, maximumPageSize: 60 });
    return history?.events?.find(({ workflowTaskCompletedEventAttributes: completed }) => completed != null)?.workflowTaskCompletedEventAttributes?.identity ?? "nobody yet";
  }

  async close(): Promise<void> {
    this.#isOver = true;
    if (this.workers.names.length > 0) reading(`${this.name}: what the Workers said, a Query without an answer included:`, await this.workers.words().catch((error: unknown) => kindOf(error)));
    await this.workers.stop();
    // The connection stays open until this process ends: a call that the client library is about to repeat throws from its timer on a closed one.
    await sleep(1_000);
  }
}

export interface Measured { readonly window: Window; readonly use: Use; readonly refused: Readonly<Record<string, number>>; readonly requests: Readonly<Record<string, number>>; readonly seconds: number; readonly partEvents: Readonly<Record<string, number>> }

/** What the commands that had an outcome did to find their instances. */
export function effortOf(load: Load, fromMs = 0, toMs = Infinity) {
  return Object.fromEntries((["key", "variable"] as const).map((way) => {
    const outcomes = load.book.efforts.filter(({ atMs, way: its }) => its === way && atMs >= fromMs && atMs < toMs).map(({ outcome }) => outcome);
    const of = (name: keyof CommandOutcome["effort"]) => mean(outcomes.map(({ effort }) => effort[name]));
    return [way, { commands: outcomes.length, looks: of("looks"), partsAsked: of("parts"), questions: of("questions"), looksInOneQuestion: of("together"), refused: outcomes.reduce((all, { effort }) => all + effort.refused, 0), givenUp: outcomes.reduce((all, { effort }) => all + effort.givenUp, 0), foundNobodyThoughOneWaited: outcomes.filter(({ kind: told }) => told === "noMatch").length, againInAll: outcomes.reduce((sum, { effort }) => sum + effort.again, 0),
      queriesWithoutAnswer: outcomes.reduce((sum, { effort }) => sum + effort.unanswered, 0), mostQuestions: outcomes.reduce((most, { effort }) => Math.max(most, effort.questions), 0),
      turnMs: spread(outcomes.map(({ turnMs }) => turnMs)), findMs: spread(outcomes.map(({ findMs }) => findMs)), deliverMs: spread(outcomes.map(({ deliverMs }) => deliverMs)) }];
  }));
}

/** What happens to `load` and to all parts in the next `seconds`. */
export async function measured(name: string, world: World, load: Load, seconds: number, part: Shares = share): Promise<Measured> {
  const [partsBefore, refusedBefore, requestsBefore] = [await world.parts(), await refusals(), await requests()];
  const [from, looked] = [await world.sample(), load.book.looks];
  await sleep(seconds * 1_000);
  const to = await world.sample();
  const requestsAfter = await requests();
  const partsAfter = await world.parts();
  const window = windowOf(load.book, from.atMs, to.atMs);
  const use = useOf(from, to, part);
  const { troubles, times, ...numbers } = window;
  reading(`${name}: numbers`, numbers);
  reading(`${name}: times`, times);
  reading(`${name}: use`, use);
  reading(`${name}: errors and repeats`, { ...troubles });
  const refused = grown(refusedBefore, await refusals());
  reading(`${name}: Temporal refused or dropped`, refused);
  reading(`${name}: looks of the people a minute`, String(rounded((load.book.looks - looked) / window.minutes, 0)));
  reading(`${name}: what finding an instance took, of this time alone`, effortOf(load, from.atMs, to.atMs));
  const partEvents = Object.fromEntries([...partsAfter].map(([id, events]) => [id.replace(world.name, "P"), rounded((events - (partsBefore.get(id) ?? 0)) / seconds)]));
  if (partsAfter.size <= 4) reading(`${name}: Events a second of each part`, partEvents); else reading(`${name}: parts and the most Events a second of one`, [partsAfter.size, Math.max(...Object.values(partEvents))]);
  if (partsAfter.size <= 4) for (const id of partsAfter.keys()) reading(`${name}: lives in`, `${id.replace(world.name, "P")} ${await world.homeOf(id).catch((error: unknown) => kindOf(error))}`);
  if (use.full === "the machine" || use.full === "the senders") reading(`${name}: NO MEASUREMENT OF THE ENGINE:`, `${use.full} was full first`);
  return { window, use, refused, requests: grown(requestsBefore, requestsAfter), seconds: (to.atMs - from.atMs) / 1_000, partEvents };
}

/** Instances under way, as many as the setup says, else raised until the Workers use nearly all of their share, for `warm` seconds and at most 80 for each Worker. */
async function saturated(name: string, world: World, part: Shares, warm: number, seconds: number): Promise<Measured> {
  const load = world.load("c");
  let isOver = false;
  const workers = world.workers.names.length;
  const { crowd } = world.setup;
  let under = (crowd ?? 20) * workers;
  void crowding(load, () => under, () => isOver);
  const until = Date.now() + warm * 1_000;
  for (let before = await world.sample(); Date.now() < until;) {
    await sleep(Math.min(5_000, Math.max(1, until - Date.now())));
    const now = await world.sample();
    const used = useOf(before, now, part).workersOfTheirSharePercent;
    if (crowd === undefined && Math.min(...used) < 95 && under < 80 * workers && until - Date.now() > 10_000) under += 10 * workers;
    before = now;
  }
  reading(`${name}: instances under way`, String(under));
  const result = await measured(name, world, load, seconds, part);
  isOver = true;
  return result;
}

export async function mostOf(name: string, of: Kind, count: number, part: Shares, warm: number, seconds: number, more: Setup = {}): Promise<Measured> {
  const world = await World.open("most", of, count, part, more);
  try { return await saturated(name, world, part, warm, seconds); } finally { await world.close(); }
}

export async function within(name: string, seconds: number, work: () => Promise<void>): Promise<void> {
  if (secondsLeft() < seconds) { reading(`${name}:`, `DID NOT RUN, ${String(secondsLeft())} s were left and it takes ${String(seconds)}`); return; }
  try {
    await work();
  } catch (error) {
    reading(`${name}: FAILED`, error instanceof Error ? `${error.message} ${String(error.cause ?? "")}`.slice(0, 1_500) : String(error));
    process.exitCode = 1;
  }
}
