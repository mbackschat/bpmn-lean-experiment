/**
 * What each kind of Workflow Task and question costs a Worker and the server, how busy one Worker is at the owner's rates, and whether a stop of 20 s
 * ends by itself at a given use; the limits were written before, in `INTAKE-11-COSTS.md`. Never merged.
 *   small-steps, small-rates, small-stop   each step of the long parts once, and only facts about the arrangement hold those back.
 *   instances    one thing after the other to instances of the smallest and of the largest model, warm and as the first thing behind a new Worker.
 *   intake       the same for parts of 20 and 700 entries, commands and rooms.
 *   rates        real instances that come at a steady rate to one Worker for everything with one whole processor.
 *   record       the same above capacity with a record of every step, one course after the other (`step-record.ts`; limits in `INTAKE-13-COLLAPSE.md`).
 *   stop         one Worker for everything with so much of a processor that it is so busy; it stands still for 20 s, and the Messages go on. Above 100 % it is
 *                asked for more than it can do, and read is how much still ends well.
 */
import { readFileSync } from "node:fs";

import type { Client } from "@temporalio/client";

import type { AsksBy, HeldEntry, Look } from "../../src/intake.ts";
import type { JsonValue, Wire } from "../../src/port.ts";
import { costOf, falls, finishesOf, idleOf, pricesOf, whyNoCourse, whyNoRate, type Rate, type Span, type Tried } from "./costs-rows.ts";
import { each, fact, proves, resultLine, runs, until } from "./intake-entries.ts";
import { World, mode, reading, rounded, setting, within } from "./intake-world.ts";
import { kindOf, paced, sleep, type Deployed } from "./throughput-load.ts";
import { came, completionOf, documents, keyOf, keyedPublicationOf, modelsOfCosts, paid, publicationOf } from "./throughput-model.ts";
import { Disk, busiest, fullnessOf, groupOf, grown, namespace, prepared, refusals, requests, requestsDuring, threadsOf, useOf, writeMsOf } from "./throughput-parts.ts";
import { PlacesRead, endingsOf, historiesOf, historiesOfRuns, minutesOf, refusedIn } from "./step-record.ts";
import { movedIn, rivalsOf, stepsOf, verdictOf, whyNothing, wordOf } from "./step-verdicts.ts";
import { spread, windowOf } from "./throughput-statistics.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const intake = await load("intake") as typeof import("../../src/intake.ts");
const { intakeQueue } = await load("handler-queue") as typeof import("../../src/handler-queue.ts");
const { acceptMessage } = await load("intake-client") as typeof import("../../src/intake-client.ts");
const { lookOf, populationPort } = await load("population-port") as typeof import("../../src/population-port.ts");
const { worked } = await load("intake-trial-workflows") as typeof import("../../src/intake-trial-workflows.ts");
type PartArgs = import("../../src/intake.ts").PartArgs;
type CommandArgs = import("../../src/intake.ts").CommandArgs;
type CommandOutcome = import("../../src/intake.ts").CommandOutcome;
type RoomArgs = import("../../src/intake.ts").RoomArgs;
type Message = Parameters<typeof acceptMessage>[3];

const cured = { people: "patient", isCured: true, sharesAsks: true } as const;
/** How the commands that this process sends learn what an instance says (`intake-client.ts`). */
const ways = { places: [undefined, undefined], word: ["word", undefined], left: ["word", "1"] } as const satisfies Readonly<Record<string, readonly [AsksBy | undefined, string | undefined]>>;
type Way = keyof typeof ways;
function goBy(way: Way): void {
  for (const [name, value] of [["INTAKE_BY", ways[way][0]], ["INTAKE_LEAVES", ways[way][1]]] as const) if (value === undefined) Reflect.deleteProperty(process.env, name); else process.env[name] = value;
}
/** How fast this machine is: the time of the same sum, in ms. Two jobs are compared by it. */
function speedMs(): number {
  const times = Array.from({ length: 15 }, () => { const from = performance.now(); if (worked(4_000_000) < 0) throw new Error("never"); return performance.now() - from; });
  return rounded(times.sort((left, right) => left - right)[7]!);
}
const commandOf = (message: Message): Wire => populationPort.decodeCommand("publish", message as JsonValue).command;

// --- One thing at a time ------------------------------------------------------------------------------------------------------------------------------

/** So long after the end of a thing its last words are stored and read. */
const settleMs = 300;
type Groups = readonly (readonly [name: string, file: string])[];
/** The processor time of containers, read from their control groups without a further process. */
class Meter {
  readonly #groups: Groups;
  private constructor(groups: Groups) { this.#groups = groups; }
  static async of(containers: Readonly<Record<string, string>>): Promise<Meter> {
    return new Meter(await Promise.all(Object.entries(containers).map(async ([name, container]) => [name, `${await groupOf(container)}/cpu.stat`] as const)));
  }
  read(): { readonly atMs: number; readonly used: Readonly<Record<string, number>> } {
    return { atMs: performance.now(), used: Object.fromEntries(this.#groups.map(([name, file]) => [name, Number(/^usage_usec (\d+)$/mu.exec(readFileSync(file, "utf8"))?.[1]) / 1_000])) };
  }
}
type Read = ReturnType<Meter["read"]>;
const between = (from: Read, to: Read): Span => ({ ms: to.atMs - from.atMs, used: Object.fromEntries(Object.entries(to.used).map(([name, used]) => [name, used - from.used[name]!])) });

const counted = { workflowTasks: "RespondWorkflowTaskCompleted", questions: "RespondQueryTaskCompleted", activities: "RespondActivityTaskCompleted", signals: "SignalWorkflowExecution" } as const;
type Done = Readonly<Record<keyof typeof counted, number>>;
const doneOf = (before: ReadonlyMap<string, number>, after: ReadonlyMap<string, number>, count: number): Done => {
  const more = grown(before, after);
  return Object.fromEntries(Object.entries(counted).map(([name, operation]) => [name, rounded((more[`frontend ${operation}`] ?? 0) / count)])) as unknown as Done;
};
type Cost = ReturnType<typeof costOf> & { readonly forOne: Done };

/** Measures one kind of thing after the other on two Workers: `instances` serves the instances alone, `intake` the parts, commands and rooms. */
class Bench {
  readonly world: World;
  readonly rows = new Map<string, Cost>();
  #meter: Meter;
  #idle: Readonly<Record<string, number>> = {};
  private constructor(world: World, meter: Meter) { [this.world, this.#meter] = [world, meter]; }
  static readonly #names = { instances: "worker-1", intake: "worker-2", temporal: "temporal", ...setting("STORE", "postgresql") === "postgresql" ? { postgresql: "postgresql" } : {} };
  static async on(world: World): Promise<Bench> { return new Bench(world, await Meter.of(Bench.#names)); }

  async #tries(count: number, work: (at: number) => Promise<unknown>): Promise<Tried[]> {
    const tried: Tried[] = [];
    for (let at = 0; at < count; at += 1) {
      const from = this.#meter.read();
      await work(at);
      const endMs = performance.now();
      await sleep(settleMs);
      const to = this.#meter.read();
      await sleep(settleMs);
      tried.push({ tookMs: endMs - from.atMs, during: between(from, to), after: between(to, this.#meter.read()) });
    }
    return tried;
  }
  /** The same spans in which nothing is asked: what is left then is the use without work, and its spread is how exact one reading is. */
  async nothing(what: string, count: number): Promise<void> {
    const tried = await this.#tries(count, () => sleep(10));
    this.#idle = idleOf(tried.flatMap(({ during, after }) => [during, after]));
    const row = { ...costOf(tried, this.#idle), forOne: { workflowTasks: 0, questions: 0, activities: 0, signals: 0 } };
    resultLine(`K, nothing, ${what}:`, { ...row, useForNothingPercent: Object.fromEntries(Object.entries(this.#idle).map(([name, share]) => [name, rounded(share * 100)])) });
  }
  async cost(what: string, count: number, work: (at: number) => Promise<unknown>): Promise<void> {
    await within(`K, ${what}`, Math.ceil(count * 1.2) + 20, async () => {
      const { value: tried, before, after } = await requestsDuring(() => this.#tries(count, work));
      this.#tells(what, { ...costOf(tried, this.#idle), forOne: doneOf(before, after, count) });
    });
  }
  #tells(what: string, row: Cost): void { this.rows.set(what, row); resultLine(`K, ${what}:`, row); }
  /** Spans that `read` chooses itself. */
  async spans(what: string, count: number, read: (meter: Meter, at: number) => Promise<readonly Span[]>): Promise<void> {
    await within(`K, ${what}`, count * 6 + 20, async () => {
      const during: Span[] = [];
      const { before, after } = await requestsDuring(async () => { for (let at = 0; at < count; at += 1) during.push(...await read(this.#meter, at)); });
      if (during.length === 0) throw new Error("no span held one of them alone");
      this.#tells(what, { ...costOf(during.map((span) => ({ tookMs: span.ms, during: span, after: { ms: 0, used: Object.fromEntries(Object.keys(span.used).map((name) => [name, 0])) } })), this.#idle), forOne: doneOf(before, after, during.length) });
    });
  }
  /** One Worker ends and begins again, so that each Workflow that it touches next is rebuilt from its history. Temporal asks the one that is gone no more after ten seconds. */
  async anew(name: "instances" | "intake"): Promise<void> {
    await this.world.workers.halt([Bench.#names[name]], "stop");
    await this.world.workers.again([Bench.#names[name]]);
    await sleep(20_000);
    this.#meter = await Meter.of(Bench.#names);
  }
}

/** So many things of each kind: to what is in memory, to what is not, and to what is set up. */
interface Counts { readonly warm: number; readonly cold: number; readonly some: number }
const workflows = (world: World): Client["workflow"] => world.client.workflow;
const signal = async (world: World, id: string, name: string, ...args: unknown[]): Promise<void> => { await workflows(world).getHandle(id).signal(name, ...args as []); };
/** Somebody who hears what a thing answers and whom no Worker serves, so that hearing costs nothing. */
async function listener(world: World, what: string): Promise<string> {
  const workflowId = `hears-${what}-${world.name}`;
  await workflows(world).start("runTrialReceiver", { workflowId, taskQueue: `nobody-${world.name}` });
  return workflowId;
}
const standing = async (world: World, name: string): Promise<number> => (await workflows(world).getHandle(intake.partId(world.name, name)).query(intake.standingQuery)).entries;

async function instancesCosts(what: string, { warm, cold, some }: Counts): Promise<Bench> {
  const world = await World.open("costs", "plain", 2, 1, { ...cured, ownWorkers: 1 });
  try {
    const [small, large, person] = [await world.deploy("waits", await modelsOfCosts.waits(paid)), await world.deploy("large", await modelsOfCosts.large()), await world.deploy("person", await modelsOfCosts.person())];
    const bench = await Bench.on(world);
    const hears = await listener(world, "answers");
    const count = 2 * some + 3 * cold;
    const kinds = [["small", small, paid], ["large", large, documents]] as const;
    const idOf = (size: string, at: number): string => world.workflowIdOf(`${size}-${String(at)}`);
    const message = (size: string, name: string, at: number): Message => publicationOf(`m-${size}-${String(at)}`, name, `${size}-${String(at)}`);
    await bench.nothing(`${what}, in memory`, some);
    for (const [size, deployed] of kinds) await bench.cost(`${what}, ${size}, start`, some, (at) => world.start(deployed, `${size}-${String(at)}`));
    await bench.cost(`${what}, one person's task, start`, some, (at) => world.start(person, `person-${String(at)}`));
    await bench.cost(`${what}, one person's task, done, and the end`, some, (at) => world.processes.command(world.workflowIdOf(`person-${String(at)}`), completionOf(`person-${String(at)}`, "Waits", 1, [])));
    for (const [size, deployed, name] of kinds) {
      await each(Array.from({ length: count - some }, (_, at) => `${size}-${String(some + at)}`), 6, async (id) => { await world.start(deployed, id); });
      if (!await until(60, async () => await standing(world, name) >= count)) throw new Error(`of ${String(count)} only ${String(await standing(world, name))} wait for ${name}`);
    }
    const ask = (size: string, name: string, at: number) => workflows(world).getHandle(idOf(size, at)).query(intake.asksQuery, [[name, populationPort.publication(commandOf(message(size, name, at)))]]);
    /** What each delivery says, asked before anything is measured. */
    const deliveries = new Map<string, { readonly delivery: Wire; readonly waits: readonly (readonly [string, number])[] }>();
    for (const [size, , name] of kinds) await each(Array.from({ length: count }, (_, at) => at), 8, async (at) => {
      const [answer] = await ask(size, name, at);
      if (answer?.kind !== "waits" || answer.accepts.length !== 1) throw new Error(`${size} ${String(at)} does not accept its Message: ${JSON.stringify(answer).slice(0, 300)}`);
      deliveries.set(idOf(size, at), { delivery: populationPort.messageDelivery(commandOf(message(size, name, at)), answer.accepts[0]![1], answer.accepts[0]![2]), waits: answer.waits });
    });
    const takes = (size: string, at: number) => signal(world, idOf(size, at), "intakeDeliver", { command: hears, deliveryId: `m-${size}-${String(at)}`, delivery: deliveries.get(idOf(size, at))!.delivery });
    const word = (size: string, name: string, at: number, isTaken: boolean) => signal(world, idOf(size, at), "intakeWord", { from: hears, id: `w-${String(at)}`, name, publication: commandOf(message(size, name, at)),
      ...isTaken ? { take: { waits: deliveries.get(idOf(size, at))!.waits, untilMs: Date.now() + 600_000 } } : {} });
    reading(`K, ${what}: Events of one that waits`, Object.fromEntries(await Promise.all(kinds.map(async ([size]) => [size, (await workflows(world).getHandle(idOf(size, count - 1)).describe()).historyLength]))));
    // The last `3 * cold` of each are touched here in one kind alone, and they are the ones that a new Worker rebuilds.
    for (const [size, , name] of kinds) {
      await bench.cost(`${what}, ${size}, a question`, warm, (at) => ask(size, name, at % (2 * some)));
      await bench.cost(`${what}, ${size}, hears "stored"`, warm, (at) => signal(world, idOf(size, at % (2 * some)), "intakeStored", ["nobody"]));
      await bench.cost(`${what}, ${size}, a question as a stored word`, some, (at) => word(size, name, at, false));
      await bench.cost(`${what}, ${size}, takes a Message`, some, (at) => takes(size, at));
      await bench.cost(`${what}, ${size}, takes a Message as a stored word`, some, (at) => word(size, name, some + at, true));
    }
    await bench.anew("instances");
    await bench.nothing(`${what}, behind a new Worker`, some);
    for (const [size, , name] of kinds) {
      const from = 2 * some;
      await bench.cost(`${what}, ${size}, a question, rebuilt`, cold, (at) => ask(size, name, from + at));
      await bench.cost(`${what}, ${size}, hears "stored", rebuilt`, cold, (at) => signal(world, idOf(size, from + cold + at), "intakeStored", ["nobody"]));
      await bench.cost(`${what}, ${size}, takes a Message, rebuilt`, cold, (at) => takes(size, from + 2 * cold + at));
    }
    reading(`K, ${what}: what still waits, of ${String(count)} each`, Object.fromEntries(await Promise.all(kinds.map(async ([size, , name]) => [size, await standing(world, name)] as const))));
    return bench;
  } finally { await world.close(); }
}

/** What a part keeps of a variable's value, by which a look tells two apart. */
const markOf = (value: string): number => lookOf(commandOf(publicationOf("m", paid, value)))!.vars[0]![1];
/** An entry as an instance with three variables says it. */
const entryOf = (of: string, at: number): HeldEntry => {
  const id = orderIn(of, at);
  return { instance: id, life: 1, revision: 1, wait: "Paid 1 ", name: paid, key: keyOf(id), vars: [["customer", markOf(`customer of ${id}`)], ["orderId", markOf(id)], ["positions", markOf(`positions of ${id}`)]] };
};
const orderIn = (part: string, at: number): string => `${part}-order-${String(at).padStart(5, "0")}`;

async function intakeCosts(what: string, { warm, cold, some }: Counts): Promise<Bench> {
  const world = await World.open("costs", "plain", 2, 1, { ...cured, ownWorkers: 1 });
  let isOver = false;
  try {
    const bench = await Bench.on(world);
    const queue = intakeQueue(world.name);
    const hears = await listener(world, "stored");
    // As version 9 has them, but that none divides while it is measured.
    const limits = { most: 5_000, rest: 4_000, perSecond: 1_000, runEvents: 250, carries: true, bytesAnEvent: 1_200, settleMs: 1_000 } as const;
    const begin = async (id: string, count: number): Promise<void> => {
      const args: PartArgs = { limits, bit: -1, entries: Array.from({ length: count }, (_, at) => entryOf(id, at)), children: null, nextId: 0, cleared: 0 };
      await workflows(world).start("runIntakePart", { workflowId: id, taskQueue: queue, args: [args] });
    };
    const sizes = [20, 700] as const;
    const partOf = (size: number, at: number | "warm"): string => `part-${world.name}-${String(size)}-${String(at)}`;
    const put = (id: string, at: number) => signal(world, id, "intakeEntries", { from: hears, puts: [{ id: `p${String(at)}`, entry: entryOf(id, 10_000 + at) }], removals: [] });
    const removal = (id: string, at: number) => { const { vars: _, ...gone } = entryOf(id, 10_000 + at); return signal(world, id, "intakeEntries", { from: hears, puts: [], removals: [{ ...gone, revision: 2 }] }); };
    for (const size of sizes) {
      await begin(partOf(size, "warm"), size);
      // Those that are rebuilt stand in the middle of their Run: 15 entries came and went.
      await each(Array.from({ length: cold }, (_, at) => partOf(size, at)), 6, async (id) => { await begin(id, size); for (let at = 0; at < 15; at += 1) { await put(id, at); await removal(id, at); } });
    }
    const look = (id: string, size: number, at: number) => { const asked: Look = { name: paid, vars: [["orderId", markOf(orderIn(id, at % size))]] }; return workflows(world).getHandle(id).query(intake.looksQuery, [asked]); };
    for (const size of sizes) { const answer = await look(partOf(size, 0), size, 7); if (!("entries" in answer) || answer.entries[0]?.length !== 1) throw new Error(`the part of ${String(size)} does not show the one that is looked for: ${JSON.stringify(answer).slice(0, 300)}`); }
    reading(`K, ${what}: Events of a part`, Object.fromEntries(await Promise.all(sizes.map(async (size) => [size, (await workflows(world).getHandle(partOf(size, 0)).describe()).historyLength]))));
    await sleep(3_000);
    await bench.nothing(`${what}, in memory`, some);
    for (const size of sizes) {
      const id = partOf(size, "warm");
      await bench.cost(`${what}, a part of ${String(size)}, a look`, warm, (at) => look(id, size, at));
      await bench.cost(`${what}, a part of ${String(size)}, an entry comes`, some, (at) => put(id, at));
      await bench.cost(`${what}, a part of ${String(size)}, an entry goes`, some, (at) => removal(id, at));
    }

    // Whole Messages, each to an instance of its own and to nobody.
    const waits = await world.deploy("waits", await modelsOfCosts.waits(paid));
    const all = ["places", "word"] as const;
    const receivers = all.flatMap((way) => Array.from({ length: some }, (_, at) => `${way}-${String(at)}`));
    await each(receivers, 6, async (id) => { await world.start(waits, id); });
    if (!await until(60, async () => await standing(world, paid) >= receivers.length)) throw new Error("not every receiver stands in its part");
    const ends = new Map<string, number>();
    const sends = async (message: Message): Promise<void> => {
      const id = await acceptMessage(world.client, world.name, world.name, message, true);
      const { kind, code } = await workflows(world).getHandle(id).result() as CommandOutcome;
      ends.set(code ?? kind, (ends.get(code ?? kind) ?? 0) + 1);
    };
    for (const way of all) {
      goBy(way);
      await bench.cost(`${what}, a whole Message, ${way}`, some, (at) => sends(publicationOf(`whole-${way}-${String(at)}`, paid, `${way}-${String(at)}`)));
      await bench.cost(`${what}, a whole Message for nobody, ${way}`, some, (at) => sends(publicationOf(`nobody-${way}-${String(at)}`, paid, "nobody")));
    }
    resultLine(`K, ${what}, how the whole Messages ended:`, Object.fromEntries(ends));

    // Commands that stand in the line of a key whose first one never comes to its end, so that they take no step of their own for three minutes.
    const key = `held-${world.name}`;
    await signalWithKey(world, queue, key, hears);
    const commands = Array.from({ length: 2 * cold }, (_, at) => intake.commandWorkflowId(world.name, `stands-${String(at)}`));
    const message = commandOf(keyedPublicationOf("stands", paid, key));
    await each(commands, 6, async (workflowId) => {
      const args: CommandArgs = { population: world.name, command: message, look: lookOf(message)!, turn: key, asks: "word" };
      await workflows(world).start("runIntakeCommand", { workflowId, taskQueue: queue, args: [args] });
      await signalWithKey(world, queue, key, workflowId);
    });
    const standMs = Date.now();
    await sleep(13_000);
    await bench.cost(`${what}, a command hears a word that says nothing`, cold, (at) => signal(world, commands[at]!, "intakeWordAnswer", "another", { kind: "late" }));

    await bench.anew("intake");
    await bench.nothing(`${what}, behind a new Worker`, Math.ceil(some / 2));
    await bench.cost(`${what}, a command hears a word that says nothing, rebuilt`, cold, (at) => signal(world, commands[cold + at]!, "intakeWordAnswer", "another", { kind: "late" }));
    reading(`K, ${what}: seconds for which the commands stood in their line, and after 180 each gives up`, rounded((Date.now() - standMs) / 1_000));
    await each(commands, 8, async (id) => { await workflows(world).getHandle(id).terminate("its measurement is over").catch(() => undefined); });
    await workflows(world).getHandle(intake.keyWorkflowId(world.name, key)).terminate("its measurement is over").catch(() => undefined);
    for (const size of sizes) await bench.cost(`${what}, a part of ${String(size)}, a look, rebuilt`, cold, (at) => look(partOf(size, at), size, at));

    // A room's readings of an instance whose Worker takes each Task and never answers: the second one a second behind the first, the third two seconds later.
    const silent = `silent-${world.name}`;
    const nobody = `hangs-${world.name}`;
    await workflows(world).start("runTrialReceiver", { workflowId: silent, taskQueue: nobody, workflowTaskTimeout: "10s" });
    void (async () => { while (!isOver) await world.client.withDeadline(Date.now() + 65_000, () => world.client.workflowService.pollWorkflowTaskQueue({ namespace, taskQueue: { name: nobody, kind: 1 }, identity: "a Worker that hangs" })).catch(() => sleep(1_000)); })();
    await sleep(25_000);
    const inVain = { alone: 0, others: 0 };
    await bench.spans(`${what}, a room reads what Temporal shows of its instance`, cold, async (meter, at) => {
      const workflowId = `room-${world.name}-${String(at)}`;
      const args: RoomArgs = { instance: silent, asks: "word", isSummoned: true, waiting: [[hears, 0, false]], silentMs: 0, waitsMs: 0, askedMs: null, pauseMs: 1_000 };
      const handle = await workflows(world).start("runIntakeRoom", { workflowId, taskQueue: queue, args: [args] });
      const reads: { readonly atMs: number; readonly read: Read }[] = [];
      const fromMs = Date.now();
      for (const ms of [600, 1_900, 2_500, 4_100]) { await sleep(fromMs + ms - Date.now()); reads.push({ atMs: Date.now(), read: meter.read() }); }
      await handle.terminate("its measurement is over");
      const { history } = await handle.fetchHistory().then((events) => ({ history: events.events ?? [] }));
      const timeOf = (event: (typeof history)[number]): number => Number(event.eventTime?.seconds ?? 0) * 1_000 + (event.eventTime?.nanos ?? 0) / 1e6;
      const readings = history.flatMap((event) => event.activityTaskCompletedEventAttributes == null ? [] : [timeOf(event)]);
      const found = ([[0, 1], [2, 3]] as const).flatMap(([from, to]) => {
        const its = readings.filter((ms) => ms > reads[from]!.atMs - 100 && ms < reads[to]!.atMs);
        // One that came near the edge of the span may have cost something outside of it.
        return its.length === 1 && its[0]! > reads[from]!.atMs + 50 && its[0]! < reads[to]!.atMs - 200 ? [between(reads[from]!.read, reads[to]!.read)] : [];
      });
      inVain[found.length === 2 ? "alone" : "others"] += 1;
      return found;
    });
    reading(`K, ${what}: rooms both of whose readings stood alone in their spans, and others`, inVain);
    return bench;
  } finally { isOver = true; goBy("places"); await world.close(); }
}
/** Puts `command` into the line of `key`, as whoever accepts a Message does. */
async function signalWithKey(world: World, taskQueue: string, key: string, command: string): Promise<void> {
  await workflows(world).signalWithStart("runIntakeKey", { workflowId: intake.keyWorkflowId(world.name, key), taskQueue, signal: intake.wantSignal, signalArgs: [command], args: [{ waiting: [] }], workflowIdConflictPolicy: "USE_EXISTING" });
}

// --- One Worker at the owner's rates ------------------------------------------------------------------------------------------------------------------

/** The model of the rates: the short one, which a Message would begin, or that of every trial before with one Message by key. */
type Model = "short" | "ordinary";
interface Times { readonly settleS: number; readonly measureS: number }
async function ratesOf(what: string, model: Model, rates: readonly number[], { settleS, measureS }: Times) {
  const world = await World.open("rates", "key", 1, 1, cured);
  const disk = await Disk.begin();
  let isOver = false;
  const rows: (Rate & { readonly triesOfTheDisk: number; readonly writeMs: number | null })[] = [];
  try {
    if (model === "short") {
      world.deployed = [await world.deploy("short", await modelsOfCosts.short())];
      // Nobody waits for the Message that would begin a Process, but its part is there, as in the design.
      await workflows(world).start("runIntakePart", { workflowId: intake.partId(world.name, came), taskQueue: intakeQueue(world.name), args: [{ limits: { most: 700, rest: 500, perSecond: 1_000, runEvents: 250, carries: true }, bit: -1, entries: [], children: null, nextId: 0, cleared: 0 }] });
    }
    const current = world.load("u", model === "short" ? "short" : "key");
    let perMinute = rates[0]!;
    void paced(current, () => perMinute, () => isOver);
    for (const rate of rates) {
      perMinute = rate;
      await sleep(settleS * 1_000);
      const [requestsBefore, writesBefore, threads, looksBefore, from] = [await requests(), await refusals(), await threadsOf("worker-1"), current.book.looks, await world.sample()];
      await sleep(measureS * 1_000);
      const to = await world.sample();
      const [use, window] = [useOf(from, to, 1), windowOf(current.book, from.atMs, to.atMs)];
      const finished = window.finishedPerMinute * window.minutes;
      const row = { aMinute: rate, finishedAMinute: window.finishedPerMinute, workerPercent: use.workersOfTheirSharePercent[0]!, machinePercent: use.machinePercent, held: window.held };
      const [diskMs, writeMs] = [spread(disk.between(from.atMs, to.atMs)), writeMsOf(grown(writesBefore, await refusals()))];
      rows.push({ ...row, triesOfTheDisk: diskMs.n, writeMs });
      const why = whyNoRate(row);
      resultLine(`U, ${what}, ${String(rate)} a minute:`, { ...row, counts: why.length === 0, why: [...why, ...window.whyNot], workerMsForOne: rounded(use.workerSeconds[0]! * 1_000 / finished),
        serverMsForOne: Object.fromEntries(use.parts.filter(({ name }) => !name.startsWith("worker-")).map(({ name, processors }) => [name, rounded(processors * (to.atMs - from.atMs) / finished)])),
        forOne: doneOf(requestsBefore, await requests(), finished), looksOfPeopleForOne: rounded((current.book.looks - looksBefore) / finished), threadsPercent: busiest(threads, await threadsOf("worker-1"), (to.atMs - from.atMs) / 1_000),
        waitingForDiskPercent: use.waitingForDiskPercent, takenByTheHostPercent: use.takenByTheHostPercent, diskMs, writeMs,
        senders: use.senders, start: window.times["start"], message: window.times["message by key"], completion: window.times["completion"], lost: window.lost, troubles: window.troubles });
      if (why.length > 0) break;
    }
    resultLine(`U, ${what}, what follows for one Worker, and calculated for two and four:`, pricesOf(rows) ?? "NO RATE COUNTS");
    return rows;
  } finally { isOver = true; await disk.end(); await world.close(); }
}

// --- A stop of the one Worker -------------------------------------------------------------------------------------------------------------------------

/** One course, in seconds: instances begin, Messages follow `leadS` later to them in turn; `needS` is measured, then the Worker gets its share. */
interface Course { readonly way: Way; readonly use: number; readonly perMinute: number; readonly leadS: number; readonly warmS: number; readonly needS: number; readonly settleS: number; readonly standsS: number; readonly goesOnS: number; readonly tailS: number;
  /** With a record of every step; `events` is after how many of them a part begins anew (0: as the server suggests), `places` how many steps each of a Worker's two halves takes at once.
   * Two Workers get the same share each, stand still together, and are asked for so much of what both can do. */
  readonly record?: { readonly events: number; readonly places: number; readonly workers: 1 | 2 } }
const namesOfACourse = Array.from({ length: 20 }, (_, at) => `${paid}-${String(at)}`);

/** One line for each minute after the return, so that none is cut. */
function tellsMinutes(what: string, minutes: Awaited<ReturnType<typeof stopOf>>["minutesAfter"]): void {
  if (minutes === null) return;
  for (let at = 0; at < Math.max(minutes.parts.length, minutes.commands.length, ...Object.values(minutes.places).map(({ length }) => length)); at += 1) {
    reading(`${what}, minute ${String(at + 1)}, how steps ended in the histories, and places:`, { parts: minutes.parts[at] ?? {}, someCommands: minutes.commands[at] ?? {}, someInstances: minutes.instances[at] ?? {}, places: Object.fromEntries(Object.entries(minutes.places).map(([name, all]) => [name, all[at] ?? {}])) });
    for (const [queue, all] of Object.entries(minutes.steps)) if (all[at] !== undefined) reading(`${what}, minute ${String(at + 1)}, steps in the Worker of ${queue.includes("intake") ? "the intake" : "the instances"}, ${queue.slice(0, "worker-1".length)}:`, all[at]);
  }
}

async function stopOf(course: Course) {
  const { way, use, perMinute, leadS, warmS, needS, settleS, standsS, goesOnS, tailS, record } = course;
  const metricsPort = (index: number): number => 9_319 + index;
  const count = record?.workers ?? 1;
  const world = await World.open("stop", "plain", count, 1, record === undefined ? cured
    : { ...cured, adds: (index) => ({ INTAKE_TELLS: "1", INTAKE_METRICS_PORT: String(metricsPort(index)), INTAKE_RUN_EVENTS: String(record.events), INTAKE_PLACES: String(record.places) }) });
  const names = [...world.workers.names];
  const places = record === undefined ? [] : names.map((name, at) => [name, new PlacesRead(metricsPort(at + 1))] as const);
  const mean = (values: readonly number[]): number => values.reduce((sum, value) => sum + value, 0) / values.length;
  const disk = await Disk.begin();
  let isOver = false;
  goBy(way);
  try {
    const deployed: Deployed[] = [];
    for (const name of namesOfACourse) deployed.push(await world.deploy(name, await modelsOfCosts.waits(name)));
    const at20 = <T>(all: readonly T[], at: number): T => all[at % all.length]!;
    const idOf = (at: number): string => `S-${String(at)}`;
    const beganMs = Date.now();
    const under = new Set<Promise<void>>();
    const lasting = (work: () => Promise<unknown>): void => {
      const one: Promise<void> = (async () => { for (;;) { try { await work(); return; } catch { if (isOver) return; await sleep(1_000); } } })().finally(() => { under.delete(one); });
      under.add(one);
    };
    const steadily = async (fromS: number, work: (at: number) => void): Promise<void> => {
      for (let at = 0; !isOver; at += 1) { await sleep(Math.max(0, beganMs + fromS * 1_000 + at * 60_000 / perMinute - Date.now())); if (!isOver) work(at); }
    };
    const sentMs: number[] = [];
    void steadily(0, (at) => { lasting(() => world.start(at20(deployed, at), idOf(at))); });
    void steadily(leadS, (at) => { sentMs.push(Date.now()); lasting(() => world.client.withDeadline(Date.now() + 10_000, () => acceptMessage(world.client, world.name, world.name, publicationOf(idOf(at), at20(namesOfACourse, at), idOf(at)), true))); });
    /** Temporal's own list answers, so this costs the Worker nothing. */
    const open = async (): Promise<number> => (await workflows(world).count(`WorkflowId STARTS_WITH "intake-command:${world.name}:" AND ExecutionStatus = "Running"`)).count;

    await sleep((leadS + warmS) * 1_000);
    const before = await world.sample();
    await sleep(needS * 1_000);
    const needed = useOf(before, await world.sample(), 1);
    /** Of all Workers together. */
    const need = mean(needed.workersOfTheirSharePercent) * count / 100;
    const share = Math.min(1, Math.max(0.05, need / use / count));
    await world.workers.limit(share);
    await sleep(3_000);
    const from = await world.sample();
    await sleep((settleS - 3) * 1_000);
    const atTheStop = await world.sample();
    const limited = useOf(from, atTheStop, share);
    const fullness = (since: typeof from, until: typeof from) => names.map((name) => fullnessOf(since, until, name, share));
    const full = { before: fullness(from, atTheStop), after: [] as ReturnType<typeof fullness> };
    const openBefore = await open();
    await world.workers.pause(true);
    await sleep(standsS * 1_000);
    await world.workers.pause(false);
    const backMs = Date.now();
    const marks: { readonly s: number; readonly open: number; readonly workerPercent: number }[] = [];
    const atTheReturn = await world.sample();
    for (let [last, s] = [atTheReturn, 0]; s <= goesOnS; s += 15) {
      await sleep(backMs + s * 1_000 - Date.now());
      const now = await world.sample();
      marks.push({ s, open: await open(), workerPercent: s === 0 ? 0 : rounded(mean(useOf(last, now, share).workersOfTheirSharePercent), 1) });
      if (s === Math.min(60, goesOnS)) full.after = fullness(atTheReturn, now);
      last = now;
    }
    isOver = true;
    const endMs = Date.now();
    const sent = sentMs.length;
    const oldOnes = sentMs.filter((ms) => ms <= backMs).length;
    await sleep(tailS * 1_000);
    const openAtTheEnd = await open();
    await world.workers.limit(1);
    await Promise.all(under);
    await until(150, async () => await open() === 0, 3_000);
    const ends = await each(sentMs, 16, async (ms, at) => {
      const handle = workflows(world).getHandle(intake.commandWorkflowId(world.name, idOf(at)));
      const told = await handle.describe().catch(() => null);
      if (told === null || told.status.name === "RUNNING" || told.closeTime === undefined) return { ms: null, kind: "open", endedMs: Infinity };
      const { kind, code } = await handle.result() as CommandOutcome;
      return { ms: told.closeTime.getTime() - ms, kind: code ?? kind, endedMs: told.closeTime.getTime() };
    });
    const kinds: Record<string, number> = {};
    for (const { kind } of ends) kinds[kind] = (kinds[kind] ?? 0) + 1;
    const minutes = marks.filter(({ s }) => s % 60 === 0).map(({ open: count }) => count);
    for (const [, read] of places) await read.end();
    const ofParts = record === undefined ? [] : await historiesOf(world.client, `intake-part:${world.name}:`, 400);
    const ofCommands = record === undefined ? [] : await historiesOf(world.client, `intake-command:${world.name}:`, 150);
    const ofInstances = record === undefined ? [] : await historiesOfRuns(world.client, Array.from({ length: 150 }, (_, at) => ({ workflowId: world.workflowIdOf(idOf(Math.floor(at * sent / 150))) })));
    const minutesAfter = record === undefined ? null : {
      steps: Object.fromEntries((await Promise.all(names.map(async (name) => Object.entries(minutesOf(await world.workers.log(name), backMs)).map(([queue, told]) => [`${name} ${queue}`, told] as const)))).flat()),
      places: Object.fromEntries(places.map(([name, read]) => [name, read.minutes(backMs)])),
      parts: endingsOf(ofParts, backMs), commands: endingsOf(ofCommands, backMs), instances: endingsOf(ofInstances, backMs),
    };
    return { sent, minutesAfter, steps: minutesAfter === null ? null : stepsOf(minutesAfter.steps, [minutesAfter.parts, minutesAfter.commands]),
      stepsByAnotherWorker: { parts: movedIn(ofParts, backMs), someCommands: movedIn(ofCommands, backMs), someInstances: movedIn(ofInstances, backMs) },
      fullBefore: rounded(mean(full.before.map(({ usedPercent }) => usedPercent)), 1), fullAfter: rounded(mean(full.after.map(({ usedPercent }) => usedPercent)), 1), partsWithARefusedStep: refusedIn(ofParts, backMs).length, full, needOfAProcessor: rounded(need, 3), share: rounded(share, 3), wantedPercent: Math.round(use * 100), usedBeforeTheStopPercent: rounded(mean(limited.workersOfTheirSharePercent), 1), machinePercent: Math.max(needed.machinePercent, limited.machinePercent),
      openBefore, openEachMinute: minutes, falls: falls(openBefore, minutes),
      finished: finishesOf(ends.flatMap(({ kind, endedMs }) => kind === "committed" ? [endedMs] : []), backMs + goesOnS * 250, backMs + goesOnS * 1_000, perMinute, use),
      waitingForDiskPercent: limited.waitingForDiskPercent, takenByTheHostPercent: limited.takenByTheHostPercent, diskMs: spread(disk.between(from.atMs, endMs)), openAfterTheLast: openAtTheEnd, marks, oldOnes, oldOnesOpenAfterTwoMinutes: ends.slice(0, oldOnes).filter(({ endedMs }) => endedMs > backMs + 120_000).length, kinds,
      took: spread(ends.flatMap(({ ms }) => ms === null ? [] : [ms])) };
  } finally { isOver = true; goBy("places"); for (const [, read] of places) await read.end(); await disk.end(); await world.close(); }
}

const long = { perMinute: 300, leadS: 60, warmS: 30, needS: 60, settleS: 23, standsS: 20, goesOnS: 240, tailS: 60 } as const;

// --- The modes ----------------------------------------------------------------------------------------------------------------------------------------

const begins = (): void => { resultLine("the speed of this machine, ms for the same sum:", speedMs()); };
await runs({
  instances: async () => { begins(); await within("K, instances", 1_500, async () => { await instancesCosts("instance", { warm: 100, cold: 50, some: 50 }); }); begins(); },
  intake: async () => { begins(); await within("K, intake", 1_300, async () => { await intakeCosts("intake", { warm: 100, cold: 40, some: 50 }); }); begins(); },
  rates: async () => { begins(); const model = setting("MODEL", "short") as Model; await within("U", 1_150, async () => { await ratesOf(model, model, setting("RATES", "75,150,225,300,450,600").split(",").map(Number), { settleS: 45, measureS: 120 }); }); begins(); },
  stop: async () => {
    begins();
    const [way, use] = [setting("WAY", "word") as Way, Number(setting("USE", "0.75"))];
    await within("T", 780, async () => {
      const told = await stopOf({ ...long, way, use });
      const why = whyNoCourse(told);
      resultLine(`T, a stop of 20 s, ${way}, at ${String(Math.round(use * 100))} %:`, { word: why.length > 0 ? "SAYS NOTHING" : use > 1 ? told.finished.isEnough ? "IT STILL FINISHES" : "IT COLLAPSES" : told.falls ? "IT ENDS" : "IT KEEPS ITSELF GOING", why, ...told });
    });
  },
  record: async () => {
    begins();
    const job = setting("PART", "").slice(0, "C 1".length);
    const lines: string[] = [];
    for (const text of setting("COURSES", "").split(",")) {
      const [way, use, perMinute, events, places, workers] = text.split(":") as [Way, string, string, string, string, string];
      await within(`C ${text}`, 900, async () => {
        const told = await stopOf({ ...long, way, use: Number(use), perMinute: Number(perMinute), record: { events: Number(events), places: Number(places), workers: workers === "2" ? 2 : 1 } });
        const { minutesAfter, steps, ...rest } = told;
        tellsMinutes(`C ${text}`, minutesAfter);
        const course = { ...rest, steps: steps! };
        const row = { word: wordOf(course), why: whyNothing(course), rivals: rivalsOf(course.steps), ...course };
        const what = `${job}, ${way} at ${use}, ${perMinute} a minute, ${workers} Workers, a part begins anew after ${events} Events, ${places} places:`;
        resultLine(what, row);
        // The verdict is read from the same lines that the log keeps.
        lines.push(`RESULT ${what} ${JSON.stringify(row)}`);
      });
      begins();
    }
    resultLine(`${job} by its limits:`, verdictOf(job, lines.join("\n")));
  },
  "small-steps": async () => await proves("steps", "SMALL ROUND OF K", async () => {
    begins();
    const costs = [await instancesCosts("SMALL ROUND, instance", { warm: 4, cold: 3, some: 3 }), await intakeCosts("SMALL ROUND, intake", { warm: 4, cold: 3, some: 3 })];
    const rows = new Map(costs.flatMap(({ rows: its }) => [...its]));
    fact("kinds of things that have a cost", rows.size, (count) => count === 35);
    const of = (what: string, who: "instances" | "intake"): number => [...rows].find(([name]) => name.endsWith(what))?.[1].ms[who]?.median ?? Number.NaN;
    fact("ms of a question to a small instance", of("small, a question", "instances"), (ms) => ms > 0.1 && ms < 100);
    fact("ms of a question that has the large instance rebuilt", of("large, a question, rebuilt", "instances"), (ms) => ms > of("large, a question", "instances"));
    fact("ms of a look into a part of 700", of("part of 700, a look", "intake"), (ms) => ms > 0.1 && ms < 200);
    fact("ms of a look that has a part of 700 rebuilt", of("part of 700, a look, rebuilt", "intake"), (ms) => ms > of("part of 700, a look", "intake"));
    const forOne = (what: string): Done | undefined => [...rows].find(([name]) => name.endsWith(what))?.[1].forOne;
    fact("Workflow Tasks for a word that is heard", forOne("small, hears \"stored\"")?.workflowTasks, (count) => count >= 1 && count < 3);
    fact("questions for one that is asked", forOne("small, a question")?.questions, (count) => count >= 1 && count < 3);
    fact("Activities for a room's reading", forOne("shows of its instance")?.activities, (count) => count >= 1 && count <= 8);
  }),
  "small-rates": async () => await proves("rates", "SMALL ROUND OF U", async () => {
    for (const model of ["short", "ordinary"] as const) {
      const rows = await ratesOf(`SMALL ROUND, ${model}`, model, [60, 90], { settleS: 20, measureS: 30 });
      fact(`instances of the ${model} model that finished a minute`, rows.at(-1)?.finishedAMinute, (count) => count >= 60);
      fact(`tries of the disk in 30 s, ${model}`, rows.at(-1)?.triesOfTheDisk, (count) => count >= 20);
      fact(`ms of one of the server's writes, ${model}`, rows.at(-1)?.writeMs ?? undefined, (ms) => ms > 0 && ms < 1_000);
      fact(`percent of its Worker at 90 a minute, ${model}`, rows.at(-1)?.workerPercent, (percent) => percent > 2 && percent < 90);
    }
  }),
  "small-record": async () => await proves("record", "SMALL ROUND OF C", async () => {
    for (const record of [{ events: 40, places: 100, workers: 1 }, { events: 0, places: 20, workers: 2 }] as const) {
      const what = `after ${String(record.events)} Events, ${String(record.places)} places, ${String(record.workers)} Workers`;
      const told = await stopOf({ way: "left", use: 1.1, perMinute: 240, leadS: 10, warmS: 10, needS: 20, settleS: 15, standsS: 10, goesOnS: 60, tailS: 15, record });
      const { minutesAfter, ...rest } = told;
      tellsMinutes(`SMALL ROUND, NOT A RESULT, ${what}`, minutesAfter);
      reading(`SMALL ROUND, NOT A RESULT, ${what}:`, rest);
      const queues = Object.values(minutesAfter?.steps ?? {});
      const kindsIn = (type: string): readonly Readonly<Record<string, unknown>>[] => queues.flatMap((minutes) => minutes.flatMap((minute) => minute.kinds[type] === undefined ? [] : [minute.kinds[type]]));
      const sumOf = (type: string, field: string): number => kindsIn(type).reduce((sum, kind) => sum + Number(kind[field] ?? 0), 0);
      fact(`Workers that told of their steps, ${what}`, queues.length, (count) => count === 2 * record.workers);
      fact(`steps of instances that the Worker told of, ${what}`, sumOf("runProcess", "lives"), (count) => count >= 200);
      fact(`steps of parts that the Worker told of, ${what}`, sumOf("runIntakePart", "lives"), (count) => count >= 20);
      fact(`ms for which a step of an instance was held, ${what}`, sumOf("runProcess", "heldMs") / sumOf("runProcess", "lives"), (ms) => ms > 1 && ms < 30_000);
      fact(`queues whose places were read, ${what}`, Object.values(minutesAfter?.places ?? {}).reduce((sum, [first = {}]) => sum + Object.keys(first).length, 0), (count) => count >= 2 * record.workers);
      fact(`most places in use at once, ${what}`, Math.max(0, ...Object.values(minutesAfter?.places ?? {}).flatMap(([first = {}]) => Object.values(first).map(({ most }) => most))), (count) => count >= 1 && count <= record.places);
      fact(`steps done in the histories of parts, ${what}`, minutesAfter?.parts.reduce((sum, { done = 0 }) => sum + done, 0), (count) => count >= 20);
      fact(`steps done in the histories of instances, ${what}`, minutesAfter?.instances.reduce((sum, { done = 0 }) => sum + done, 0), (count) => count >= 100);
      fact(`percent of its share that the Worker used in the first minute after the stop, ${what}`, told.fullAfter, (percent) => percent > (record.workers === 1 ? 60 : 40) && percent <= 110);
      fact(`percent of the periods in which the busiest had used up its share, ${what}`, Math.max(...told.full.after.map(({ fullPeriodsPercent }) => fullPeriodsPercent)), (percent) => percent > 20 && percent <= 100);
      fact(`steps of parts whose Worker is known, ${what}`, told.stepsByAnotherWorker.parts.done, (count) => count >= 20);
      fact(`Workers that did at least a fifth of what the busiest did, ${what}`, told.full.after.filter(({ usedPercent }) => usedPercent >= Math.max(...told.full.after.map((one) => one.usedPercent)) / 5).length, (count) => count === record.workers);
      if (record.events > 0) fact(`Runs of parts that began anew, ${what}`, minutesAfter?.parts.reduce((sum, { "began anew": count = 0 }) => sum + count, 0), (count) => count >= 1);
    }
  }),
  "small-stop": async () => await proves("stop", "SMALL ROUND OF T", async () => {
    for (const [way, use] of [["places", 0.5], ["left", 0.5], ["left", 1.1]] as const) {
      const told = await stopOf({ way, use, perMinute: 120, leadS: 10, warmS: 10, needS: 20, settleS: 15, standsS: 10, goesOnS: 30, tailS: 15 });
      reading(`SMALL ROUND, NOT A RESULT, ${way} at ${String(use)}:`, told);
      fact(`tries of the disk, ${way} at ${String(use)}`, told.diskMs.n, (count) => count >= 30);
      if (use > 1) {
        fact(`percent of its share that the Worker used, ${way} at ${String(use)}`, told.usedBeforeTheStopPercent, (percent) => percent > 80);
        fact(`Messages that ended well a minute, ${way} at ${String(use)}`, told.finished.aMinute, (count) => count > 0);
        continue;
      }
      fact(`Messages that an instance took, ${way}`, told.kinds["committed"], (count) => count >= 0.9 * told.sent);
      fact(`open Messages at the return, ${way}`, told.openEachMinute[0], (count) => count >= 15);
      fact(`percent of its share that the Worker used, ${way}`, told.usedBeforeTheStopPercent, (percent) => percent > 25 && percent < 90);
    }
  }),
}, mode, async () => { await prepared(); }).catch((error: unknown) => { console.log(`READING ${kindOf(error)}`); });
