/**
 * Each new piece of the second trial once on the real server, with few instances, before the long parts may begin. It is whole only if every
 * piece shows what it did and no number that a verdict uses is missing, or zero where it cannot be. It judges nothing about scale.
 */
import { growthVerdict } from "./intake-judgement.ts";
import { climb, doneOf, foundNobody, overloaded, refusedOf, silentOne, step, unit, type Climbed, type Told } from "./intake-service.ts";
import { World, kind, output, reading, rounded, secondsLeft, share } from "./intake-world.ts";
import { kindOf, paced, sleep, steadily } from "./throughput-load.ts";
import { paid, publicationOf, waiter } from "./throughput-model.ts";
import { grown, namespace, refusals, useOf } from "./throughput-parts.ts";
import { spread } from "./throughput-statistics.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { looksSignal, partId, standingQuery } = await load("intake") as typeof import("../../src/intake.ts");

const short = { settleMs: 5_000, seconds: 20 };
const patient = { people: "patient" } as const;
const faults: string[] = [];

/** `isRight` is asked of a number that was read; one that is missing is never right. */
function read(piece: string, what: string, value: unknown, isRight: (value: number) => boolean = (number) => number > 0): void {
  const right = typeof value === "number" && Number.isFinite(value) && isRight(value);
  if (!right) faults.push(`${piece}: ${what} ${JSON.stringify(value) ?? "missing"}`);
  reading(`FIRST ${piece}: ${what}`, `${JSON.stringify(value) ?? "missing"} ${right ? "as it must be" : "WRONG"}`);
}
/** The same for a name instead of a number. */
function named(piece: string, what: string, value: string, wanted: RegExp): void {
  if (!wanted.test(value)) faults.push(`${piece}: ${what} ${value}`);
  reading(`FIRST ${piece}: ${what}`, `${value} ${wanted.test(value) ? "as it must be" : "WRONG"}`);
}
async function until(seconds: number, reached: () => Promise<boolean>): Promise<void> {
  for (const end = Date.now() + seconds * 1_000; Date.now() < end && !await reached().catch(() => false);) await sleep(300);
}

/** Looks that share a question over the ordinary client's connection, and a refused one that this code repeats itself. */
async function looks(piece: string): Promise<void> {
  const world = await World.open("first", "plain", 2, share, { ...patient, isCured: true });
  try {
    const crowd = await world.deploy("waits", await waiter(paid, "Crowd"));
    for (const id of ["a", "b", "c"]) await world.start(crowd, id);
    const part = world.client.workflow.getHandle(partId(world.name, paid));
    await until(15, async () => (await part.query(standingQuery)).entries === 3);
    read(piece, "entries of the part, of 3", (await part.query(standingQuery)).entries, (value) => value === 3);
    const ask = async (name: string, count: number) => (await Promise.all(Array.from({ length: count }, (_, at) => world.send(publicationOf(`${name}-${String(at)}`, paid, "nobody")))));
    const calm = await ask("calm", 40);
    read(piece, "Messages of 40 that rightly found nobody", calm.filter(({ kind: told }) => told === "noMatch").length, (value) => value === 40);
    read(piece, "most looks in one question", Math.max(...calm.map(({ effort }) => effort.together)), (value) => value >= 2 && value <= 50);
    read(piece, "looks that went without a question to a part", calm.filter(({ effort }) => effort.parts < 1 || effort.together < 1).length, (value) => value === 0);

    // The Worker of the part stands still with a Workflow Task; one Query waits behind it, so that the server refuses the other Worker's.
    const home = await world.homeOf(part.workflowId);
    named(piece, "the part lives in", home, /^worker-[12]$/u);
    const before = await refusals();
    await world.workers.pauseOne(home, true);
    await part.signal(looksSignal, 0);
    await sleep(300);
    const buffered = part.query(standingQuery).then(() => "answered", (error: unknown) => kindOf(error));
    await sleep(200);
    const asking = ask("busy", 20);
    await sleep(2_500);
    await world.workers.pauseOne(home, false);
    const busy = await asking;
    read(piece, "refused questions that this code repeated itself", busy.reduce((sum, { effort }) => sum + effort.refused, 0));
    read(piece, "refused Queries by the server's counter", refusedOf(grown(before, await refusals()), "QueryWorkflow"));
    read(piece, "Messages of 20 answered rightly in spite of it", busy.filter(({ kind: told }) => told === "noMatch").length, (value) => value === 20);
    reading(`FIRST ${piece}: the Query that waited`, `${await buffered}; finding took ${JSON.stringify(spread(busy.map(({ findMs }) => findMs)))}`);
  } finally {
    await world.close();
  }
}

/** Parts, keys and commands in a process of their own, and everything that the book of a load counts. */
async function ownProcess(piece: string): Promise<void> {
  const world = await World.open("first", "message", 3, share, { ...patient, isCured: true, ownWorkers: 1 });
  let isOver = false;
  try {
    const current = world.load("o");
    void paced(current, () => 60, () => isOver);
    const [from, fromMs] = [await world.sample(), Date.now()];
    await sleep(40_000);
    const use = useOf(from, await world.sample(), share);
    for (const [what, value] of Object.entries(doneOf(current, fromMs, Date.now()))) read(piece, `${what} a minute`, value);
    for (const way of ["key", "variable"] as const) read(piece, `Messages by ${way}`, current.book.efforts.filter((effort) => effort.way === way && effort.outcome.kind === "committed").length);
    read(piece, "looks of the people", current.book.looks);
    read(piece, "Messages that found nobody", foundNobody(current), (value) => value === 0);
    isOver = true;
    for (const [at, seconds] of use.workerSeconds.entries()) read(piece, `processor seconds of worker-${String(at + 1)}`, seconds);
    read(piece, "instances finished", current.book.journeys.filter(({ finishedMs }) => finishedMs !== null).length);
    named(piece, "the part lives in", await world.homeOf(partId(world.name, paid)), /^worker-3$/u);
    const [command] = await world.runs(`intake-command:${world.name}:`);
    named(piece, "a command lives in", command === undefined ? "no command" : await world.homeOf(command.workflowId), /^worker-3$/u);
    named(piece, "an instance lives in", await world.homeOf(world.workflowIdOf("o-000001")), /^worker-[12]$/u);
  } finally {
    isOver = true;
    await world.close();
  }
}

/** U, a climb in short steps that leaves 260 s for what follows, the plain comparison and the verdict's code, all on real numbers. */
async function service(piece: string): Promise<void> {
  const told: Told[] = [];
  const one = await unit("first", kind, share, {}, { settleMs: 10_000, seconds: 30 });
  read(piece, "U", one);
  const climbed: Climbed = await climb("first", kind, 1, share, one, 260, {}, short, told);
  read(piece, "steps tried", told.length, (value) => value >= 1);
  for (const [at, { window, use, times }] of told.entries()) {
    read(piece, `Messages of step ${String(at + 1)}`, times.length);
    read(piece, `their 95th percentile`, spread(times).p95Ms);
    read(piece, `finished a minute`, window.finishedPerMinute);
    read(piece, `machine percent`, use.machinePercent);
    read(piece, `Worker percent`, use.workersOfTheirSharePercent[0]);
  }
  const plain = await unit("first, plain", "plain", share, {}, { settleMs: 10_000, seconds: 30 });
  read(piece, "U of the plain comparison", plain);
  const world = await World.open("first", "plain", 1, share, patient);
  let isOver = false;
  try {
    const current = world.load("p");
    void steadily(current, 0.5 * plain, () => isOver);
    const { window, times } = await step("first, plain comparison", world, current, 0.5 * plain, share, short);
    read(piece, "plain instances finished a minute", window.finishedPerMinute);
    read(piece, "Messages of the plain comparison", times.length, (value) => value === 0);
  } finally {
    isOver = true;
    await world.close();
  }
  reading(`FIRST ${piece}: the verdict's code, NOT A RESULT`, growthVerdict(climbed, { ...climbed, workers: 4 }, { before: one, after: one }, null));
}

interface Searched { readonly kind?: string; readonly effort?: { readonly questions: number; readonly refused: number; readonly unanswered: number } }

/** The state that the server holds of the silent instance, and what its history says. */
async function heldTask(world: World, workflowId: string) {
  const { pendingWorkflowTask } = await world.client.workflowService.describeWorkflowExecution({ namespace, execution: { workflowId } });
  const events = (await world.client.workflow.getHandle(workflowId).fetchHistory()).events ?? [];
  return { isStarted: pendingWorkflowTask?.startedTime != null, by: events.map(({ workflowTaskStartedEventAttributes: begun }) => begun?.identity).find((who) => who != null) ?? "nobody",
    completed: events.filter(({ workflowTaskCompletedEventAttributes: done }) => done != null).length };
}

/** One instance that holds its Workflow Task, and 150 commands that ask it. */
async function silentInstance(piece: string): Promise<void> {
  const world = await World.open("first", kind, 2, share, { ...patient, isCured: true });
  let isOver = false;
  try {
    const current = world.load("q");
    void steadily(current, 60, () => isOver);
    await sleep(8_000);
    await silentOne(world, () => isOver);
    await sleep(1_500);
    let answered = 0;
    for (let at = 0; at < 150; at += 1) void world.send(publicationOf(`asks-${String(at)}`, paid, "nobody")).then(() => { answered += 1; }, () => undefined);
    // What a search did stands in the command's own history, where it ended without an answer.
    const ids = Array.from({ length: 150 }, (_, at) => `intake-command:${world.name}:asks-${String(at)}`);
    const [asked, begunAnew] = [new Set<string>(), new Set<string>()];
    const readAll = async (): Promise<boolean> => {
      const left = ids.filter((id) => !asked.has(id) || !begunAnew.has(id));
      for (let from = 0; from < left.length; from += 15) {
        await Promise.all(left.slice(from, from + 15).map(async (id) => {
          const events = (await world.client.workflow.getHandle(id).fetchHistory()).events ?? [];
          const ended = events.flatMap(({ activityTaskCompletedEventAttributes: done }) => done?.result?.payloads?.[0]?.data == null ? [] : [JSON.parse(Buffer.from(done.result.payloads[0].data).toString("utf8")) as Searched | null])
            .filter((each) => each?.kind === "later");
          // A question counts only to an instance, and it stands in the way of the search that the server refused it or nobody answered.
          if (ended.some((each) => each?.effort !== undefined && each.effort.questions > 0 && each.effort.refused + each.effort.unanswered > 0)) asked.add(id);
          if (ended.length >= 2) begunAnew.add(id);
        }));
      }
      return asked.size === ids.length && begunAnew.size > 0;
    };
    await sleep(15_000);
    await until(35, async () => { const isDone = await readAll(); if (!isDone) await sleep(3_000); return isDone; });
    const held = await heldTask(world, `silent-${world.name}`);
    read(piece, "its Workflow Task is begun, by the server's own state", held.isStarted ? 1 : 0);
    named(piece, "who took it, by the server's history", held.by, /^a Worker that hangs$/u);
    read(piece, "Workflow Tasks it ever completed", held.completed, (value) => value === 0);
    read(piece, "commands still open, of 150", 150 - answered, (value) => value === 150);
    read(piece, "commands whose question to it reached the server, of 150", asked.size, (value) => value === 150);
    read(piece, "commands that looked anew", begunAnew.size);
    read(piece, "Messages of the others", current.book.efforts.length);
    read(piece, "Messages of the others that found nobody", foundNobody(current), (value) => value === 0);
  } finally {
    isOver = true;
    await world.close();
  }
}

/** 64 names, each with a part of its own. */
async function manyNames(piece: string): Promise<void> {
  const world = await World.open("first", "key", 4, share, { ...patient, isCured: true, names: 64 });
  let isOver = false;
  try {
    read(piece, "models", world.deployed.length, (value) => value === 64);
    const current = world.load("n");
    void steadily(current, 240, () => isOver || current.book.journeys.length >= 64);
    await until(50, async () => (await world.parts()).size >= 64);
    const parts = await world.parts();
    read(piece, "parts", parts.size, (value) => value === 64);
    read(piece, "fewest Events of one", Math.min(...parts.values()));
    const wanted = new Set(world.deployed.map(({ suffix = "" }) => partId(world.name, paid + suffix)));
    read(piece, "parts that are those of the names", [...parts.keys()].filter((id) => wanted.has(id)).length, (value) => value === 64);
    const homes = new Map<string, number>();
    for (const id of parts.keys()) { const home = await world.homeOf(id); homes.set(home, (homes.get(home) ?? 0) + 1); }
    read(piece, "Workers in which they live", [...homes.keys()].filter((home) => /^worker-[1-4]$/u.test(home)).length, (value) => value >= 2);
    reading(`FIRST ${piece}: where they live`, Object.fromEntries(homes));
  } finally {
    isOver = true;
    await world.close();
  }
}

/** The overload's code with short times and a rate that is none. */
async function overloadCode(piece: string): Promise<void> {
  reading(`FIRST ${piece}:`, "what follows with the word OVERLOAD is NOT A RESULT");
  const before = await refusals();
  const told = await overloaded({ held: 0.5, perMinute: 40 }, { beforeS: 15, overloadS: 30, judgedS: 20, backS: 100, finishS: 30 });
  for (const [what, value] of Object.entries(told.done)) read(piece, `${what} a minute`, value);
  read(piece, "instances calculated", told.calculated);
  read(piece, "machine percent", told.machinePercent);
  read(piece, "oldest open command, ms", told.oldest);
  read(piece, "back after, ms", told.backMs, (value) => value >= 0);
  read(piece, "finished", told.finished);
  read(piece, "left or lost", told.left + told.lost, (value) => value === 0);
  const counted = grown(before, await refusals());
  const of = (words: string): number => Object.entries(counted).filter(([name]) => name.includes(words)).reduce((sum, [, count]) => sum + count, 0);
  reading(`FIRST ${piece}: no verdict uses them, told only`, { writesOfAWorkflow: of("_count UpdateWorkflowExecution"), locksNotGot: of("acquire_lock_failed"), tasksOutOfTime: of("to_close_timeout"), signalsRefused: refusedOf(counted, "SignalWorkflowExecution") });
}

/** About how long each takes, in seconds. */
const pieces: readonly (readonly [name: string, seconds: number, run: (piece: string) => Promise<void>])[] = [
  ["shared look", 45, looks], ["silent instance", 90, silentInstance], ["64 names", 70, manyNames], ["own process", 65, ownProcess], ["one step", 250, service], ["overload", 150, overloadCode]];

export async function first(): Promise<void> {
  for (const [name, seconds, run] of pieces) {
    if (secondsLeft() < seconds) { faults.push(`${name}: DID NOT RUN, ${String(secondsLeft())} s were left`); continue; }
    const began = Date.now();
    await run(name).catch((error: unknown) => { faults.push(`${name}: FAILED ${kindOf(error)}`); });
    reading(`FIRST ${name}: took`, `${String(rounded((Date.now() - began) / 1_000, 0))} s`);
  }
  reading(`FIRST: ${faults.length === 0 ? "WHOLE, the long parts may begin" : "NOT WHOLE, NOTHING ELSE RUNS"}`, faults);
  output("whole", String(faults.length === 0));
}
