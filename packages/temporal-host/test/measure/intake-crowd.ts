/**
 * Two lines that a cold reading of version 7 added; the limits were written before, in `INTAKE-6-FULL.md`, and for the cured crowd in `INTAKE-7-CURES.md`.
 *   small-name   a short round of `name`.
 *   name         one part that takes what 600 instances of one model and their Messages bring in a minute, and then twice that; it does not divide by its rate.
 *   small-crowd  a short round of `crowd`.
 *   crowd        healthy Messages beside 150 instances that hang in each question, and then with the places of all three kinds of question full.
 * Never merged.
 */
import { Entries, beginOf, each, eventsOf, fact, proves, readNow, resultLine, runs } from "./intake-entries.ts";
import { nameWord, partPhase, putOffIn } from "./full-rows.ts";
import { leastMessages, messageTimes } from "./intake-judgement.ts";
import { foundNobody } from "./intake-service.ts";
import { World, effortOf, measured, mode, reading, rounded, within } from "./intake-world.ts";
import { silentWord } from "./silent-rows.ts";
import { kindOf, sleep, steadily } from "./throughput-load.ts";
import { paid, publicationOf } from "./throughput-model.ts";
import { logsOf, prepared, useOf } from "./throughput-parts.ts";
import { spread } from "./throughput-statistics.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { commandWorkflowId, entriesSignal, looksQuery, partId } = await load("intake") as typeof import("../../src/intake.ts");
const { acceptMessage } = await load("intake-client") as typeof import("../../src/intake-client.ts");
const { lookOf, populationPort } = await load("population-port") as typeof import("../../src/population-port.ts");
const { intakeQueue } = await load("handler-queue") as typeof import("../../src/handler-queue.ts");

const cured = { people: "patient", isCured: true, sharesAsks: true, ownWorkers: 1 } as const;

async function nameOf(what: string, perSecond: number, seconds: number) {
  const world = await World.open("name", "plain", 2, 1, cured);
  let isOver = false;
  try {
    const entries = new Entries(world, perSecond);
    await entries.begin();
    await sleep(25_000);
    const [fromMs, before] = [Date.now(), await world.sample()];
    const looksMs: number[] = [];
    let unanswered = 0;
    const part = world.client.workflow.getHandle(entries.id);
    // As many looks as entries, as each instance gets one Message.
    const under = new Set<Promise<void>>();
    for (let at = 0; Date.now() < fromMs + seconds * 1_000; at += 1) {
      const sentMs = Date.now();
      const one: Promise<void> = world.client.withDeadline(sentMs + 5_000, async () => { await part.query(looksQuery, [{ name: `${paid}-busy`, key: `key-${String(at)}`, vars: [] }]); })
        .then(() => { looksMs.push(Date.now() - sentMs); }, () => { unanswered += 1; }).finally(() => { under.delete(one); });
      under.add(one);
      await sleep(Math.max(0, fromMs + (at + 1) * 1_000 / perSecond - Date.now()));
    }
    await Promise.all(under);
    const [toMs, use] = [Date.now(), useOf(before, await world.sample(), 1)];
    isOver = true;
    const { putMs, heard, givenUp, ...kept } = await entries.end();
    const { runs: all, gaps } = await readNow(world, entries.id);
    const phase = partPhase(all, gaps, 250, putMs, heard, fromMs, toMs);
    const looks = spread(looksMs);
    return { word: nameWord(phase, perSecond * (toMs - fromMs) / 1_000, kept, { ...looks, unanswered }, use.machinePercent),
      numbers: { aMinute: perSecond * 60, ...phase, looks, unansweredLooks: unanswered, kept, givenUpByTheServer: givenUp, eventsASecond: rounded(all.filter(({ beganMs }) => beganMs >= fromMs && beganMs < toMs).reduce((sum, { events }) => sum + events, 0) / ((toMs - fromMs) / 1_000), 0),
        secondsBetweenChanges: phase.changes === 0 ? null : rounded((toMs - fromMs) / 1_000 / phase.changes), workersPercent: use.workersOfTheirSharePercent, processors: use.parts.map(({ name, processors }) => [name, processors]), machinePercent: use.machinePercent } };
  } finally {
    if (!isOver) reading(`${what}:`, "ended before its time");
    await world.close();
  }
}
async function name(): Promise<void> {
  await within("one name", 1_000, async () => {
    const { word, numbers } = await nameOf("600 a minute", 10, 300);
    resultLine("ONE NAME AT 600 INSTANCES A MINUTE, NOT DIVIDED:", word);
    resultLine("one name at 600, its numbers:", numbers);
    const twice = await nameOf("1,200 a minute", 20, 180);
    resultLine("one name at 1,200, read without a limit:", { ...twice.word, ...twice.numbers });
  });
}
async function smallName(): Promise<void> {
  await proves("name", "SMALL ROUND OF ONE NAME", async () => {
    const { numbers } = await nameOf("small", 10, 45);
    reading("SMALL ROUND, NOT A RESULT:", numbers);
    fact("entries with their word, of 450", numbers.entries, (value) => value >= 400);
    fact("looks with an answer, of 450", numbers.looks.n, (value) => value >= 400);
    fact("changes of Run", numbers.changes);
  });
}

/** Two names, so that neither part reaches the 700 entries at which it divides. */
const hungName = (at: number): string => at % 2 === 0 ? "Hung-a" : "Hung-b";
const orderOf = (at: number): string => `hung-${String(at)}`;
interface Lasts { readonly warmS: number; readonly phaseS: number; readonly rooms: number; readonly stuckParts: number; readonly newASecond: number }
/** How long the longest Workflow Task took that one of these Workflows completed in this time. */
async function longestTaskMs(world: World, ids: readonly string[], fromMs: number, toMs: number): Promise<number> {
  const longest = await each(ids, 8, async (id) => (await readNow(world, id)).runs.flatMap(({ tasks }) => tasks).filter(({ startedMs, endMs, end }) => end === "completed" && startedMs !== null && endMs !== null && endMs >= fromMs && endMs < toMs).map(({ startedMs, endMs }) => endMs! - startedMs!));
  return rounded(Math.max(0, ...longest.flat()), 0);
}
async function crowdOf(what: string, { warmS, phaseS, rooms, stuckParts, newASecond }: Lasts) {
  const world = await World.open("crowd", "key", 2, 1, cured);
  let [isOver, isFilling] = [false, false];
  const { workflow } = world.client;
  try {
    const nobody = `nobody-${world.name}`;
    const current = world.load("q");
    void steadily(current, 60, () => isOver);
    await sleep(warmS * 1_000);
    const spanOf = async (name: string) => {
      const [fromMs, told] = [Date.now(), await measured(`${what}: ${name}`, world, current, phaseS, 1)];
      const toMs = Date.now();
      return { name, fromMs, toMs, told, effort: effortOf(current, fromMs, toMs)["key"], messages: spread(messageTimes(current.book, fromMs, toMs)) };
    };
    const before = await spanOf("nobody hangs");

    // A Workflow whose queue no Worker serves leaves each question without an answer for all of its time, as one does that waits for its rebuild.
    let hung = 0;
    const sent: string[] = [];
    let unsent = 0;
    const under = new Set<Promise<unknown>>();
    const follows = (one: Promise<unknown>): void => { const it = one.catch(() => { unsent += 1; }).finally(() => { under.delete(it); }); under.add(it); };
    const send = async (id: string, name: string, order: string): Promise<void> => { sent.push(id); await acceptMessage(world.client, world.name, world.name, publicationOf(id, name, order), true); };
    const hangs = async (): Promise<number> => {
      const at = hung;
      hung += 1;
      const id = `hung-${String(at)}-${world.name}`;
      await workflow.start("runTrialReceiver", { workflowId: id, taskQueue: nobody });
      const look = lookOf(populationPort.decodeCommand("publish", publicationOf("m", hungName(at), orderOf(at))).command);
      await workflow.signalWithStart("runIntakePart", { workflowId: partId(world.name, hungName(at)), taskQueue: intakeQueue(world.name), signal: entriesSignal, args: [beginOf()], workflowIdConflictPolicy: "USE_EXISTING",
        signalArgs: [{ from: id, removals: [], puts: [{ id: 1, entry: { instance: id, life: 1, revision: 1, wait: "Waits 1 ", name: hungName(at), key: `key-${String(at)}`, vars: look?.vars ?? null } }] }] });
      return at;
    };
    await each(Array.from({ length: rooms }), 20, async () => { const at = await hangs(); await send(`to-hung-${String(at)}`, hungName(at), orderOf(at)); });
    await sleep(15_000);
    const many = await spanOf(`${String(rooms)} hang`);

    // All places full: names whose part hangs itself, and each second some instances more, since a Worker asks each of them once and then leaves it to its room.
    const taken = new Set([partId(world.name, paid), partId(world.name, hungName(0)), partId(world.name, hungName(1))]);
    const stuck: string[] = [];
    for (let at = 0; stuck.length < stuckParts; at += 1) { const its = partId(world.name, `stuck-${String(at)}`); if (!taken.has(its)) { taken.add(its); stuck.push(`stuck-${String(at)}`); } }
    await each(stuck, 20, async (its) => { await workflow.start("runIntakePart", { workflowId: partId(world.name, its), taskQueue: nobody, args: [beginOf()] }); await send(`to-${its}`, its, "nobody"); });
    isFilling = true;
    void (async () => { while (isFilling) { follows(hangs().then((at) => send(`to-hung-${String(at)}`, hungName(at), orderOf(at)))); await sleep(1_000 / newASecond); } })();
    await sleep(10_000);
    const all = await spanOf("all places are full");
    isFilling = false;
    await Promise.all(under);
    isOver = true;

    const parts = [partId(world.name, paid), partId(world.name, hungName(0)), partId(world.name, hungName(1))];
    const phases = [before, many, all];
    const words = [many, all].map((span) => silentWord({ messages: [before.messages.n, span.messages.n], p95Ms: [before.messages.p95Ms, span.messages.p95Ms], finishedAMinute: [before.told.window.finishedPerMinute, span.told.window.finishedPerMinute],
      lost: span.told.window.lost, foundNobody: foundNobody(current), silentAnswered: 0, partLostTasks: 0, machinePercent: span.told.use.machinePercent }, null));
    const ends = await each(sent, 16, async (id) => (await workflow.getHandle(commandWorkflowId(world.name, id)).describe().catch(kindOf)));
    const logs = (await each(world.workers.names, 2, async (worker) => await logsOf(worker, before.fromMs))).join("\n");
    const longest: number[] = [];
    for (const { fromMs, toMs } of phases) longest.push(await longestTaskMs(world, parts, fromMs, toMs));
    return { words, numbers: { messagesMs: phases.map(({ messages }) => messages), finishedAMinute: phases.map(({ told }) => told.window.finishedPerMinute), workersPercent: phases.map(({ told }) => told.use.workersOfTheirSharePercent),
      machinePercent: phases.map(({ told }) => told.use.machinePercent), longestTaskOfThePartsMs: longest, effort: phases.map(({ effort }) => effort), putOff: phases.map((span) => putOffIn(logs, paid, span)), hung, stuckParts: stuck.length, commandsSent: sent.length, unsent,
      // Nobody could answer them, so none may be refused or told that nobody waits.
      commandsEnded: ends.filter((told) => typeof told === "string" || told.status.name !== "RUNNING").length, eventsOfOneCommand: (await eventsOf(world, commandWorkflowId(world.name, "to-hung-0"))).length } };
  } finally {
    [isOver, isFilling] = [true, false];
    await world.close();
  }
}
async function crowd(): Promise<void> {
  await within("the crowd", 1_050, async () => {
    const { words: [many, all], numbers } = await crowdOf("the crowd", { warmS: 30, phaseS: leastMessages + 10, rooms: 150, stuckParts: 150, newASecond: 4 });
    resultLine("HEALTHY MESSAGES BESIDE 150 INSTANCES THAT HANG:", many);
    resultLine("HEALTHY MESSAGES WITH ALL PLACES FULL:", all);
    resultLine("the crowd, its numbers [nobody hangs, 150 hang, all places full]:", numbers);
  });
}
async function smallCrowd(): Promise<void> {
  await proves("crowd", "SMALL ROUND OF THE CROWD", async () => {
    const { numbers } = await crowdOf("SMALL ROUND, NOT A RESULT", { warmS: 15, phaseS: 40, rooms: 40, stuckParts: 40, newASecond: 4 });
    reading("SMALL ROUND, NOT A RESULT:", numbers);
    fact("healthy Messages in each phase", Math.min(...numbers.messagesMs.map(({ n }) => n)));
    fact("instances that hang", numbers.hung, (value) => value >= 150);
    fact("commands to them that could not be sent", numbers.unsent, (value) => value === 0);
    fact("commands to them that ended", numbers.commandsEnded, (value) => value === 0);
    fact("ms of the longest Workflow Task of the parts", Math.min(...numbers.longestTaskOfThePartsMs));
  });
}

await runs({ "small-name": smallName, name, "small-crowd": smallCrowd, crowd }, mode, prepared);
