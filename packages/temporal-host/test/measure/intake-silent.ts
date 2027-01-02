/**
 * Whether the waiting room keeps one silent instance, or ten, from slowing the others; the limits and what each phase holds were written before, in `INTAKE-7-CURES.md`.
 *   small   a short round with two silent instances, with which the long ones are held back or let go.
 *   arm     SILENT instances whose step throws on the instances' own Worker get 150 Messages a minute together beside healthy ones, read apart while they only wait,
 *           while they are released, and after that; then the control, whose Workers are as busy with healthy ones alone.
 *   both    the calm and the silence alone, with the kernel in the intake's bundle and without it, one after the other on one machine, each with its control;
 *           FIRST says which comes first. Each Worker tells the clean-ups of its memory. Never merged.
 */
import { causeWord, cleanUpsIn, metOne, type Half } from "./clean-ups.ts";
import { mostWithin, unansweredOf } from "./full-rows.ts";
import { each, eventsOf, fact, orderOfSilent, proves, readNow, resultLine, runs, silentId, silentOnes } from "./intake-entries.ts";
import { foundNobody } from "./intake-service.ts";
import { answeredFrom, leastMessages, messageTimes } from "./intake-judgement.ts";
import { World, effortOf, mode, reading, rounded, setting, within } from "./intake-world.ts";
import { foreignTo, nextRate, phaseWord, planned, releaseOf, spanOf, usedIn, type Phase, type Span } from "./silent-phases.ts";
import { askedOf, questionsAllowed, silentWord } from "./silent-rows.ts";
import { paced, sleep, steadily, type Load } from "./throughput-load.ts";
import { paid, publicationOf } from "./throughput-model.ts";
import { logsOf, prepared } from "./throughput-parts.ts";
import { spread, windowOf } from "./throughput-statistics.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { commandWorkflowId, partId, roomWorkflowId } = await load("intake") as typeof import("../../src/intake.ts");
const { acceptMessage } = await load("intake-client") as typeof import("../../src/intake-client.ts");
/** Healthy instances a minute. */
const usual = 60;
type PartArgs = import("../../src/intake.ts").PartArgs;

const commandOf = (world: World, at: number): string => commandWorkflowId(world.name, `asks-${String(at)}`);
const openOnes = async (world: World): Promise<number> =>
  (await world.client.workflow.count(`WorkflowId STARTS_WITH "${commandWorkflowId(world.name, "asks-")}" AND ExecutionStatus = "Running"`)).count;

/** Every ten seconds what each Worker and the machine used so far, so that a phase can be read whose ends only the histories tell. */
function watched(world: World, isOver: () => boolean) {
  const samples: Awaited<ReturnType<World["sample"]>>[] = [];
  void (async () => { while (!isOver()) { samples.push(await world.sample()); await sleep(10_000); } })().catch((error: unknown) => { reading("the readings of the use ended", String(error)); });
  return samples;
}
type Samples = ReturnType<typeof watched>;
const readOf = (current: Load, samples: Samples, span: Span): Phase => {
  const { finishedPerMinute, lost } = windowOf(current.book, span.fromMs, span.toMs);
  return { timesMs: messageTimes(current.book, span.fromMs, span.toMs).map((ms) => Math.round(ms)), finishedAMinute: finishedPerMinute, lost, use: usedIn(samples, span) };
};
const shortly = (current: Load, span: Span, { timesMs, use, finishedAMinute, lost }: Phase) => ({ seconds: rounded((span.toMs - span.fromMs) / 1_000, 0), messages: spread(timesMs), finishedAMinute, lost, use, effort: effortOf(current, span.fromMs, span.toMs)["key"] });

/** Messages to the silent ones in turn, until it is over. */
function askingOf(world: World, silent: number, perMinute: number, isOver: () => boolean) {
  let [sent, unsent] = [0, 0];
  const beganMs = Date.now();
  const over = (async () => {
    const under = new Set<Promise<unknown>>();
    while (!isOver()) {
      const at = sent;
      sent += 1;
      const one: Promise<unknown> = acceptMessage(world.client, world.name, world.name, publicationOf(`asks-${String(at)}`, paid, orderOfSilent(at % silent)), true).catch(() => { unsent += 1; }).finally(() => { under.delete(one); });
      under.add(one);
      await sleep(Math.max(0, beganMs + sent * 60_000 / perMinute - Date.now()));
    }
    await Promise.all(under);
  })();
  return { beganMs, over, counts: () => ({ sent, unsent }) };
}

interface Long { readonly silent: number; readonly isSmall: boolean; readonly calmS: number; readonly fillS: number; readonly perMinute: number }
type Bundle = "whole" | "own";
/** `bundle` is said where the trial compares the two; such Workers also tell each clean-up of their memory. */
const open = async (bundle?: Bundle) => await World.open("silent", "key", 2, 0.25, { people: "patient", isCured: true, sharesAsks: true, ...bundle === undefined ? {} : { adds: () => ({ INTAKE_BUNDLE: bundle }), tellsCleanUps: true } });
async function armOf({ silent, isSmall, calmS, fillS, perMinute }: Long) {
  const name = `${isSmall ? "SMALL ROUND, NOT A RESULT: " : ""}${String(silent)} silent`;
  const world = await open();
  let [isOver, isSending] = [false, true];
  try {
    const current = world.load("q");
    void steadily(current, usual, () => isOver);
    const samples = watched(world, () => isOver);
    await sleep(isSmall ? 15_000 : 30_000);
    const calmSpan = { fromMs: Date.now(), toMs: Date.now() + calmS * 1_000 };
    await sleep(calmS * 1_000);

    await silentOnes(world, silent, () => isOver, "throws");
    const asks = askingOf(world, silent, perMinute, () => !isSending);
    const { beganMs } = asks;
    const stillOpen: number[] = [];
    while (Date.now() < beganMs + fillS * 1_000) { await sleep(Math.min(60_000, Math.max(1, beganMs + fillS * 1_000 - Date.now()))); stillOpen.push(await openOnes(world)); }
    isSending = false;
    await asks.over;
    const { sent, unsent } = asks.counts();

    // The instances are ended, as an operator would: each command hears so as it comes back.
    const endedMs = Date.now();
    for (let at = 0; at < silent; at += 1) await world.client.workflow.getHandle(silentId(world, at)).terminate("the trial ends its silence");
    let left = await openOnes(world);
    while (left > 0 && Date.now() < endedMs + 60_000) { await sleep(3_000); left = await openOnes(world); }
    isOver = true;

    const part = world.client.workflow.getHandle(partId(world.name, paid));
    const { runs: partRuns, gaps } = await readNow(world, part.workflowId);
    const input = (await eventsOf(world, part.workflowId, partRuns[0]?.runId))[0]?.workflowExecutionStartedEventAttributes?.input?.payloads?.[0]?.data;
    const carries = input != null && (JSON.parse(Buffer.from(input).toString("utf8")) as PartArgs).limits.carries === true;
    const partLostTasks = gaps.filter(({ fromMs, ms }) => fromMs + ms > beganMs && fromMs < endedMs).reduce((sum, { late, hidden }) => sum + late + hidden, 0);

    const asked = await each(Array.from({ length: sent }, (_, at) => commandOf(world, at)), 16, async (id) => askedOf(await eventsOf(world, id)));
    const refused = asked.filter(({ kind }) => kind === "refused");
    const answeredEarly = asked.filter(({ toMs, kind }) => toMs !== null && toMs < endedMs && kind !== "refused").length;
    // What our own Workers say of each question that nobody answered: from the second minute on, when the pauses have grown.
    const unanswered = (await each(world.workers.names, 2, async (worker) => unansweredOf(await logsOf(worker, beganMs)))).flat();
    const mostAsked = Math.max(0, ...Array.from({ length: silent }, (_, at) => mostWithin(unanswered.filter(({ instance, atMs }) => instance === silentId(world, at) && atMs >= beganMs + 60_000 && atMs < endedMs).map(({ atMs }) => atMs), 200_000)));
    const roomEvents = (await eventsOf(world, roomWorkflowId(world.name, silentId(world, 0))).catch(() => [])).length;
    const release = releaseOf(asked);
    const [silence, after] = isSmall ? [spanOf(beganMs, [0, fillS]), spanOf(beganMs, [0, fillS])] : [spanOf(beganMs, planned.silence), spanOf(beganMs, planned.after)];
    const spans = { calm: calmSpan, silence, ...release === null ? {} : { release }, after };
    const phases = Object.fromEntries(Object.entries(spans).map(([which, span]) => [which, readOf(current, samples, span)])) as Readonly<Record<keyof typeof spans, Phase>>;
    const told = refused.filter(({ fromMs }) => release !== null && fromMs <= release.fromMs).map(({ toMs }) => toMs!);
    // By the limits of the trial before: the questions to one instance, whom a refusal names, and how long a command was open.
    const rules = silentWord({ messages: [200, 200], p95Ms: [0, 0], finishedAMinute: [1, 1], lost: 0, machinePercent: 0, foundNobody: foundNobody(current), silentAnswered: answeredEarly, partLostTasks }, { mostAsked, refused, openMs: Math.max(0, ...asked.map(({ fromMs, toMs }) => (toMs ?? Date.now()) - fromMs)) });
    const facts = { foundNobody: foundNobody(current), silentAnswered: answeredEarly, partLostTasks };
    const row = { sent, unsent, openEachMinute: stillOpen, refused: refused.length, foreign: foreignTo(silence, release, after, asked), rules,
      phases: Object.fromEntries(Object.entries(spans).map(([which, span]) => [which, shortly(current, span, phases[which as keyof typeof spans])])),
      release: release === null ? null : { beganS: rounded((release.fromMs - beganMs) / 1_000, 0), lastsS: rounded((release.toMs - release.fromMs) / 1_000, 0), told: told.length, mostInASecond: mostWithin(told, 1_000) },
      laterOnesMs: spread(refused.filter(({ fromMs }) => release !== null && fromMs > release.fromMs).map(({ fromMs, toMs }) => toMs! - fromMs)),
      questionsWithoutAnswer: { byTheRooms: unanswered.filter(({ byRoom }) => byRoom).length, byCommands: unanswered.filter(({ byRoom }) => !byRoom).length, mostToOneIn200S: mostAsked, allowed: questionsAllowed }, eventsOfTheFirstRoom: roomEvents,
      stillOpenAfterTheEnd: left, eventsOfOneCommand: spread(asked.map(({ events }) => events)), searchesOfOneCommand: spread(asked.map(({ searches }) => searches.length)), partRuns: partRuns.length, carries };
    return { name, phases, facts, row, metSilent: asked.reduce((sum, { searches }) => sum + searches.filter(({ silent: of }) => of !== null).length, 0), roomsAsked: unanswered.filter(({ byRoom }) => byRoom).length, answeredEarly };
  } finally {
    [isOver, isSending] = [true, false];
    await world.close();
  }
}

const targets = ["silence", "release", "after"] as const;
/** The same Workers, nobody silent, and so many healthy instances more that they use as much as in each phase of the arm. */
async function controlOf(phases: Readonly<Partial<Record<"calm" | (typeof targets)[number], Phase>>>, seconds: Readonly<Record<(typeof targets)[number], number>>, [settleS, readS]: readonly [number, number], bundle?: Bundle) {
  const world = await open(bundle);
  let isOver = false;
  try {
    const [current, more] = [world.load("q"), world.load("more")];
    let rate = 0;
    void steadily(current, usual, () => isOver);
    void (async () => { while (rate === 0 && !isOver) await sleep(200); await paced(more, () => rate, () => isOver); })();
    const samples = watched(world, () => isOver);
    const used = async (s: number): Promise<number> => { const fromMs = Date.now(); const before = await world.sample(); await sleep(s * 1_000); return usedIn([before, await world.sample()], { fromMs, toMs: Date.now() })?.processors ?? Number.NaN; };
    await sleep(30_000);
    const base = { base: await used(readS), usual };
    const found: Partial<Record<(typeof targets)[number], Phase>> = {};
    const rates: unknown[] = [];
    for (const which of targets) {
      const target = phases[which]?.use?.processors;
      if (target === undefined) continue;
      rate = nextRate(0, base.base, base, target);
      await sleep(settleS * 1_000);
      const read = await used(readS);
      const tried = rate;
      rate = nextRate(rate, read, base, target);
      await sleep(settleS * 1_000);
      const span = { fromMs: Date.now(), toMs: Date.now() + seconds[which] * 1_000 };
      await sleep(seconds[which] * 1_000 + 500);
      samples.push(await world.sample());
      found[which] = readOf(current, samples, span);
      rates.push({ which, target, tried, read, rate, ...shortly(current, span, found[which]) });
    }
    isOver = true;
    return { base: base.base, found, rates };
  } finally {
    isOver = true;
    await world.close();
  }
}

async function arm(): Promise<void> {
  const silent = Number(setting("SILENT", "1"));
  await within(`${String(silent)} silent`, 2_150, async () => {
    const { name, phases, facts, row } = await armOf({ silent, isSmall: false, calmS: leastMessages + 10, fillS: planned.after[1], perMinute: 150 });
    resultLine(`${name}, its numbers:`, row);
    const control = await controlOf(phases, { silence: 150, release: 110, after: 110 }, [25, 20]);
    resultLine(`${name}, the control at the same use:`, control.rates);
    for (const which of targets) {
      const phase = phases[which] as Phase | undefined;
      if (phase === undefined) { resultLine(`${name}, ${which}:`, "NOT MEASURED"); continue; }
      resultLine(`${name}, ${which}:`, { ...row.foreign.length > 0 ? { foreign: row.foreign } : {}, ...phaseWord(phases.calm, phase, control.found[which] ?? null, facts) });
    }
    // One release has some hundred healthy Messages, so the two jobs with as many silent ones are judged together.
    reading(`${name}, every time of the healthy ones, calm, in the release and in its control:`, [phases.calm.timesMs, phases.release?.timesMs, control.found.release?.timesMs]);
  });
}

/** One bundle: the calm, then the silence alone, and the same Workers as busy without anybody silent. */
async function halfOf(bundle: Bundle, silent: number, [calmS, silence, controlS]: readonly [calmS: number, silence: readonly [number, number], controlS: number]) {
  const world = await open(bundle);
  let isOver = false;
  let phases: Readonly<Record<"calm" | "silence", Phase>>;
  let half: Half;
  let numbers: Readonly<Record<string, unknown>>;
  try {
    const current = world.load("q");
    void steadily(current, usual, () => isOver);
    const samples = watched(world, () => isOver);
    await sleep(30_000);
    const calm = { fromMs: Date.now(), toMs: Date.now() + calmS * 1_000 };
    await sleep(calmS * 1_000);
    await silentOnes(world, silent, () => isOver, "throws");
    const asks = askingOf(world, silent, 150, () => isOver);
    const span = spanOf(asks.beganMs, silence);
    await sleep(span.toMs - Date.now() + 500);
    const openNow = await openOnes(world);
    isOver = true;
    samples.push(await world.sample());
    await asks.over;
    phases = { calm: readOf(current, samples, calm), silence: readOf(current, samples, span) };
    const cleanUps = (await each(world.workers.names, 2, async (worker) => cleanUpsIn(await logsOf(worker, calm.fromMs, true)).map((one) => ({ ...one, thread: `${worker} ${one.thread}` })))).flat();
    const within = ({ fromMs, toMs }: Span) => cleanUps.filter((one) => one.toMs >= fromMs && one.fromMs < toMs);
    const tell = (time: Span) => [...new Set(within(time).map(({ thread }) => thread))].map((thread) => {
      const its = within(time).filter((one) => one.thread === thread);
      const took = its.map(({ fromMs, toMs }) => Math.round(toMs - fromMs));
      return { thread: thread.slice(0, 8), count: its.length, longestMs: Math.max(...took), togetherMs: took.reduce((sum, ms) => sum + ms, 0), heapMiB: Math.round(its.at(-1)!.heapMiB) };
    }).sort((one, other) => other.heapMiB - one.heapMiB);
    const sent = answeredFrom(current.book, span.fromMs, span.toMs);
    const calmP95Ms = spread(phases.calm.timesMs).p95Ms;
    const slow = sent.filter(({ tookMs }) => tookMs > 2 * (calmP95Ms ?? Infinity));
    const threads = tell(span);
    half = { calmP95Ms, p95Ms: spread(phases.silence.timesMs).p95Ms, longestMs: Math.max(0, ...threads.map(({ longestMs }) => longestMs)), heapMiB: Math.max(0, ...threads.map(({ heapMiB }) => heapMiB)), slow: slow.length, slowMetOne: metOne(slow, cleanUps, 200) };
    const used = (at: number) => [...samples.reduce((best, one) => Math.abs(one.atMs - at) < Math.abs(best.atMs - at) ? one : best).used].filter(([name]) => name.startsWith("worker-")).map(([, { heldBackS, memoryMiB }]) => ({ heldBackS: rounded(heldBackS, 1), memoryMiB }));
    numbers = { ...asks.counts(), openNow, calm: shortly(current, calm, phases.calm), silence: shortly(current, span, phases.silence), foundNobody: foundNobody(current), cleanUps: { calm: tell(calm), silence: threads }, ofTheFastMetOne: metOne(sent.filter(({ tookMs }) => tookMs <= (calmP95Ms ?? 0)), cleanUps, 200),
      workers: { calmBegins: used(calm.fromMs), calmEnds: used(calm.toMs), silenceBegins: used(span.fromMs), silenceEnds: used(span.toMs) } };
  } finally {
    isOver = true;
    await world.close();
  }
  const control = await controlOf(phases, { silence: controlS, release: 0, after: 0 }, [25, 20], bundle);
  const facts = { foundNobody: 0, silentAnswered: 0, partLostTasks: 0 };
  return { half, numbers, control: control.rates, word: phaseWord(phases.calm, phases.silence, control.found.silence ?? null, facts) };
}
async function both(): Promise<void> {
  const silent = Number(setting("SILENT", "1"));
  const order: readonly Bundle[] = setting("FIRST", "whole") === "whole" ? ["whole", "own"] : ["own", "whole"];
  await within(`${String(silent)} silent, both bundles`, 2_200, async () => {
    const halves = new Map<Bundle, Awaited<ReturnType<typeof halfOf>>>();
    for (const bundle of order) {
      const one = await halfOf(bundle, silent, [leastMessages + 10, planned.silence, 150]);
      halves.set(bundle, one);
      resultLine(`${String(silent)} silent, the ${bundle} bundle, silence alone:`, one.word);
      resultLine(`${String(silent)} silent, the ${bundle} bundle, its numbers:`, { ...one.half, ...one.numbers });
      resultLine(`${String(silent)} silent, the ${bundle} bundle, the control at the same use:`, one.control);
    }
    resultLine(`${String(silent)} silent, the cause:`, causeWord(halves.get("whole")!.half, halves.get("own")!.half));
  });
}
async function smallBoth(): Promise<void> {
  await proves("both", "SMALL ROUND OF BOTH BUNDLES", async () => {
    for (const bundle of ["whole", "own"] as const) {
      const { half, numbers } = await halfOf(bundle, 2, [30, [20, 90], 30]);
      reading(`SMALL ROUND, NOT A RESULT, the ${bundle} bundle:`, { ...half, ...numbers });
      fact(`${bundle}: Messages of the healthy ones in the silence`, (numbers as { readonly silence: { readonly messages: { readonly n: number } } }).silence.messages.n);
      fact(`${bundle}: MiB in the fullest thread after a clean-up, so the Workers tell them`, half.heapMiB);
    }
  });
}

async function small(): Promise<void> {
  await proves("room", "SMALL ROUND OF THE ROOM", async () => {
    const { row, phases, metSilent, roomsAsked, answeredEarly } = await armOf({ silent: 2, isSmall: true, calmS: 30, fillS: 45, perMinute: 300 });
    reading("SMALL ROUND, NOT A RESULT:", row);
    fact("Messages of the healthy ones before and with them", Math.min(phases.calm.timesMs.length, phases.silence.timesMs.length));
    fact("commands sent", row.sent, (sent) => sent >= 200);
    fact("commands that could not be sent", row.unsent, (unsent) => unsent === 0);
    fact("commands open while they are silent", Math.min(...row.openEachMinute));
    fact("searches that name a silent instance", metSilent);
    fact("commands that a silent instance answered", answeredEarly, (early) => early === 0);
    fact("questions of the rooms that nobody answered", roomsAsked);
    fact("Events of a room", row.eventsOfTheFirstRoom);
    fact("the part was begun as one that carries its words", Number(row.carries));
    fact("processors that the Workers used", phases.silence.use?.processors);
    const control = await controlOf({ silence: { ...phases.silence, use: { processors: (phases.calm.use?.processors ?? 0) * 1.5, machinePercent: 0 } } }, { silence: 40, release: 0, after: 0 }, [20, 20]);
    reading("SMALL ROUND, NOT A RESULT, the control at half as much again:", control);
    const reached = (control.found.silence?.use?.processors ?? 0) / ((phases.calm.use?.processors ?? 0) * 1.5);
    fact("percent of the wanted use that the control reached", rounded(reached * 100, 0), (percent) => percent >= 70 && percent <= 140);
  });
}

await runs({ small, arm, both, "small-both": smallBoth }, mode, prepared);
