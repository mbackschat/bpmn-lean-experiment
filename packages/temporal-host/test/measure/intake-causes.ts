/**
 * The cause of each fault that the second trial of the intake left, and the cure of each; the limits were written before, in `INTAKE-3-CAUSES.md`.
 *   first    proves that what the others count is counted. They begin only if it is whole.
 *   small    a small round of each arrangement of `change` or `silent` (SMALL a or b), which begin only if it came through.
 *   change   one part alone and what each change of its Run costs: ARM a, b, c or d, BUSY with plain instances beside it.
 *   silent   one silent instance and ASKS commands that ask it, by each of ARMS in turn.
 * Never merged.
 */
import { foundNobody, refusedOf, silentOne } from "./intake-service.ts";
import { leastMessages, limitMs, messageTimes } from "./intake-judgement.ts";
import { World, kind, measured, mode, output, reading, rounded, secondsLeft, setting, within } from "./intake-world.ts";
import { End, changesOf, cureWord, elsewhere, gapsOf, hypothesisWord, runOf, standstillMs, type Gap, type Run } from "./task-rows.ts";
import { kindOf, paced, sleep, steadily } from "./throughput-load.ts";
import { paid, publicationOf } from "./throughput-model.ts";
import { docker, grown, logsOf, prepared, refusals, useOf } from "./throughput-parts.ts";
import { spread } from "./throughput-statistics.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { entriesSignal, partId } = await load("intake") as typeof import("../../src/intake.ts");
type PartArgs = import("../../src/intake.ts").PartArgs;
type HeldEntry = import("../../src/intake.ts").HeldEntry;

const resultLine = (what: string, told: unknown): void => { console.log(`RESULT ${what} ${typeof told === "string" ? told : JSON.stringify(told)}`); };
const eighth = 0.125;
const patient = { people: "patient" } as const;
async function until(seconds: number, reached: () => Promise<boolean>): Promise<boolean> {
  for (const end = Date.now() + seconds * 1_000; Date.now() < end; await sleep(300)) if (await reached().catch(() => false)) return true;
  return false;
}

/** All Runs of a chain from its first on. */
async function runsOf(world: World, workflowId: string, firstRunId: string): Promise<readonly Run[]> {
  const runs: Run[] = [];
  for (let runId: string | null = firstRunId; runId !== null;) {
    const { events: read } = await world.client.workflow.getHandle(workflowId, runId).fetchHistory();
    const events: NonNullable<typeof read> = read ?? [];
    runs.push(runOf(runId, events));
    runId = events.at(-1)?.workflowExecutionContinuedAsNewEventAttributes?.newExecutionRunId ?? null;
  }
  return runs;
}

/** The chain, and the time between its completed Tasks up to now, a standstill that still lasts included. */
async function readNow(world: World, workflowId: string, firstRunId: string): Promise<{ readonly runs: readonly Run[]; readonly gaps: readonly Gap[] }> {
  const attempt = (await world.client.workflow.getHandle(workflowId).describe()).raw.pendingWorkflowTask?.attempt ?? 0;
  const atMs = Date.now();
  const runs = await runsOf(world, workflowId, firstRunId);
  return { runs, gaps: gapsOf(runs, { atMs, attempt }) };
}

/** The completions of this Workflow that the server says it refused, those of which it writes no Event included. */
async function refusedByLog(workflowId: string, sinceMs: number): Promise<number> {
  const lines = (await logsOf("temporal", sinceMs)).split("\n");
  const refused = lines.filter((line) => line.includes("Failing the workflow task") && line.includes(workflowId) && /unhandled_?command/iu.test(line)).length;
  if (refused === 0) reading("the server's log names no refused completion; its lines on failures begin:", { lines: lines.length, like: lines.filter((line) => /Failing|nhandled/u.test(line)).slice(0, 2).map((line) => line.slice(0, 400)) });
  return refused;
}

/** One part, to which entries come and go at a steady rate, each from another Workflow that only stores what it hears. */
class Entries {
  readonly id: string;
  firstRunId = "";
  /** When each entry was sent, by its number. */
  readonly sentMs = new Map<number, number>();
  /** Signals that the client gave up and that this code sent again (rule 1). */
  repeats = 0;
  readonly runIds = new Set<string>();
  /** The number of Events of the Run now, and the greatest attempt that anybody saw under way. */
  events = 0;
  mostAttempts = 0;
  readonly #world: World;
  readonly #receivers: readonly string[];
  #isOver = false;
  readonly #under = new Set<Promise<unknown>>();

  constructor(world: World) {
    this.#world = world;
    this.id = partId(world.name, paid);
    this.#receivers = Array.from({ length: 60 }, (_, at) => `hears-${world.name}-${String(at)}`);
  }

  #entry(at: number): HeldEntry {
    return { instance: `order-${String(at).padStart(6, "0")}`, revision: 1, wait: "Paid 1 ", name: paid, key: `key-${String(at)}`, vars: [["customer", at], ["orderId", at + 1], ["positions", at + 2]] };
  }
  async #signal(at: number, isPut: boolean): Promise<void> {
    const { vars: _vars, ...gone } = this.#entry(at);
    const from = this.#receivers[at % this.#receivers.length]!;
    for (const endMs = Date.now() + 180_000; Date.now() < endMs; await sleep(500)) {
      try {
        return await this.#world.client.workflow.getHandle(this.id).signal(entriesSignal, isPut ? { from, puts: [{ id: at, entry: this.#entry(at) }], removals: [] } : { from, puts: [], removals: [{ ...gone, revision: 2 }] });
      } catch { this.repeats += 1; }
    }
  }

  /** The part begins as the Activity of an instance begins it, but for its limits and the time of its Tasks. */
  async begin(taskS: number, runEvents: number): Promise<void> {
    await Promise.all(this.#receivers.map((workflowId) => this.#world.client.workflow.start("runTrialReceiver", { workflowId, taskQueue: `nobody-${this.#world.name}` })));
    const args: PartArgs = { limits: { most: 700, rest: 500, perSecond: 1_000, runEvents }, bit: -1, entries: [], children: null, nextId: 0, cleared: 0 };
    const { firstExecutionRunId } = await this.#world.client.workflow.start("runIntakePart", { workflowId: this.id, taskQueue: this.queue, args: [args], ...taskS === 10 ? {} : { workflowTaskTimeout: taskS * 1_000 } });
    this.firstRunId = firstExecutionRunId;
  }
  get queue(): string { return intakeQueue(this.#world.name); }

  /** Puts one entry every `1 / perSecond` s and takes back, half-way between two of them, the one of 100 before. */
  send(perSecond: number): void {
    const beganMs = Date.now();
    const first = this.sentMs.size;
    this.#isOver = false;
    const run = (what: Promise<unknown>): void => {
      const caught = what.finally(() => { this.#under.delete(caught); });
      this.#under.add(caught);
    };
    void (async () => {
      for (let at = 0; !this.#isOver; at += 1) {
        await sleep(beganMs + at * 1_000 / perSecond - Date.now());
        this.sentMs.set(first + at, Date.now());
        run(this.#signal(first + at, true));
        await sleep(beganMs + (at + 0.5) * 1_000 / perSecond - Date.now());
        if (first + at >= 100) run(this.#signal(first + at - 100, false));
      }
    })();
  }
  async stop(): Promise<void> { this.#isOver = true; await sleep(1_000); await Promise.allSettled(this.#under); }

  async look(): Promise<void> {
    const { raw: { workflowExecutionInfo: info, pendingWorkflowTask: task } } = await this.#world.client.workflow.getHandle(this.id).describe();
    if (info?.execution?.runId != null) this.runIds.add(info.execution.runId);
    this.events = Number(info?.historyLength ?? 0);
    this.mostAttempts = Math.max(this.mostAttempts, task?.attempt ?? 0);
  }

  /** How long each entry waited for its word, and how many have none. */
  async words(beforeMs = Infinity): Promise<{ readonly ms: readonly number[]; readonly wordless: number }> {
    const heard = new Map<number, number>();
    for (const id of this.#receivers) {
      for (const { eventTime, workflowExecutionSignaledEventAttributes: signaled } of (await this.#world.client.workflow.getHandle(id).fetchHistory()).events ?? []) {
        const data = signaled?.input?.payloads?.[0]?.data;
        if (data == null) continue;
        const atMs = Number(eventTime?.seconds ?? 0) * 1_000 + (eventTime?.nanos ?? 0) / 1e6;
        for (const put of JSON.parse(Buffer.from(data).toString("utf8")) as number[]) heard.set(put, Math.min(heard.get(put) ?? Infinity, atMs));
      }
    }
    return { ms: [...heard].flatMap(([put, atMs]) => { const sent = this.sentMs.get(put); return sent === undefined || sent >= beforeMs ? [] : [Math.max(0, atMs - sent)]; }), wordless: [...this.sentMs.keys()].filter((put) => !heard.has(put)).length };
  }
}
const { intakeQueue } = await load("handler-queue") as typeof import("../../src/handler-queue.ts");

const told = ({ run, event, ms, refused, late, notFetched, hidden, isOpen }: Gap) => ({ run: run + 1, event, seconds: rounded(ms / 1_000, 1), refused, late, notFetched, hidden, ...isOpen ? { stillOpen: true } : {} });

interface Arm { readonly name: string; readonly arm: string; readonly isBusy: boolean; readonly isSmall: boolean; readonly runEvents: number | null; readonly taskS: number; readonly perSecond: number; readonly changesWanted: number; readonly seconds: number; readonly rounds: number }

/** Fault A, one arm as the job sets it. */
async function change(): Promise<void> {
  const [arm, isBusy] = [setting("ARM", "a"), setting("BUSY", "") === "1"];
  const isShort = arm === "b" || arm === "c";
  await changeOf({ name: `A, arm ${arm}${isBusy ? ", busy Workers" : ""}`, arm, isBusy, isSmall: false, runEvents: isShort ? 1_000 : null, taskS: arm === "c" || arm === "d" ? 30 : 10,
    perSecond: Number(setting("PER_SECOND", "5")), changesWanted: isShort ? 40 : 10, seconds: 1_020, rounds: 8 });
}

async function changeOf({ name, arm, isBusy, isSmall, runEvents, taskS, perSecond, changesWanted, seconds, rounds }: Arm) {
  const result = isSmall ? reading : resultLine;
  const world = await World.open("part", "plain", 2, eighth, patient);
  let isOver = false;
  let isCrowded = isBusy;
  const beganMs = Date.now();
  try {
    const entries = new Entries(world);
    await entries.begin(taskS, runEvents ?? 0);
    entries.send(perSecond);
    const watching = (async () => { while (!isOver) { await entries.look().catch(() => undefined); await sleep(500); } })();
    const beside = world.load("b");
    let perMinute = 40;
    if (isBusy) {
      void paced(beside, () => perMinute, () => !isCrowded);
      // Up to 85 % of their share; the rate then stays.
      for (let round = 0; round < rounds; round += 1) {
        const from = await world.sample();
        await sleep(15_000);
        const use = useOf(from, await world.sample(), eighth).workersOfTheirSharePercent;
        const now = use.reduce((sum, each) => sum + each, 0) / use.length;
        reading(`${name}: getting busy`, { perMinute: rounded(perMinute, 0), workersPercent: use });
        if (now >= 80 && now <= 90) break;
        perMinute = Math.min(150, Math.max(10, perMinute * Math.min(1.6, Math.max(0.6, 1 + (85 - now) / 60))));
      }
    }
    const [from, refusedBefore] = [await world.sample(), await refusals()];
    const endMs = beganMs + seconds * 1_000;
    while (entries.runIds.size <= changesWanted && Date.now() < endMs && secondsLeft() > (isSmall ? 120 : 240)) await sleep(1_000);
    const use = useOf(from, await world.sample(), eighth);
    isCrowded = false;
    const counted = grown(refusedBefore, await refusals());
    const measuredMs = Date.now();

    let ended: { readonly events: number; readonly atMs: number; readonly home: string } | null = null;
    if (!isBusy) {
      // Far enough before its end that the Run does not change, and with it perhaps the Worker, before this one is gone.
      await until(130, async () => entries.events >= Math.min(0.85 * (runEvents ?? 4_096), (runEvents ?? 4_096) - 120));
      const home = await world.homeOf(entries.id);
      ended = { events: entries.events, atMs: Date.now(), home };
      await docker("rm", "--force", home);
      world.workers.names.splice(world.workers.names.indexOf(home), 1);
      reading(`${name}: ended`, `${home} at ${String(ended.events)} Events`);
      await until(120, async () => await world.homeOf(entries.id) !== home);
      await sleep(8_000);
    }
    await entries.stop();
    await sleep(15_000);
    let words = await entries.words();
    if (words.wordless > 0) { await sleep(45_000); words = await entries.words(); }
    isOver = true;
    await watching;

    const { runs, gaps } = await readNow(world, entries.id, entries.firstRunId);
    // What the ended Worker cost stands apart.
    const before = gaps.filter(({ fromMs }) => ended === null || fromMs < ended.atMs - 2_000);
    const whole = runs.filter(({ beganMs: began }) => ended === null || began < ended.atMs - 2_000);
    const changes = changesOf(whole, before, runEvents);
    if (ended !== null) {
      const { atMs, home } = ended;
      const by = runs.flatMap(({ tasks }) => tasks).filter(({ end, endMs }) => end === End.Completed && endMs !== null && endMs < atMs).at(-1)?.identity;
      if (by !== home) reading(`${name}: the part had left the Worker that was ended, so what follows tells of no rebuild:`, { ended: home, lastBy: by });
    }
    for (const each of changes) reading(`${name}: change`, { ...each, run: each.run + 1, standstillMs: undefined, standstillS: rounded(each.standstillMs / 1_000, 1) });
    const others = elsewhere(before, changes, whole, runEvents, 5_000);
    for (const gap of others) reading(`${name}: a standstill at no change of Run`, told(gap));
    const lengths = changes.map(({ standstillMs: ms }) => ms);
    const numbers = { entriesASecond: perSecond, taskS: [...new Set(runs.map((run) => run.taskS))], changes: changes.length, refusedChanges: changes.filter(({ refused }) => refused > 0).length,
      refusedInHistory: changes.reduce((sum, { refused }) => sum + refused, 0), refusedByServerLog: await refusedByLog(entries.id, beganMs).catch(kindOf), lostTasks: changes.reduce((sum, { lost }) => sum + lost, 0),
      attemptsWithoutEvents: changes.reduce((sum, { hidden }) => sum + hidden, 0), mostInARow: Math.max(0, ...changes.map(({ inARow }) => inARow)), mostAttemptsSeen: entries.mostAttempts,
      standstillsOf10S: lengths.filter((ms) => ms >= standstillMs).length, standstillS: { median: rounded((spread(lengths).medianMs ?? 0) / 1_000, 1), longest: rounded(Math.max(0, ...lengths) / 1_000, 1) },
      eventsAtTheEnd: spread(changes.map(({ events }) => events)), elsewhereOver5S: others.length, wordMs: spread(ended === null ? words.ms : (await entries.words(ended.atMs - 2_000)).ms), wordMsWithTheEndedWorker: ended === null ? null : spread(words.ms), entries: entries.sentMs.size, wordless: words.wordless, signalsSentAgain: entries.repeats,
      workersPercent: use.workersOfTheirSharePercent, machinePercent: use.machinePercent, besideAMinute: isBusy ? rounded(perMinute, 0) : 0, minutes: rounded((measuredMs - beganMs) / 60_000, 1) };
    result(`${name}:`, numbers);
    if (arm === "a") result(`HYPOTHESIS A${isBusy ? ", busy Workers" : ""}:`, hypothesisWord(changes));
    if (arm === "b") result(`CURE A${isBusy ? ", busy Workers" : ""}:`, cureWord(changes, words.wordless));
    if (arm === "c" || arm === "d") result(`ARM ${arm}, judged like the cure:`, arm === "c" ? cureWord(changes, words.wordless) : { lostTasks: numbers.lostTasks, longestS: numbers.standstillS.longest, standstillsOf10S: numbers.standstillsOf10S });
    let rebuilt: Gap | null = null;
    if (ended !== null) {
      const after = gaps.filter(({ fromMs, ms }) => fromMs + ms > ended.atMs && fromMs < ended.atMs + 60_000);
      const longest = after.reduce<Gap | null>((most, gap) => most === null || gap.ms > most.ms ? gap : most, null);
      rebuilt = longest;
      result(`${name}, its Worker ended:`, { eventsToRebuild: ended.events, ...longest === null ? { standstill: "not ended within two minutes" } : told(longest) });
    }
    reading(`${name}: Temporal refused or dropped`, counted);
    const others_ = { begun: beside.book.journeys.length, finished: beside.book.journeys.filter(({ finishedMs }) => finishedMs !== null).length, lost: beside.book.journeys.filter(({ lostMs }) => lostMs !== null).length };
    reading(`${name}: instances beside it`, others_);
    return { numbers, beside: others_, rebuiltMs: (rebuilt as Gap | null)?.ms ?? null, heard: words.ms.length };
  } finally {
    [isOver, isCrowded] = [true, false];
    await world.close();
  }
}

/** Fault B as the job sets it. */
async function silent(): Promise<void> {
  const asks = Number(setting("ASKS", "150"));
  await silentOf({ asks, arms: setting("ARMS", "without,with").split(","), isSmall: false, isSlowly: asks > 150, seconds: leastMessages + 10 });
}

/** The same rate, one instance a second, without and with the silent instance. */
async function silentOf({ asks, arms, isSmall, isSlowly, seconds }: { readonly asks: number; readonly arms: readonly string[]; readonly isSmall: boolean; readonly isSlowly: boolean; readonly seconds: number }) {
  const perMinute = 60;
  const result = isSmall ? reading : resultLine;
  const rows: { readonly messages: readonly number[]; readonly refusedAMinute: number; readonly answered: number; readonly partRuns: number; readonly workersPercent: readonly number[] }[] = [];
  for (const arm of arms) {
    const name = `${isSmall ? "SMALL ROUND, NOT A RESULT: " : ""}B, ${String(asks)} commands, ${arm} the new cure`;
    await within(name, 2 * seconds + 90 + asks / 10, async () => {
      const world = await World.open("silent", kind, 4, eighth, { ...patient, isCured: true, sharesAsks: arm === "with" });
      let isOver = false;
      try {
        const current = world.load("q");
        void steadily(current, perMinute, () => isOver);
        await sleep(30_000);
        const calmFrom = Date.now();
        const before = await measured(`${name}, before`, world, current, seconds);
        const calmTo = Date.now();
        const calm = spread(messageTimes(current.book, calmFrom, calmTo));
        await silentOne(world, () => isOver);
        let answered = 0;
        for (let at = 0; at < asks; at += 1) {
          void world.send(publicationOf(`asks-${String(at)}`, paid, "nobody")).then(() => { answered += 1; }, () => undefined);
          if (isSlowly) await sleep(100);
        }
        await sleep(20_000);
        const from = Date.now();
        const during = await measured(`${name}, with it`, world, current, seconds);
        const to = Date.now();
        const troubled = spread(messageTimes(current.book, from, to));
        const silentAnswers = answered;

        const part = world.client.workflow.getHandle(partId(world.name, paid));
        const { runs: partRuns, gaps: partGaps } = await readNow(world, part.workflowId, (await part.describe()).raw.workflowExecutionInfo?.firstRunId ?? "");
        const lostIn = (begin: number, end: number): number => partGaps.filter(({ fromMs, ms }) => fromMs + ms > begin && fromMs < end).reduce((sum, { late, hidden }) => sum + late + hidden, 0);
        const [lostBefore, lostWith] = [lostIn(calmFrom, calmTo), lostIn(from, to)];
        const [was, now] = [calm.p95Ms ?? 0, troubled.p95Ms ?? Infinity];
        const why = [...(now > limitMs ? [`95th percentile ${String(now)} ms`] : []), ...(now > was * 1.2 && now > was + 500 ? [`from ${String(was)} to ${String(now)} ms`] : []),
          ...(during.window.lost > 0 ? [`${String(during.window.lost)} lost`] : []), ...(foundNobody(current) > 0 ? [`${String(foundNobody(current))} Messages found nobody`] : [])];
        const nothing = [...(Math.min(calm.n, troubled.n) < 0.9 * leastMessages ? ["too few Messages"] : []), ...(silentAnswers > 0 ? ["it was not silent"] : []), ...(lostBefore + lostWith > 0 ? ["the part lost a Task itself"] : [])];
        rows.push({ messages: [calm.n, troubled.n], refusedAMinute: refusedOf(during.refused, "QueryWorkflow") / seconds * 60, answered: silentAnswers, partRuns: partRuns.length, workersPercent: during.use.workersOfTheirSharePercent });
        result(`${name}:`, { word: nothing.length > 0 ? "SAYS NOTHING" : why.length > 0 ? "REFUTED" : "NOT REFUTED", why: [...nothing, ...why], messagesBefore: calm, messagesWith: troubled,
          refusedQuestionsAMinute: rounded(refusedOf(during.refused, "QueryWorkflow") / seconds * 60, 0), finishedAMinute: [before.window.finishedPerMinute, during.window.finishedPerMinute],
          workersPercent: [before.use, during.use].map(({ workersOfTheirSharePercent: each }) => rounded(each.reduce((sum, value) => sum + value, 0) / each.length, 0)), machinePercent: during.use.machinePercent,
          changesOfThePart: partRuns.length - 1, commandsOpen: asks - silentAnswers });
      } finally {
        isOver = true;
        await world.close();
      }
    });
  }
  return rows;
}

const faults: string[] = [];
/**
 * A fact about the arrangement or the counting, without which no number of a long job means anything: only these hold the long jobs back.
 * `isRight` is asked of a number that was read; one that is missing is never right.
 */
function fact(what: string, value: number | null | undefined, isRight: (value: number) => boolean = (number) => number > 0): void {
  const right = typeof value === "number" && Number.isFinite(value) && isRight(value);
  if (!right) faults.push(`${what}: ${String(value)}`);
  reading(`FIRST FACT ${what}:`, `${String(value)} ${right ? "as it must be" : "WRONG"}`);
}
/** What was expected or is being looked for. It holds nothing back. */
const seen = (what: string, value: unknown, expected?: string): void => { reading(`FIRST ${what}:`, `${typeof value === "string" ? value : JSON.stringify(value)}${expected === undefined ? "" : ` (expected, holds nothing back: ${expected})`}`); };

/** Many short Runs under many Signals: changes that are refused, and a Task time that lives on. */
async function firstChanges(): Promise<void> {
  const world = await World.open("first", "plain", 2, 0.5, patient);
  const beganMs = Date.now();
  try {
    const entries = new Entries(world);
    await entries.begin(30, 150);
    entries.send(15);
    await sleep(70_000);
    // Whether a Signal comes during a Task that ends a Run is chance, so more of them until one did.
    const refusedIn = (gaps: readonly Gap[]): number => gaps.reduce((sum, { refused, hidden }) => sum + refused + hidden, 0);
    await until(90, async () => refusedIn((await readNow(world, entries.id, entries.firstRunId)).gaps) > 0);
    await entries.stop();
    await sleep(10_000);
    let words = await entries.words();
    await until(50, async () => (words = await entries.words()).wordless === 0);
    const { runs, gaps } = await readNow(world, entries.id, entries.firstRunId);
    const changes = changesOf(runs, gaps, 150);
    fact("changes of Run", changes.length);
    fact("refused completions in Event History", refusedIn(gaps));
    fact("refused completions in the server's log", await refusedByLog(entries.id, beganMs));
    fact("shortest Task time of a Run, s", Math.min(...runs.map(({ taskS }) => taskS)), (value) => value === 30);
    const byServer = await Promise.all(runs.slice(0, -1).map(async ({ runId }) => (await world.client.workflow.getHandle(entries.id, runId).describe()).historyLength));
    fact("ended Runs whose Events the server counts differently", runs.slice(0, -1).filter(({ events }, at) => events !== byServer[at]).length, (value) => value === 0);
    fact("words heard", words.ms.length);
    seen("entries without a word a minute after the last", words.wordless, "0");
    seen("Events of a Run that ends at 150", spread(changes.map(({ events }) => events)), "the soonest soon after 150, without an upper limit");
    seen("each change, its Events, refused completions and seconds without a completed Task", changes.map(({ events, refused, hidden, standstillMs: ms }) => [events, refused + hidden, rounded(ms / 1_000, 1)]));
    seen("Signals sent again", entries.repeats);
  } finally {
    await world.close();
  }
}

/**
 * Holds the Worker of the part still until Event History shows a Task that was lost there, and lets it go on until the part completed one
 * again. Where another Worker had the part by then, it is let go and looked for anew. `null` if that never came about.
 */
async function held(world: World, entries: Entries): Promise<{ readonly fromMs: number; readonly stood: Gap | null; readonly after: Gap | null } | null> {
  const isLost = (end: End): boolean => end === End.Late || end === End.NotFetched;
  for (let attempt = 1; attempt <= 5; attempt += 1) {
    const home = await world.homeOf(entries.id);
    if (!world.workers.names.includes(home)) { await sleep(2_000); continue; }
    await world.workers.pauseOne(home, true);
    const fromMs = Date.now();
    let [lostMs, stood] = [null as number | null, null as Gap | null];
    try {
      await until(45, async () => {
        const { runs, gaps } = await readNow(world, entries.id, entries.firstRunId);
        // What the Worker had sent before may arrive behind the beginning of the hold.
        const since = runs.flatMap(({ tasks }) => tasks).filter(({ endMs }) => endMs !== null && endMs > fromMs + 1_000);
        lostMs = since.find(({ end }) => isLost(end))?.endMs ?? null;
        if (lostMs !== null) stood = gaps.find(({ isOpen }) => isOpen) ?? null;
        return since.length > 0;
      });
    } finally {
      await world.workers.pauseOne(home, false);
    }
    reading("FIRST a Worker held still:", { attempt, home, seconds: rounded((Date.now() - fromMs) / 1_000, 1), aTaskWasLostThere: lostMs !== null });
    if (lostMs === null) { await sleep(3_000); continue; }
    const beyondMs: number = lostMs;
    let after: Gap | null = null;
    await until(150, async () => {
      const { gaps } = await readNow(world, entries.id, entries.firstRunId);
      after = gaps.find((gap) => !gap.isOpen && gap.fromMs <= fromMs + 1_000 && gap.fromMs + gap.ms > beyondMs) ?? null;
      return after !== null;
    });
    return { fromMs, stood, after };
  }
  return null;
}

/** A Worker that is held still, which must show as a lost Task, and then the part as in the arms. */
async function firstLate(): Promise<void> {
  const world = await World.open("first", "plain", 2, eighth, patient);
  try {
    const entries = new Entries(world);
    await entries.begin(10, 0);
    entries.send(5);
    await until(60, async () => { await entries.look(); return entries.events >= 300; });
    const hold = await held(world, entries);
    fact("lost Tasks in the time between two completed ones that the hold lies in", hold?.after == null ? null : hold.after.late + hold.after.notFetched);
    fact("the same standstill while it lasted, ms so far", hold?.stood?.ms);
    if (hold?.after != null) seen("the hold as it is counted", told(hold.after), "10 s and more");
    await sleep(15_000);
    const eventsNow = async (): Promise<number> => (await runsOf(world, entries.id, entries.firstRunId)).reduce((sum, { events }) => sum + events, 0);
    const [from, before] = [await world.sample(), await eventsNow()];
    await sleep(45_000);
    const [to, after] = [await world.sample(), await eventsNow()];
    const use = useOf(from, to, eighth).workersOfTheirSharePercent;
    fact("percent of its share that the part's Worker used", Math.max(...use));
    const rate = Math.max(...use) < 80 ? 5 : 2.5;
    output("rate", String(rate));
    resultLine("FIRST, entries a second for the arms of A:", String(rate));
    seen("Events of the part a second, all its Runs together", rounded((after - before) / ((to.atMs - from.atMs) / 1_000), 1), "about 56, as in the third run");
    await entries.stop();
    await sleep(5_000);
    const { gaps } = await readNow(world, entries.id, entries.firstRunId);
    seen("median time between two Tasks, ms", spread(gaps.map(({ ms }) => ms)).medianMs, "under 2,000");
  } finally {
    await world.close();
  }
}

/** Questions that are shared, and commands that pause at a silent instance. */
async function firstSilent(): Promise<void> {
  const world = await World.open("first", kind, 2, 0.25, { ...patient, isCured: true, sharesAsks: true });
  let isOver = false;
  try {
    const current = world.load("q");
    void steadily(current, 60, () => isOver);
    await sleep(15_000);
    await silentOne(world, () => isOver);
    await sleep(1_500);
    const before = await refusals();
    let answered = 0;
    const ids = Array.from({ length: 60 }, (_, at) => `asks-${String(at)}`);
    for (const id of ids) void world.send(publicationOf(id, paid, "nobody")).then(() => { answered += 1; }, () => undefined);
    await sleep(35_000);
    reading("FIRST refused questions in 35 s:", String(refusedOf(grown(before, await refusals()), "QueryWorkflow")));
    let met = 0;
    for (const id of ids) {
      const events = (await world.client.workflow.getHandle(`intake-command:${world.name}:${id}`).fetchHistory()).events ?? [];
      for (const { activityTaskCompletedEventAttributes: done } of events) {
        const data = done?.result?.payloads?.[0]?.data;
        if (data != null) met += (JSON.parse(Buffer.from(data).toString("utf8")) as { readonly effort?: { readonly metSilent: number } } | null)?.effort?.metSilent ?? 0;
      }
    }
    fact("commands that the silent instance answered, of 60", answered, (value) => value === 0);
    fact("times that a command paused at once", met);
    fact("Messages of the others", current.book.efforts.length);
    fact("questions of theirs in the new form", Math.max(0, ...current.book.efforts.map(({ outcome: { effort } }) => effort.beside)));
    seen("Messages of the others that found nobody", foundNobody(current), "0");
  } finally {
    isOver = true;
    await world.close();
  }
}

async function first(): Promise<void> {
  for (const [name, run] of [["changes of Run", firstChanges], ["a late Task", firstLate], ["a silent instance", firstSilent]] as const) {
    await run().catch((error: unknown) => { faults.push(`${name}: FAILED ${kindOf(error)}`); });
  }
  whole("whole_counting", "THE COUNTING");
}

function whole(name: string, what: string): void {
  resultLine(`${what}:`, faults.length === 0 ? "WHOLE" : `NOT WHOLE, WHAT WAITS FOR IT DOES NOT RUN: ${JSON.stringify(faults)}`);
  output(name, String(faults.length === 0));
}

/** One short part with its Worker ended, and one that waits for Temporal's suggestion beside other instances: all that the arms of A do, once. */
async function smallChanges(): Promise<void> {
  const shared = { isSmall: true, taskS: 10, perSecond: 5 };
  const free = await changeOf({ ...shared, name: "SMALL ROUND, NOT A RESULT: A, short Runs", arm: "b", isBusy: false, runEvents: 300, changesWanted: 3, seconds: 60, rounds: 0 });
  seen("A, short Runs: changes", free.numbers.changes, "3");
  fact("A, short Runs: words heard", free.heard);
  fact("A, short Runs: Task time, s", free.numbers.taskS.length === 1 ? free.numbers.taskS[0] : null, (value) => value === 10);
  seen("A, short Runs: entries without a word", free.numbers.wordless, "0");
  seen("A, short Runs: ms from Task to Task across the ended Worker", free.rebuiltMs, "10,000 to 90,000");
  fact("A, short Runs: percent of its share that a Worker used", Math.max(...free.numbers.workersPercent));
  const busy = await changeOf({ ...shared, name: "SMALL ROUND, NOT A RESULT: A, long Run, busy Workers", arm: "a", isBusy: true, runEvents: null, changesWanted: 1, seconds: 260, rounds: 2 });
  seen("A, long Run: changes", busy.numbers.changes, "1");
  seen("A, long Run: Events at the end", busy.numbers.eventsAtTheEnd.medianMs, "4,096 and more");
  fact("A, long Run: words heard", busy.heard);
  seen("A, long Run: entries without a word", busy.numbers.wordless, "0; the fault itself may leave some");
  fact("A, long Run: instances beside it that finished", busy.beside.finished);
  seen("A, long Run: instances beside it that were lost", busy.beside.lost, "0");
}

/** Both arms of B, the second one with commands that come one after the other. */
async function smallSilent(): Promise<void> {
  for (const arm of ["without", "with"]) {
    const [row] = await silentOf({ asks: 30, arms: [arm], isSmall: true, isSlowly: arm === "with", seconds: 30 });
    fact(`B, ${arm}: Messages before the silent instance came`, row?.messages[0]);
    seen(`B, ${arm}: Messages with it`, row?.messages[1], "about 30; the fault itself may leave few");
    fact(`B, ${arm}: commands that the silent instance answered`, row?.answered, (value) => value === 0);
    seen(`B, ${arm}: refused questions a minute`, row?.refusedAMinute, arm === "with" ? "few" : "many");
    fact(`B, ${arm}: Runs of the part`, row?.partRuns);
    fact(`B, ${arm}: percent of its share that a Worker used`, row === undefined ? null : Math.max(...row.workersPercent));
  }
}

async function small(): Promise<void> {
  const which = setting("SMALL", "a");
  await (which === "a" ? smallChanges() : smallSilent()).catch((error: unknown) => { faults.push(`FAILED ${kindOf(error)}`); });
  whole(`whole_${which}`, `SMALL ROUND OF ${which.toUpperCase()}`);
}

const modes: Readonly<Record<string, () => Promise<void>>> = { first, small, change, silent };
const chosen = modes[mode];
if (chosen === undefined) throw new Error(`no such mode: ${mode}`);
await prepared().then(chosen).catch((error: unknown) => { resultLine(`${mode} ${setting("ARM", "")}: FAILED`, error instanceof Error ? `${error.message} ${String(error.cause ?? "")}`.replaceAll("\n", " ").slice(0, 900) : String(error)); process.exitCode = 1; });
process.exit();
