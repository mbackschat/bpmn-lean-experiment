/**
 * The second trial of the intake's probe: what one name and the repeats cost, and growth, overload and one silent instance as a service sees
 * them. Questions, limits and stop values stand in INTAKE-2-LIMITS.md; those that decide are code in `intake-judgement.ts`.
 */
import { finishedInOrder, backLimitMs, growthVerdict, leastMessages, limitMs, machineLimit, messageTimes, steps, whyNotHeld, type Climb } from "./intake-judgement.ts";
import { World, counts, kind, mean, measured, mostOf, output, reading, rounded, secondsLeft, setting, share, within, type Measured, type Setup } from "./intake-world.ts";
import { Load, kindOf, paced, sleep, steadily } from "./throughput-load.ts";
import { paid, publicationOf, type Kind } from "./throughput-model.ts";
import { namespace, useOf, type Use } from "./throughput-parts.ts";
import { spread, windowOf, type Window } from "./throughput-statistics.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { entriesSignal, partId } = await load("intake") as typeof import("../../src/intake.ts");

const patient: Setup = { people: "patient" };
const perInstance = (of: Kind): number => of === "message" ? 2 : of === "plain" ? 0 : 1;
const sum = (values: readonly number[]): number => values.reduce((all, value) => all + value, 0);
export const refusedOf = (refused: Readonly<Record<string, number>>, operation: string): number =>
  sum(Object.entries(refused).filter(([name]) => name.includes("resource_exhausted") && name.includes(operation)).map(([, count]) => count));

/** Shorter times let `intake-first.ts` try the code itself. */
interface Times { readonly settleMs: number; readonly seconds: number }

export interface Told { readonly window: Window; readonly use: Use; readonly times: readonly number[]; readonly why: readonly string[] }

/** One step of a climb: `perMinute` starts for so long that it has enough Messages, cut short once too many of them are late. */
export async function step(name: string, world: World, current: Load, perMinute: number, part: number, times_?: Times): Promise<Told> {
  await sleep(times_?.settleMs ?? 30_000);
  const each = Math.max(1, perInstance(world.kind));
  const seconds = times_?.seconds ?? Math.max(150, leastMessages / (perMinute * each) * 60);
  const expected = perMinute * each * seconds / 60;
  const from = await world.sample();
  const isLate = (): boolean => world.kind !== "plain" && messageTimes(current.book, from.atMs, Date.now()).filter((ms) => ms > limitMs).length > 0.05 * expected;
  while (Date.now() < from.atMs + seconds * 1_000 && !isLate()) await sleep(1_000);
  const to = await world.sample();
  const window = windowOf(current.book, from.atMs, to.atMs);
  const use = useOf(from, to, part);
  const times = messageTimes(current.book, from.atMs, to.atMs);
  const why = world.kind === "plain" ? window.whyNot : whyNotHeld(window, times, expected);
  const share2s = times.length === 0 ? null : rounded(times.filter((ms) => ms <= 2_000).length / times.length);
  reading(`${name}: ${why.length === 0 ? "HELD" : "NOT HELD"}`, { aMinute: rounded(perMinute, 1), seconds: Math.round((to.atMs - from.atMs) / 1_000), messages: spread(times), partWithin2s: share2s, wouldHold2s: why.length === 0 && (share2s ?? 1) >= 0.95, why,
    finishedPerMinute: window.finishedPerMinute, underWay: window.underWay, start: window.times["start"], completion: window.times["completion"],
    workersPercent: use.workersOfTheirSharePercent, machinePercent: use.machinePercent, others: use.parts.filter((each_) => !each_.name.startsWith("worker-")).map(({ name: who, processors }) => `${who} ${String(processors)}`), troubles: window.troubles });
  return { window, use, times, why };
}

/** The rate at which one Worker of `part` would be full, from its price for one instance at a low rate. */
export async function unit(name: string, of: Kind, part: number, setup: Setup = {}, { settleMs, seconds }: Times = { settleMs: 20_000, seconds: 100 }): Promise<number> {
  const perMinute = of === "plain" ? 60 : 30;
  const world = await World.open("unit", of, 1, part, { ...patient, ...setup, names: 1 });
  let isOver = false;
  try {
    const current = world.load("u");
    void steadily(current, perMinute, () => isOver);
    await sleep(settleMs);
    const from = await world.sample();
    await sleep(seconds * 1_000);
    const to = await world.sample();
    const use = useOf(from, to, part);
    const price = sum(use.workerSeconds) / (perMinute * (to.atMs - from.atMs) / 60_000);
    const found = part * 60 / price;
    reading(`${name}: U of one Worker of ${String(part)}, ${of}`, { aMinute: rounded(found, 1), workerSecondsForOne: rounded(price, 4), held: windowOf(current.book, from.atMs, to.atMs).held, machinePercent: use.machinePercent });
    return found;
  } finally {
    isOver = true;
    await world.close();
  }
}

/** What `service` still has to do behind its climbs. */
const afterClimbsS = 450;
export interface Climbed extends Climb { readonly isCut: boolean; readonly lowestNotHeld: number | null; readonly perMinute: number }

/** The highest step that `count` Workers hold: from 0.7 up in the same population, or down in a new one each time, since a step not held leaves work behind. */
export async function climb(name: string, of: Kind, count: number, part: number, one: number, reserveS: number, setup: Setup = {}, times?: Times, told_: Told[] = []): Promise<Climbed> {
  const machine = new Map<number, number>();
  let [held, lowestNotHeld]: [number, number | null] = [0, null];
  let at = steps.indexOf(0.7);
  let isCut = false;
  const needS = (): number => (times === undefined ? 90 + Math.max(150, leastMessages / (steps[at]! * one * count * perInstance(of)) * 60) : 40 + times.seconds) + reserveS;
  for (let goes = true; goes;) {
    if (secondsLeft() < needS()) { isCut = true; break; }
    const world = await World.open("step", of, count, part, { ...patient, ...setup });
    let isOver = false;
    try {
      const current = world.load("s");
      let perMinute = 0;
      const begin = (): void => { perMinute = steps[at]! * one * count; };
      begin();
      void paced(current, () => perMinute, () => isOver);
      for (;;) {
        const now = steps[at]!;
        const one_ = await step(`${name}, ${String(count)} worker(s), step ${String(now)}`, world, current, perMinute, part, times);
        told_.push(one_);
        const { why, use } = one_;
        machine.set(now, use.machinePercent);
        if (why.length === 0) {
          held = now;
          // Down from above it stands at once; up it goes on until a step is not held.
          if (lowestNotHeld !== null || at === steps.length - 1) { goes = false; break; }
          at += 1;
          if (secondsLeft() < needS()) { [isCut, goes] = [true, false]; break; }
          begin();
          continue;
        }
        lowestNotHeld = now;
        if (held > 0 || at === 0) goes = false; else at -= 1;
        break;
      }
    } finally {
      isOver = true;
      await world.close();
    }
  }
  const told = { workers: count, held, isCut, lowestNotHeld, perMinute: rounded(held * one * count, 1), machinePercent: machine.get(lowestNotHeld ?? held) ?? 0 };
  reading(`${name}: HIGHEST STEP HELD with ${String(count)} worker(s):`, told);
  return told;
}

/** Section 4. The order of the Workers is ORDER, its least and its greatest number are compared. */
async function service(): Promise<void> {
  const name = `service ${kind}`;
  let [before, plain]: [number | null, number | null] = [null, null];
  const found: Climbed[] = [];
  await within(`${name}: U before`, 180, async () => { before = await unit(`${name}, before`, kind, share); });
  await within(`${name}: U plain`, 180, async () => { plain = await unit(`${name}, plain`, "plain", share); });
  const one = before as number | null;
  if (one === null) return;
  for (const [at, count] of counts.entries()) await within(`${name}: ${String(count)} worker(s)`, 400, async () => { found.push(await climb(name, kind, count, share, one, afterClimbsS + 500 * (counts.length - 1 - at))); });
  const [few, many] = [Math.min(...counts), Math.max(...counts)].map((count) => found.find(({ workers }) => workers === count));
  let after: number | null = null;
  await within(`${name}: U after`, 180, async () => { after = await unit(`${name}, after`, kind, share); });
  let isPlainHeld: boolean | null = null;
  const [onePlain, lowest] = [plain as number | null, many?.lowestNotHeld ?? null];
  if (onePlain !== null && many !== undefined && lowest !== null) {
    await within(`${name}: plain comparison`, 250, async () => {
      const world = await World.open("plain", "plain", many.workers, share, patient);
      let isOver = false;
      try {
        const current = world.load("p");
        void steadily(current, lowest * onePlain * many.workers, () => isOver);
        isPlainHeld = (await step(`${name}, plain comparison, ${String(many.workers)} worker(s), step ${String(lowest)}`, world, current, lowest * onePlain * many.workers, share)).why.length === 0;
      } finally {
        isOver = true;
        await world.close();
      }
    });
  }
  const word = setting("OUTPUT_NAME", "");
  if (few === undefined || many === undefined || few.isCut || many.isCut) {
    output(word, "SAYS NOTHING");
    reading(`SERVICE ${kind}:`, { verdict: "SAYS NOTHING", why: ["a climb is missing or was cut short for time"], found });
    return;
  }
  const judged = growthVerdict(few, many, { before: one, after }, isPlainHeld);
  output(word, judged.verdict);
  reading(`SERVICE ${kind} from ${String(few.workers)} to ${String(many.workers)} workers of ${String(share)}:`, { ...judged, u: { before: rounded(one, 1), after: after === null ? null : rounded(after, 1) },
    held: [few, many].map(({ workers, held, perMinute }) => ({ workers, step: held, aMinute: perMinute })), plainHeldAtTheStepNotHeld: isPlainHeld });
}

/** One row for the tables that compare kinds of phases. */
function rowOf(what: string, { window, use, refused }: Measured) {
  const finished = Math.max(1, window.finishedPerMinute * window.minutes);
  return { what, finishedPerMinute: window.finishedPerMinute, workerMsForOne: Math.round(sum(use.workerSeconds) / finished * 1_000), refusedQueriesForOne: rounded(refusedOf(refused, "QueryWorkflow") / finished, 1),
    refusedSignalsForOne: rounded(refusedOf(refused, "SignalWorkflowExecution") / finished, 2), messageKeyP95Ms: window.times["message by key"]?.p95Ms ?? null, held: window.held, machinePercent: use.machinePercent, workersPercent: use.workersOfTheirSharePercent };
}
/** The mean of each kind, and the words of section 3 for what one kind has more than another. */
function compared(rows: readonly ReturnType<typeof rowOf>[], pairs: readonly (readonly [more: string, less: string])[]): readonly string[] {
  const of = (what: string): number | null => mean(rows.filter((row) => row.what === what).map(({ finishedPerMinute }) => finishedPerMinute));
  reading("ROWS", rows);
  return pairs.map(([more, less]) => {
    const [high, low] = [of(more), of(less)];
    const percent = high === null || low === null || low === 0 ? null : rounded((high / low - 1) * 100, 1);
    const word = percent === null ? "DID NOT RUN" : percent >= 20 ? "AN EFFECT" : percent >= 10 ? "NOT SHOWN" : percent > -10 ? "no difference seen" : percent > -20 ? "NOT SHOWN, the other way" : "AN EFFECT THE OTHER WAY";
    reading(`EFFECT of ${more} over ${less}:`, { [more]: high, [less]: low, percent, word });
    return word;
  });
}

/** Section 3: the same crowd for each of four Workers, with one name or 64, without or with the cure. */
async function separate(): Promise<void> {
  const kinds: Readonly<Record<string, Setup>> = {
    "1 name": { names: 1, isCured: false }, "1 name with cure": { names: 1, isCured: true }, "64 names": { names: 64, isCured: false }, "64 names with cure": { names: 64, isCured: true },
    "1 name, people as before": { names: 1, isCured: false, people: "usual" } };
  const all = Object.keys(kinds);
  const order = setting("MIRRORED", "") === "" ? [0, 1, 2, 3, 4, 4, 3, 2, 1, 0] : [2, 0, 4, 3, 1, 1, 3, 4, 0, 2];
  const rows: ReturnType<typeof rowOf>[] = [];
  for (const [place, at] of order.entries()) {
    const what = all[at]!;
    await within(`separate ${String(place + 1)}, ${what}`, 215, async () => { rows.push(rowOf(what, await mostOf(`separate ${String(place + 1)}, ${what}`, kind, 4, share, 50, 90, { ...patient, crowd: 40, ...kinds[what]! }))); });
  }
  // The two words that decide (section 3) come first.
  const words = compared(rows, [["64 names with cure", "64 names"], ["64 names with cure", "1 name with cure"], ["1 name with cure", "1 name"], ["64 names", "1 name"], ["1 name", "1 name, people as before"]]);
  output(setting("OUTPUT_NAME", ""), words.slice(0, 2).join("; "));
}

/** Section 7 of the design: parts, keys and commands in two processes of their own, the same half processor in all. */
async function own(): Promise<void> {
  const [instances, parts] = [4, 2];
  const whole = 4 * share;
  let ofParts = 0.5;
  await within("own: how the work divides", 150, async () => {
    const world = await World.open("own", kind, instances + parts, share, { ...patient, isCured: true, ownWorkers: parts });
    let isOver = false;
    try {
      void steadily(world.load("d"), 40, () => isOver);
      await sleep(20_000);
      const from = await world.sample();
      await sleep(60_000);
      const { workerSeconds } = useOf(from, await world.sample(), share);
      ofParts = Math.min(0.75, Math.max(0.25, sum(workerSeconds.slice(instances)) / sum(workerSeconds)));
      reading("own: processor seconds of each Worker, the parts' ones last", { workerSeconds, shareOfTheParts: rounded(ofParts) });
    } finally {
      isOver = true;
      await world.close();
    }
  });
  const divided = Array.from({ length: instances + parts }, (_, at) => at < instances ? whole * (1 - ofParts) / instances : whole * ofParts / parts);
  const rows: ReturnType<typeof rowOf>[] = [];
  for (const [place, isOwn] of [false, true, true, false, true, false, false, true].entries()) {
    const what = isOwn ? "own Workers" : "one process";
    await within(`own ${String(place + 1)}, ${what}`, 215, async () => {
      const name = `own ${String(place + 1)}, ${what}`;
      // The same 160 instances either way; the crowd counts for each Worker.
      rows.push(rowOf(what, isOwn ? await mostOf(name, kind, instances + parts, divided, 50, 90, { ...patient, isCured: true, ownWorkers: parts, crowd: 160 / (instances + parts) })
        : await mostOf(name, kind, 4, share, 50, 90, { ...patient, isCured: true, crowd: 40 })));
    });
  }
  compared(rows, [["own Workers", "one process"]]);
}

/** Refused Signals: four halves, both kinds of Message, 240 a minute. */
async function signals(): Promise<void> {
  const kinds = [1, 64].flatMap((names) => [false, true].map((isCured) => ({ what: `${String(names)} name(s)${isCured ? " with cure" : ""}`, names, isCured })));
  const rows: ReturnType<typeof rowOf>[] = [];
  for (const [place, { what, names, isCured }] of [...kinds, ...kinds.toReversed()].entries()) {
    const name = `signals ${String(place + 1)}, ${what}`;
    await within(name, 260, async () => {
      const world = await World.open("signals", "message", 4, share, { ...patient, names, isCured });
      let isOver = false;
      try {
        const current = world.load("g");
        void steadily(current, 240, () => isOver);
        await sleep(45_000);
        const result = await measured(name, world, current, 110);
        rows.push(rowOf(what, result));
        reading(`${name}: ${result.window.held ? "HELD" : "DID NOT HOLD"}`, result.window.whyNot);
      } finally {
        isOver = true;
        await world.close();
      }
    });
  }
  const signalsOf = (names: number): number | null => mean(rows.filter(({ what }) => what.startsWith(`${String(names)} `)).map(({ refusedSignalsForOne }) => refusedSignalsForOne));
  compared(rows, [["64 name(s)", "1 name(s)"], ["1 name(s) with cure", "1 name(s)"]]);
  reading("REFUSED SIGNALS for one instance, by names:", { 1: signalsOf(1), 64: signalsOf(64), meaning: "if they vanish with 64 names, it is the lock of the one part" });
}

/** Section 7 of the limits: whether an eighth of a processor itself makes looks fail. */
async function shares(): Promise<void> {
  let one: number | null = null;
  await within("shares: U", 180, async () => { one = await unit("shares", kind, 0.125); });
  const found = one as number | null;
  if (found === null) return;
  const perMinute = 0.5 * 4 * found;
  const rows: object[] = [];
  for (const isCured of [false, true]) for (const [count, part] of [[4, 0.125], [2, 0.25], [1, 0.5]] as const) {
    const name = `shares ${String(count)} of ${String(part)}${isCured ? " with cure" : ""}`;
    await within(name, 220, async () => {
      const world = await World.open("shares", kind, count, part, { ...patient, isCured });
      let isOver = false;
      try {
        const current = world.load("h");
        void steadily(current, perMinute, () => isOver);
        await sleep(30_000);
        const before = current.book.efforts.length;
        const result = await measured(name, world, current, 120, part);
        const looks = Math.max(1, current.book.efforts.length - before);
        rows.push({ ...rowOf(name, result), looks, refusedOfAHundredLooks: rounded(refusedOf(result.refused, "QueryWorkflow") / looks * 100, 1) });
      } finally {
        isOver = true;
        await world.close();
      }
    });
  }
  reading("SHARES: an eighth itself makes looks fail if over 1 of 100 is refused with eighths and fewer with quarters:", rows);
}

/** What the senders and people got in a stretch of time, a minute. */
export function doneOf(load_: Load, fromMs: number, toMs: number) {
  const of = (each: (step_: string) => boolean): number => rounded(load_.book.answers.filter(({ step: step_, fromMs: sent, tookMs }) => each(step_) && sent + tookMs >= fromMs && sent + tookMs < toMs).length / ((toMs - fromMs) / 60_000), 1);
  return { starts: of((name) => name === "start"), tasks: of((name) => name === "completion"), messages: of((name) => name.startsWith("message")),
    instances: rounded(load_.book.journeys.filter(({ finishedMs }) => finishedMs !== null && finishedMs >= fromMs && finishedMs < toMs).length / ((toMs - fromMs) / 60_000), 1) };
}
const oldestMessageMs = (load_: Load): number => Math.max(0, ...[...load_.book.open.values()].filter(({ step: name }) => name.startsWith("message")).map(({ fromMs }) => Date.now() - fromMs));
const underWay = (load_: Load): number => load_.book.journeys.filter(({ finishedMs, lostMs }) => finishedMs === null && lostMs === null).length;
/** A Message of this load is sent only after its instance's wait was told, so none may hear that nobody waits. */
export const foundNobody = (load_: Load): number => load_.book.efforts.filter(({ outcome }) => outcome.kind === "noMatch").length;

interface Lasts { readonly beforeS: number; readonly overloadS: number; readonly judgedS: number; readonly backS: number; readonly finishS: number }

/** Section 5 once the highest rate is known. */
export async function overloaded(highest: Pick<Climbed, "held" | "perMinute">, { beforeS, overloadS, judgedS, backS, finishS }: Lasts = { beforeS: 120, overloadS: 180, judgedS: 120, backS: 540, finishS: 120 }) {
  const world = await World.open("overload", kind, 4, share, patient);
  let isOver = false;
  try {
    const current = world.load("o");
    const [full, normal, overloadMs] = [highest.perMinute, highest.perMinute / 2, overloadS * 1_000];
    const limit = backLimitMs(highest.held, overloadMs);
    let perMinute = normal;
    let oldest = 0;
    const watching = setInterval(() => { oldest = Math.max(oldest, oldestMessageMs(current)); }, 500);
    void paced(current, () => perMinute, () => isOver);
    await sleep(beforeS * 1_000);
    const before = underWay(current);
    reading("overload: before it", { aMinute: rounded(normal, 1), underWay: before, messages: spread(messageTimes(current.book, Date.now() - 60_000, Date.now())) });
    perMinute = 2 * full;
    await sleep(overloadMs - judgedS * 1_000);
    const [from, fromMs] = [await world.sample(), Date.now()];
    await sleep(judgedS * 1_000);
    const [to, endedMs] = [await world.sample(), Date.now()];
    perMinute = normal;
    const use = useOf(from, to, share);
    const done = doneOf(current, fromMs, endedMs);
    const calculated = rounded(finishedInOrder(2 * highest.held) / highest.held * full, 1);
    const fewer = [...(done.starts < 0.95 * full ? ["starts"] : []), ...(done.tasks < 0.95 * 2 * full ? ["tasks"] : []), ...(done.messages < 0.95 * full * perInstance(kind) ? ["Messages"] : []), ...(done.instances < 0.9 * calculated ? ["instances"] : [])];
    reading("overload: during its last two minutes", { aMinute: rounded(2 * full, 1), done, atTheHighestRate: { starts: full, tasks: 2 * full, messages: full * perInstance(kind), instances: full }, instancesCalculated: calculated, fewer,
      underWay: underWay(current), machinePercent: use.machinePercent, workersPercent: use.workersOfTheirSharePercent, messages: spread(messageTimes(current.book, fromMs, endedMs)) });
    let backMs: number | null = null;
    const until = Math.min(endedMs + backS * 1_000, Date.now() + (secondsLeft() - finishS - 30) * 1_000);
    while (backMs === null && Date.now() < until) {
      await sleep(2_000);
      const now = Date.now();
      if (now - endedMs < 60_000) continue;
      const { p95Ms } = spread(messageTimes(current.book, now - 60_000, now));
      if (p95Ms !== null && p95Ms <= limitMs && underWay(current) <= 1.5 * before + 2) backMs = now - 60_000 - endedMs;
    }
    reading("overload: afterwards", { backAfterS: backMs === null ? null : Math.round(backMs / 1_000), limitS: Math.round(limit / 1_000), underWay: underWay(current), lastMinute: spread(messageTimes(current.book, Date.now() - 60_000, Date.now())) });
    isOver = true;
    const drained = Date.now() + finishS * 1_000;
    // Only the starts are over; what was begun goes on.
    while (underWay(current) > 0 && Date.now() < drained) await sleep(1_000);
    clearInterval(watching);
    const left = underWay(current);
    const lost = current.book.journeys.filter(({ lostMs }) => lostMs !== null).length;
    const why = [...fewer.map((each) => `fewer ${each}`), ...(backMs === null ? ["not back"] : backMs > limit ? ["back too late"] : []), ...(oldest > overloadMs + limit ? [`a command was open for ${String(Math.round(oldest / 1_000))} s`] : []),
      ...(left > 0 ? [`${String(left)} instances did not finish`] : []), ...(lost > 0 ? [`${String(lost)} instances lost`] : []), ...(foundNobody(current) > 0 ? [`${String(foundNobody(current))} Messages found nobody`] : [])];
    reading("OVERLOAD:", { verdict: limit === 0 ? "SAYS NOTHING" : why.length > 0 ? use.machinePercent > machineLimit.overload && why.every((each) => each.startsWith("fewer")) ? "SAYS NOTHING" : "REFUTED" : "NOT REFUTED", why, highest: full, step: highest.held, backAfterS: backMs === null ? null : Math.round(backMs / 1_000),
      limitS: Math.round(limit / 1_000), oldestCommandS: Math.round(oldest / 1_000), begun: current.book.journeys.length, answeredMessages: current.book.efforts.filter(({ outcome }) => outcome.kind === "committed").length, left, lost, machinePercent: use.machinePercent });
    return { done, calculated, backMs, oldest, machinePercent: use.machinePercent, finished: current.book.journeys.length - left - lost, left, lost };
  } finally {
    isOver = true;
    await world.close();
  }
}

/** Section 5. */
async function overload(): Promise<void> {
  let one: number | null = null;
  await within("overload: U", 180, async () => { one = await unit("overload", kind, share); });
  const found = one as number | null;
  if (found === null) return;
  let top: Climbed | null = null;
  await within("overload: highest rate", 400, async () => { top = await climb("overload", kind, 4, share, found, 700); });
  const highest = top as Climbed | null;
  if (highest === null || highest.held === 0) { reading("OVERLOAD:", "DID NOT RUN, no step was held"); return; }
  await within("overload: itself", 600, async () => { await overloaded(highest); });
}

/** An instance that stands in the part of `paid`, may match every Message by that name without a key, and never answers: somebody takes its Workflow Tasks and does nothing. */
export async function silentOne(world: World, isOver: () => boolean): Promise<void> {
  const [id, queue] = [`silent-${world.name}`, `nobody-${world.name}`];
  await world.client.workflow.start("runTrialReceiver", { workflowId: id, taskQueue: queue, workflowTaskTimeout: "120s" });
  void (async () => {
    while (!isOver()) await world.client.withDeadline(Date.now() + 65_000, () => world.client.workflowService.pollWorkflowTaskQueue({ namespace, taskQueue: { name: queue, kind: 1 }, identity: "a Worker that hangs" })).catch(() => sleep(1_000));
  })();
  await world.client.workflow.getHandle(partId(world.name, paid)).signal(entriesSignal, { from: id, removals: [], puts: [{ id: 1, entry: { instance: id, life: 1, revision: 1, wait: "Waits 1 ", name: paid, key: "key-silent", vars: null } }] });
}

/** Section 6. */
async function silent(): Promise<void> {
  let one: number | null = null;
  await within("silent: U", 180, async () => { one = await unit("silent", kind, share); });
  const found = one as number | null;
  if (found === null) return;
  let top: Climbed | null = null;
  await within("silent: highest rate", 400, async () => { top = await climb("silent", kind, 4, share, found, 500); });
  const highest = top as Climbed | null;
  if (highest === null || highest.held === 0) { reading("ONE SILENT INSTANCE:", "DID NOT RUN, no step was held"); return; }
  const perMinute = highest.perMinute / 2;
  const seconds = Math.max(120, leastMessages / (perMinute * perInstance(kind)) * 60);
  for (const isCured of [true, false]) {
    const what = isCured ? "with cure" : "without cure";
    await within(`silent, ${what}`, Math.round(2 * seconds + 110), async () => {
      const world = await World.open("silent", kind, 4, share, { ...patient, isCured });
      let isOver = false;
      try {
        const current = world.load("q");
        void steadily(current, perMinute, () => isOver);
        await sleep(30_000);
        const before = await measured(`silent, ${what}, before`, world, current, seconds);
        const quiet = spread(messageTimes(current.book, Date.now() - seconds * 1_000, Date.now()));
        await silentOne(world, () => isOver);
        let answered = 0;
        for (let at = 0; at < 150; at += 1) void world.send(publicationOf(`asks-${String(at)}`, paid, "nobody")).then(() => { answered += 1; }, () => undefined);
        await sleep(20_000);
        const from = Date.now();
        const during = await measured(`silent, ${what}, with it`, world, current, seconds);
        const troubled = spread(messageTimes(current.book, from, Date.now()));
        const [calm, now] = [quiet.p95Ms ?? 0, troubled.p95Ms ?? Infinity];
        const why = [...(now > limitMs ? [`95th percentile ${String(now)} ms`] : []), ...(now > calm * 1.2 && now > calm + 500 ? [`from ${String(calm)} to ${String(now)} ms`] : []),
          ...(during.window.lost > 0 ? [`${String(during.window.lost)} lost`] : []), ...(foundNobody(current) > 0 ? [`${String(foundNobody(current))} Messages found nobody`] : [])];
        reading(`ONE SILENT INSTANCE, ${what}:`, { verdict: answered > 0 ? "SAYS NOTHING, it was not silent" : Math.min(quiet.n, troubled.n) < 0.9 * leastMessages ? "SAYS NOTHING, too few Messages" : why.length > 0 ? "REFUTED" : "NOT REFUTED", why, aMinute: rounded(perMinute, 1), stillOpen: 150 - answered,
          before: quiet, withIt: troubled, finishedBefore: before.window.finishedPerMinute, finishedWithIt: during.window.finishedPerMinute, refusedQueries: refusedOf(during.refused, "QueryWorkflow") });
      } catch (error) {
        reading(`silent, ${what}: FAILED`, kindOf(error));
      } finally {
        isOver = true;
        await world.close();
      }
    });
  }
}

export const services: Readonly<Record<string, () => Promise<void>>> = { separate, service, own, overload, silent, shares, signals };
