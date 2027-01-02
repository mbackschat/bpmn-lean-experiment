/**
 * Whether everybody gets through who is slow and healthy; the limits were written before, in `INTAKE-8-BUNDLE.md`.
 *   small      both with few Messages, the first with as many instances as the long one: more than one part holds.
 *   stands     300 Messages a minute, each to an instance of its own. The instances' Worker stands still for 20 s and has then three times what it needs.
 *   parts      300 Messages a minute for 64 names whose parts answer after three seconds.
 *   opens      how long it takes to begin all 1,024 first parts of a population, also where that broke off at part 600. It judges nothing. Never merged.
 */
import { WorkflowExecutionAlreadyStartedError } from "@temporalio/client";

import { each, fact, proves, resultLine, runs, until } from "./intake-entries.ts";
import { slowWord, standingIn, type Ending, type Stood } from "./slow-rows.ts";
import { World, mode, reading, rounded, within } from "./intake-world.ts";
import { sleep } from "./throughput-load.ts";
import { modelsOfIntake, paid, publicationOf } from "./throughput-model.ts";
import { prepared } from "./throughput-parts.ts";
import { spread } from "./throughput-statistics.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { commandWorkflowId, entriesSignal, partId, standingQuery } = await load("intake") as typeof import("../../src/intake.ts");
const { intakeQueue } = await load("handler-queue") as typeof import("../../src/handler-queue.ts");
const { acceptMessage } = await load("intake-client") as typeof import("../../src/intake-client.ts");
type CommandOutcome = import("../../src/intake.ts").CommandOutcome;
const cured = { people: "patient", isCured: true, sharesAsks: true, ownWorkers: 1 } as const;

/** Sends one Message after the other at a steady rate without waiting for what becomes of it, and knows when each was sent. */
function sendingOf(world: World, perMinute: number, messageOf: (at: number) => Parameters<typeof acceptMessage>[3]) {
  const sentMs: number[] = [];
  const under = new Set<Promise<unknown>>();
  return {
    sentMs,
    for: async (seconds: number): Promise<void> => {
      const count = Math.round(seconds * perMinute / 60);
      const beganMs = Date.now();
      for (let at = 1; at <= count; at += 1) {
        const message = messageOf(sentMs.length);
        sentMs.push(Date.now());
        // As whoever sends: again under the same identifier until Temporal has taken it.
        const one: Promise<unknown> = (async () => { for (;;) { try { await world.client.withDeadline(Date.now() + 10_000, () => acceptMessage(world.client, world.name, world.name, message, true)); return; } catch { await sleep(1_000); } } })().finally(() => { under.delete(one); });
        under.add(one);
        await sleep(Math.max(0, beganMs + at * 60_000 / perMinute - Date.now()));
      }
    },
    accepted: async (): Promise<void> => { await Promise.all(under); },
  };
}
const idOf = (at: number): string => `S-${String(at)}`;
/** How each command ended by Temporal's own record, `null` while it is open. */
const endingsOf = async (world: World, sentMs: readonly number[]): Promise<readonly Ending[]> => await each(sentMs, 16, async (sent, at) => {
  const handle = world.client.workflow.getHandle(commandWorkflowId(world.name, idOf(at)));
  const told = await handle.describe().catch(() => null);
  if (told === null || told.status.name === "RUNNING" || told.closeTime === undefined) return { sentMs: sent, endedMs: null, kind: null };
  const { kind, code } = await handle.result() as CommandOutcome;
  return { sentMs: sent, endedMs: told.closeTime.getTime(), kind: code ?? kind };
});
const kindsOf = (endings: readonly Ending[]): Readonly<Record<string, number>> => endings.reduce<Record<string, number>>((all, { kind }) => ({ ...all, [kind ?? "open"]: (all[kind ?? "open"] ?? 0) + 1 }), {});
const tookOf = (endings: readonly Ending[]) => spread(endings.flatMap(({ sentMs, endedMs }) => endedMs === null ? [] : [endedMs - sentMs]));
const cpuS = async (world: World, name: string): Promise<{ readonly atMs: number; readonly cpuS: number }> => { const { atMs, used } = await world.sample(); return { atMs, cpuS: used.get(name)?.cpuS ?? 0 }; };

interface Stand { readonly perMinute: number; readonly needS: number; readonly standsS: number; readonly goesOnS: number; readonly patienceS: number; /** At least so many wait, however few Messages are sent. */ readonly instances: number }
/** What a part holds at most before it divides (`INTAKE_MOST`). */
const partHolds = 700;
async function standOf({ perMinute, needS, standsS, goesOnS, patienceS, instances }: Stand) {
  const world = await World.open("stands", "plain", 2, 1, cured);
  try {
    const count = Math.max(instances, Math.ceil((20 + needS + 10 + standsS + goesOnS) * perMinute / 60) + 5);
    const waits = await world.deploy("waits", await modelsOfIntake.waits());
    await each(Array.from({ length: count }, (_, at) => idOf(at)), 8, async (id) => await world.start(waits, id));
    const standing = async (): Promise<Stood> => await standingIn(async (id) => await world.client.workflow.getHandle(id).query(standingQuery), partId(world.name, paid));
    let stood: unknown = "nobody was asked";
    // So many wait for one name that its part divides, which is over before the first Message is sent.
    const isReady = async (): Promise<boolean> => { const now = await standing().catch((error: unknown) => { stood = String(error); throw error; }); stood = now; return now.entries >= count && now.largest <= partHolds; };
    if (!await until(120, isReady)) throw new Error(`not every instance stands in its part: of ${String(count)} ${JSON.stringify(stood)}`);
    reading("stands, before the first Message:", { instances: count, stood });
    const sending = sendingOf(world, perMinute, (at) => publicationOf(idOf(at), paid, idOf(at)));
    await sending.for(20);
    const before = await cpuS(world, "worker-1");
    await sending.for(needS);
    const after = await cpuS(world, "worker-1");
    const need = (after.cpuS - before.cpuS) / (after.atMs - before.atMs) * 1_000;
    const share = Math.min(1, Math.max(0.05, 3 * need));
    await world.workers.limit([share, 1]);
    await sending.for(10);
    const stoodMs = Date.now();
    await world.workers.pauseOne("worker-1", true);
    await sending.for(standsS);
    await world.workers.pauseOne("worker-1", false);
    const backMs = Date.now();
    await sending.for(goesOnS);
    await sleep(Math.max(0, backMs + patienceS * 1_000 - Date.now()));
    const atLimit = await endingsOf(world, sending.sentMs);
    await sending.accepted();
    await until(120, async () => (await endingsOf(world, sending.sentMs)).every(({ endedMs }) => endedMs !== null), 5_000);
    const endings = await endingsOf(world, sending.sentMs);
    const of = (fromMs: number, toMs: number) => endings.filter(({ sentMs }) => sentMs >= fromMs && sentMs < toMs);
    const row = { endings: atLimit.filter(({ sentMs }) => sentMs <= backMs), later: endings, expected: "committed", untilMs: backMs + patienceS * 1_000, least: Math.round(standsS * perMinute / 60 * 0.9), sentInIt: of(stoodMs, backMs).length, times: share / need };
    return { row, numbers: { stood, stoodAtTheEnd: await standing().catch(String), needOfAProcessor: rounded(need, 3), share: rounded(share, 3), stoodS: rounded((backMs - stoodMs) / 1_000, 1), lastOfThoseBeforeTheReturnS: rounded((Math.max(...of(0, backMs).map(({ endedMs }) => endedMs ?? Infinity)) - backMs) / 1_000, 1),
      kinds: kindsOf(endings), before: tookOf(of(0, stoodMs)), inIt: tookOf(of(stoodMs, backMs)), afterIt: tookOf(of(backMs, Infinity)), workersSaid: await world.workers.words() } };
  } finally { await world.close(); }
}

async function partsOf(perMinute: number, seconds: number, patienceS: number) {
  const world = await World.open("parts", "plain", 2, 1, { ...cured, adds: () => ({ INTAKE_SLOW_PART_MS: "3000" }) });
  try {
    const sending = sendingOf(world, perMinute, (at) => publicationOf(idOf(at), `nobody-waits-${String(at % 64)}`, "nobody"));
    await sending.for(seconds);
    await sending.accepted();
    const lastMs = sending.sentMs.at(-1)!;
    await until(patienceS, async () => (await endingsOf(world, sending.sentMs)).every(({ endedMs }) => endedMs !== null), 5_000);
    const endings = await endingsOf(world, sending.sentMs);
    const row = { endings, later: endings, expected: "noMatch", untilMs: lastMs + patienceS * 1_000, least: Math.round(seconds * perMinute / 60 * 0.9), sentInIt: endings.length, times: 3 };
    return { row, numbers: { kinds: kindsOf(endings), took: tookOf(endings), workersSaid: await world.workers.words() } };
  } finally { await world.close(); }
}

async function stands(): Promise<void> {
  await within("S, the instances' Worker stands still", 900, async () => {
    const { row, numbers } = await standOf({ perMinute: 300, needS: 60, standsS: 20, goesOnS: 120, patienceS: 120, instances: 0 });
    resultLine("S, the instances' Worker stands still for 20 s:", slowWord(row));
    resultLine("S, the instances' Worker stands still for 20 s, its numbers:", numbers);
  });
}
async function parts(): Promise<void> {
  await within("S, parts that answer after 3 s", 420, async () => {
    const { row, numbers } = await partsOf(300, 120, 120);
    resultLine("S, parts that answer after 3 s:", slowWord(row));
    resultLine("S, parts that answer after 3 s, its numbers:", numbers);
  });
}
async function small(): Promise<void> {
  await proves("slow", "SMALL ROUND OF S", async () => {
    const stand = await standOf({ perMinute: 120, needS: 20, standsS: 10, goesOnS: 20, patienceS: 60, instances: 1_155 });
    reading("SMALL ROUND, NOT A RESULT, a Worker that stands still:", stand.numbers);
    fact("parts in which 1,155 instances stand", (stand.numbers.stood as Stood).parts, (parts) => parts >= 2);
    fact("s for which it stood", stand.numbers.stoodS, (s) => s >= 9 && s <= 15);
    fact("processors it needed before", stand.numbers.needOfAProcessor, (need) => need > 0.005);
    fact("Messages sent while it stood", stand.row.sentInIt, (sent) => sent >= 15);
    fact("Messages that an instance took", stand.numbers.kinds["committed"]);
    const slow = await partsOf(120, 30, 60);
    reading("SMALL ROUND, NOT A RESULT, parts that answer after 3 s:", slow.numbers);
    fact("ms of the median, which tells that the parts are slow", slow.numbers.took.medianMs, (ms) => ms >= 2_500);
  });
}

/** Begins the first parts of a population that has none, tells each that it is complete (by a word without an entry), and asks each until it answered. */
async function opens(): Promise<void> {
  await within("P, the first parts of a population", 420, async () => {
    const world = await World.open("opens", "plain", 2, 1, cured);
    try {
      const args = [{ limits: { most: partHolds, rest: 500, perSecond: 10, runEvents: 250, carries: true }, bit: -1, entries: [], children: null, nextId: 0, cleared: 0 }] satisfies Parameters<typeof import("../../src/intake-workflows.ts").runIntakePart>;
      const timed = async (work: () => Promise<unknown>): Promise<number> => { const from = performance.now(); await work(); return Math.round(performance.now() - from); };
      const begin = async (population: string, count: number, places: number) => {
        let there = 0;
        const [before, fromMs] = [await world.sample(), performance.now()];
        const ids = Array.from({ length: count }, (_, at) => `intake-part:${population}:${String(at)}`);
        await each(ids, places, async (workflowId) => {
          await world.client.workflow.start("runIntakePart", { workflowId, taskQueue: intakeQueue(world.name), args, workflowIdReusePolicy: "REJECT_DUPLICATE" })
            .catch((error: unknown) => { if (!(error instanceof WorkflowExecutionAlreadyStartedError)) throw error; there += 1; });
        });
        const beganMs = Math.round(performance.now() - fromMs);
        const toldMs = await timed(async () => await each(ids, places, async (id) => { await world.client.workflow.getHandle(id).signal(entriesSignal, { from: "", puts: [], removals: [] }); }));
        const answeredMs = await timed(async () => await each(ids, 32, async (id) => await world.client.workflow.getHandle(id).query(standingQuery)));
        const after = await world.sample();
        return { count, places, thereAlready: there, beganMs, toldMs, answeredMs, togetherMs: Math.round(performance.now() - fromMs),
          processorS: Object.fromEntries([...after.used].map(([name, { cpuS: used }]) => [name, rounded(used - (before.used.get(name)?.cpuS ?? 0), 1)])) };
      };
      for (const [what, population, count, places] of [["all, 32 at once", "a", 1_024, 32], ["all, 128 at once", "b", 1_024, 128], ["the first 600 of them, where it broke off", "c", 600, 32], ["all once more", "c", 1_024, 32], ["all, 32 at once, again", "d", 1_024, 32], ["sixteen, as in a test", "e", 16, 16]] as const)
        resultLine(`P, ${what}:`, await begin(`${world.name}-${population}`, count, places));
      resultLine("P, what the Workers hold in the end:", await world.workers.words());
    } finally { await world.close(); }
  });
}

await runs({ small, stands, parts, opens }, mode, prepared);
