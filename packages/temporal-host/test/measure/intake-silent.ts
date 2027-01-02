/**
 * Whether the waiting room keeps one silent instance, or ten, from slowing the others; the limits were written before, in `INTAKE-6-FULL.md`.
 *   small   a short round with two silent instances, with which the long ones are held back or let go.
 *   arm     SILENT instances whose step throws on the instances' own Worker get 150 Messages a minute together for ten minutes beside healthy ones, then they are ended.
 * ARM is `room`, or `control`: the same time without a silent instance, which tells how much the measure moves by itself. Never merged.
 */
import { mostWithin, unansweredOf } from "./full-rows.ts";
import { each, eventsOf, fact, orderOfSilent, proves, readNow, resultLine, runs, silentId, silentOnes } from "./intake-entries.ts";
import { foundNobody } from "./intake-service.ts";
import { leastMessages, messageTimes } from "./intake-judgement.ts";
import { World, measured, mode, reading, rounded, secondsLeft, setting, within } from "./intake-world.ts";
import { askedOf, questionsAllowed, silentWord } from "./silent-rows.ts";
import { sleep, steadily } from "./throughput-load.ts";
import { paid, publicationOf } from "./throughput-model.ts";
import { logsOf, prepared } from "./throughput-parts.ts";
import { spread } from "./throughput-statistics.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { commandWorkflowId, partId, roomWorkflowId } = await load("intake") as typeof import("../../src/intake.ts");
const { acceptMessage } = await load("intake-client") as typeof import("../../src/intake-client.ts");
type PartArgs = import("../../src/intake.ts").PartArgs;

const commandOf = (world: World, at: number): string => commandWorkflowId(world.name, `asks-${String(at)}`);
const openOnes = async (world: World): Promise<number> =>
  (await world.client.workflow.count(`WorkflowId STARTS_WITH "${commandWorkflowId(world.name, "asks-")}" AND ExecutionStatus = "Running"`)).count;

interface Long { readonly arm: string; readonly silent: number; readonly isSmall: boolean; readonly calmS: number; readonly fillS: number; readonly perMinute: number }
async function armOf({ arm, silent, isSmall, calmS, fillS, perMinute }: Long) {
  const name = `${isSmall ? "SMALL ROUND, NOT A RESULT: " : ""}${arm === "control" ? "control, nobody silent" : `${String(silent)} silent, with the room`}`;
  const world = await World.open("silent", "key", 2, 0.25, { people: "patient", isCured: true, sharesAsks: true });
  let [isOver, isSending] = [false, true];
  try {
    const current = world.load("q");
    void steadily(current, 60, () => isOver);
    await sleep(isSmall ? 15_000 : 30_000);
    const calmFrom = Date.now();
    const before = await measured(`${name}, before`, world, current, calmS);
    const calm = spread(messageTimes(current.book, calmFrom, Date.now()));

    await silentOnes(world, silent, () => isOver, "throws");
    let [sent, unsent] = [0, 0];
    const beganMs = Date.now();
    const sending = (async () => {
      const under = new Set<Promise<unknown>>();
      while (isSending && silent > 0) {
        const at = sent;
        sent += 1;
        const one: Promise<unknown> = acceptMessage(world.client, world.name, world.name, publicationOf(`asks-${String(at)}`, paid, orderOfSilent(at % silent)), true).catch(() => { unsent += 1; }).finally(() => { under.delete(one); });
        under.add(one);
        await sleep(Math.max(0, beganMs + sent * 60_000 / perMinute - Date.now()));
      }
      await Promise.all(under);
    })();
    const open: number[] = [];
    while (Date.now() < beganMs + fillS * 1_000) { await sleep(Math.min(60_000, Math.max(1, beganMs + fillS * 1_000 - Date.now()))); open.push(await openOnes(world)); }
    const from = Date.now();
    const during = await measured(`${name}, with them`, world, current, calmS);
    const to = Date.now();
    const troubled = spread(messageTimes(current.book, from, to));
    open.push(await openOnes(world));
    isSending = false;
    await sending;

    // The instances are ended, as an operator would: each command hears so as it comes back.
    const endedMs = Date.now();
    for (let at = 0; at < silent; at += 1) await world.client.workflow.getHandle(silentId(world, at)).terminate("the trial ends its silence");
    const patienceS = Math.min(isSmall ? 60 : 250, secondsLeft() - 110);
    let left = await openOnes(world);
    while (left > 0 && Date.now() < endedMs + patienceS * 1_000) { await sleep(3_000); left = await openOnes(world); }
    const releasedS = left === 0 ? rounded((Date.now() - endedMs) / 1_000, 0) : null;
    isOver = true;

    const part = world.client.workflow.getHandle(partId(world.name, paid));
    const { runs: partRuns, gaps } = await readNow(world, part.workflowId);
    const input = (await eventsOf(world, part.workflowId, partRuns[0]?.runId))[0]?.workflowExecutionStartedEventAttributes?.input?.payloads?.[0]?.data;
    const carries = input != null && (JSON.parse(Buffer.from(input).toString("utf8")) as PartArgs).limits.carries === true;
    const partLostTasks = gaps.filter(({ fromMs, ms }) => fromMs + ms > from && fromMs < to).reduce((sum, { late, hidden }) => sum + late + hidden, 0);

    const asked = await each(Array.from({ length: sent }, (_, at) => commandOf(world, at)), 16, async (id) => askedOf(await eventsOf(world, id)));
    const refused = asked.filter(({ kind }) => kind === "refused");
    const answeredEarly = asked.filter(({ toMs, kind }) => toMs !== null && toMs < endedMs && kind !== "refused").length;
    // What our own Workers say of each question that nobody answered: from the second minute on, when the pauses have grown.
    const unanswered = (await each(world.workers.names, 2, async (worker) => unansweredOf(await logsOf(worker, beganMs)))).flat();
    const mostAsked = Math.max(0, ...Array.from({ length: silent }, (_, at) => mostWithin(unanswered.filter(({ instance, atMs }) => instance === silentId(world, at) && atMs >= beganMs + 60_000 && atMs < endedMs).map(({ atMs }) => atMs), 200_000)));
    const roomEvents = silent === 0 ? 0 : (await eventsOf(world, roomWorkflowId(world.name, silentId(world, 0))).catch(() => [])).length;
    const openMs = Math.max(0, ...asked.map(({ fromMs, toMs }) => (toMs ?? Date.now()) - fromMs));
    const { word, why } = silentWord({ messages: [calm.n, troubled.n], p95Ms: [calm.p95Ms, troubled.p95Ms], finishedAMinute: [before.window.finishedPerMinute, during.window.finishedPerMinute], lost: during.window.lost,
      foundNobody: foundNobody(current), silentAnswered: answeredEarly, partLostTasks, machinePercent: during.use.machinePercent }, arm === "room" ? { mostAsked, refused, openMs } : null);
    const row = { word, why, messagesBefore: calm, messagesWith: troubled, finishedAMinute: [before.window.finishedPerMinute, during.window.finishedPerMinute], sent, unsent, openEachMinute: open,
      refused: refused.length, refusedNames: [...new Set(refused.map(({ silent: of }) => of?.replace(world.name, "P") ?? "nobody"))], questionsWithoutAnswer: { byTheRooms: unanswered.filter(({ byRoom }) => byRoom).length, byCommands: unanswered.filter(({ byRoom }) => !byRoom).length, mostToOneIn200S: mostAsked, allowed: questionsAllowed }, eventsOfTheFirstRoom: roomEvents, longestOpenS: rounded(openMs / 1_000, 0),
      afterTheEnd: { releasedS, stillOpen: left, kinds: Object.fromEntries([...new Set(asked.filter(({ toMs }) => toMs !== null && toMs >= endedMs).map(({ kind }) => String(kind)))].map((kind) => [kind, asked.filter((each) => each.toMs !== null && each.toMs >= endedMs && String(each.kind) === kind).length])) },
      workersPercent: [before.use, during.use].map(({ workersOfTheirSharePercent: each }) => rounded(each.reduce((sum, value) => sum + value, 0) / each.length, 0)), machinePercent: during.use.machinePercent,
      eventsOfOneCommand: spread(asked.map(({ events }) => events)), searchesOfOneCommand: spread(asked.map(({ searches }) => searches.length)), partRuns: partRuns.length, partLostTasks, carries };
    (isSmall ? reading : resultLine)(`${name}:`, arm === "control" ? { ...row, word: word === "REFUTED" ? "THE MEASURE MOVES BY ITSELF" : word === "NOT REFUTED" ? "THE MEASURE STANDS" : word } : row);
    return { ...row, roomsAsked: unanswered.filter(({ byRoom }) => byRoom).length, metSilent: asked.reduce((sum, { searches }) => sum + searches.filter(({ silent: of }) => of !== null).length, 0), answeredEarly };
  } finally {
    [isOver, isSending] = [true, false];
    await world.close();
  }
}

async function arm(): Promise<void> {
  const silent = setting("ARM", "room") === "control" ? 0 : Number(setting("SILENT", "1"));
  await within(`${String(silent)} silent`, 1_420, async () => { await armOf({ arm: setting("ARM", "room"), silent, isSmall: false, calmS: leastMessages + 10, fillS: 600, perMinute: 150 }); });
}

async function small(): Promise<void> {
  await proves("room", "SMALL ROUND OF THE ROOM", async () => {
    const row = await armOf({ arm: "room", silent: 2, isSmall: true, calmS: 30, fillS: 45, perMinute: 300 });
    fact("Messages of the healthy ones before and with them", Math.min(row.messagesBefore.n, row.messagesWith.n));
    fact("commands sent", row.sent, (sent) => sent >= 200);
    fact("commands that could not be sent", row.unsent, (unsent) => unsent === 0);
    fact("commands open while they are silent", Math.min(...row.openEachMinute));
    fact("searches that name a silent instance", row.metSilent);
    fact("commands that a silent instance answered", row.answeredEarly, (early) => early === 0);
    fact("questions of the rooms that nobody answered", row.roomsAsked);
    fact("Events of a room", row.eventsOfTheFirstRoom);
    fact("the part was begun as one that carries its words", Number(row.carries));
    fact("percent of its share that the Workers used", Math.max(...row.workersPercent));
  });
}

await runs({ small, arm }, mode, prepared);
