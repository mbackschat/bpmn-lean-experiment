/**
 * Whether short Runs and the words of a busy part keep their limits on a full Worker with a whole processor of its own; the limits were written before, in `INTAKE-6-FULL.md`.
 *   small   a short round, with which the long ones are held back or let go.
 *   full    the measurement: without the ballast, with it, and once more without it.
 * Two Workers with a whole processor each, one for the instances and one for parts, keys, commands and rooms; 120 instances a minute with one Message
 * each, and one part with ten entries a second, all sent from Workflows. Never merged.
 */
import { Ballast, Entries, each, eventsOf, fact, proves, readNow, resultLine, runs } from "./intake-entries.ts";
import { fullLimits, fullWord, messagesWord, partPhase, type Filled } from "./full-rows.ts";
import { foundNobody } from "./intake-service.ts";
import { messageTimes } from "./intake-judgement.ts";
import { World, measured, mode, reading, rounded, within, type Measured } from "./intake-world.ts";
import { sleep, steadily, type Load } from "./throughput-load.ts";
import { prepared, processorsOf } from "./throughput-parts.ts";
import { spread } from "./throughput-statistics.ts";

const perMinute = 120;
const perSecond = 10;
interface Lasts { readonly warmS: number; readonly emptyS: number; readonly proofS: number; readonly fullS: number; readonly afterS: number }
interface Span { readonly fromMs: number; readonly toMs: number; readonly told: Measured; readonly messages: readonly number[] }

async function spanOf(name: string, world: World, current: Load, seconds: number): Promise<Span> {
  const fromMs = Date.now();
  const told = await measured(name, world, current, seconds, 1);
  const toMs = Date.now();
  return { fromMs, toMs, told, messages: messageTimes(current.book, fromMs, toMs) };
}
const partsPercent = ({ told }: Span): number => told.use.workersOfTheirSharePercent.at(-1) ?? Number.NaN;

async function fullOf(name: string, { warmS, emptyS, proofS, fullS, afterS }: Lasts) {
  const world = await World.open("full", "key", 2, 1, { people: "patient", isCured: true, sharesAsks: true, ownWorkers: 1 });
  let isOver = false;
  try {
    const processors = await processorsOf(world.workers.names.at(-1)!);
    const current = world.load("q");
    void steadily(current, perMinute, () => isOver);
    const entries = new Entries(world, perSecond);
    await entries.begin();
    await sleep(warmS * 1_000);
    const before = await spanOf(`${name}, before`, world, current, emptyS);

    const ballast = new Ballast(world);
    reading(`${name}: rounds of work in a piece of 40 ms`, String(ballast.rounds));
    await ballast.begin();
    const { proof, read: filling, rate } = await ballast.fill(partsPercent(before), proofS);
    reading(`${name}: PROOF THAT THE WORKER IS FULL AND HAS A PROCESSOR OF ITS OWN`, { percentTwice: proof, read: filling, piecesASecond: rounded(rate, 1), processors });
    // Held there by the measured use while it is measured; by how much the filling had to give way is told.
    let isMeasured = false;
    const holding = ballast.hold(() => isMeasured);
    // It is waited for below; a reading that fails before that must not end the program.
    holding.catch(() => undefined);
    const sentBefore = ballast.sent;
    const full = await spanOf(`${name}, full`, world, current, fullS).finally(() => { isMeasured = true; });
    const pieces = ballast.sent - sentBefore;
    ballast.rest();
    const held = await holding;
    const took = (await each(ballast.ids.slice(0, 3), 3, async (id) => (await readNow(world, id)).runs.flatMap(({ tasks }) => tasks))).flat().filter(({ startedMs, endMs }) => startedMs !== null && endMs !== null && startedMs >= full.fromMs && endMs < full.toMs).map(({ startedMs, endMs }) => endMs! - startedMs!);
    await ballast.end();
    await sleep(20_000);
    const after = await spanOf(`${name}, after`, world, current, afterS);
    isOver = true;

    const { putMs, heard, givenUp, ...kept } = await entries.end();
    const { runs: all, gaps } = await readNow(world, entries.id);
    // The part was begun by this program, and says itself by what limits it runs.
    const input = (await eventsOf(world, entries.id, all[0]?.runId))[0]?.workflowExecutionStartedEventAttributes?.input?.payloads?.[0]?.data;
    const runEvents = input == null ? null : (JSON.parse(Buffer.from(input).toString("utf8")) as { readonly limits: { readonly runEvents?: number } }).limits.runEvents ?? null;
    const phases = [before, full, after].map(({ fromMs, toMs }) => partPhase(all, gaps, runEvents ?? 250, putMs, heard, fromMs, toMs));
    const [partBefore, part, partAfter] = phases;
    const filled: Filled = { before: proof, during: rounded(partsPercent(full), 1), processors, machinePercent: full.told.use.machinePercent, last: filling.slice(-3) };
    const minutes = (full.toMs - full.fromMs) / 60_000;
    const words = fullWord(part!, perSecond * minutes * 60, filled, kept);
    const messages = messagesWord({ n: full.messages.length, p95Ms: spread(full.messages).p95Ms, lost: full.told.window.lost, foundNobody: foundNobody(current), finishedAMinute: full.told.window.finishedPerMinute }, perMinute, minutes, filled);
    const row = {
      part: words, messages, filled, filling: { read: filling, provenPiecesASecond: rounded(rate, 1), heldAt: held.read, piecesASecondFromTo: held.rates, pieces, unsent: ballast.unsent, taskOfAPieceMs: spread(took) }, kept, givenUpByTheServer: givenUp, runEvents, partBefore, partFull: part, partAfter,
      messagesMs: [before, full, after].map((span) => spread(span.messages)), finishedAMinute: [before, full, after].map(({ told }) => told.window.finishedPerMinute),
      workersPercent: [before, full, after].map(({ told }) => told.use.workersOfTheirSharePercent), heldBackS: full.told.use.parts.map(({ name: of, heldBackS }) => [of, heldBackS]), processors: full.told.use.parts.map(({ name: of, processors: used }) => [of, used]), machinePercent: [before, full, after].map(({ told }) => told.use.machinePercent),
    };
    return row;
  } finally {
    isOver = true;
    await world.close();
  }
}

async function full(): Promise<void> {
  await within("the full Worker", 1_500, async () => {
    const { part, messages, ...row } = await fullOf("the full Worker", { warmS: 60, emptyS: 180, proofS: 240, fullS: 600, afterS: 180 });
    resultLine("A BUSY PART ON A FULL WORKER OF ONE PROCESSOR:", part);
    resultLine("MESSAGES ON THE SAME WORKER:", messages);
    resultLine("the full Worker, its numbers:", row);
  });
}

async function small(): Promise<void> {
  await proves("full", "SMALL ROUND OF THE FULL WORKER", async () => {
    const row = await fullOf("SMALL ROUND, NOT A RESULT", { warmS: 20, emptyS: 30, proofS: 150, fullS: 60, afterS: 20 });
    reading("SMALL ROUND, NOT A RESULT:", row);
    fact("readings in a row in which the Worker was full", row.filled.before.length, (value) => value === 2);
    fact("percent of its processor in the measured time", row.filled.during, (value) => value >= fullLimits.from && value <= fullLimits.duringTo);
    fact("processors that the parts' Worker may use", row.filled.processors, (value) => value === 1);
    fact("percent of the machine", row.filled.machinePercent, (value) => value > 0 && value <= fullLimits.machine);
    fact("pieces of ballast", row.filling.pieces);
    fact("pieces that could not be sent", row.filling.unsent, (value) => value <= row.filling.pieces / 20);
    fact("Events at which a Run ends", row.runEvents, (value) => value === 250);
    fact("entries with their word in the full minute", row.partFull?.entries, (value) => value >= 400);
    fact("changes of Run in it", row.partFull?.changes);
    fact("entries that the part should hold", row.kept.shouldHold);
    fact("Messages in it", row.messagesMs[1]?.n, (value) => value >= 60);
  });
}

await runs({ small, full }, mode, prepared);
