/**
 * Whether rule 32 keeps one silent instance, or ten, from slowing the others; the limits were written before, in `INTAKE-5-SHORT.md`.
 *   words   how the real server and the SDK word what the protocol tells apart, and what they do with too much.
 *   small   a short round of an arm, with which the long ones are held back or let go.
 *   arm     SILENT instances that answer nothing get 150 Messages a minute together for ten minutes beside healthy ones, then they are ended.
 *   cost    what reading a Run again takes, by its length, on an eighth of a processor and on a whole one.
 * ARM is `with` or `without` the rule, or `control`: the same time without a silent instance, which tells how much the measure moves by itself. Never merged.
 */
import { foundNobody } from "./intake-service.ts";
import { leastMessages, messageTimes } from "./intake-judgement.ts";
import { World, measured, mode, output, reading, rounded, secondsLeft, setting, within } from "./intake-world.ts";
import { askedOf, mostBack, silentWord, type Asked } from "./silent-rows.ts";
import { gapsOf, runOf } from "./task-rows.ts";
import { kindOf, sleep, steadily } from "./throughput-load.ts";
import { paid, publicationOf } from "./throughput-model.ts";
import { docker, namespace, period, prepared } from "./throughput-parts.ts";
import { spread } from "./throughput-statistics.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { commandWorkflowId, entriesSignal, partId, trialNumberSignal } = await load("intake") as typeof import("../../src/intake.ts");
const { acceptMessage } = await load("intake-client") as typeof import("../../src/intake-client.ts");
const { intakeQueue } = await load("handler-queue") as typeof import("../../src/handler-queue.ts");
const { lookOf, populationPort } = await load("population-port") as typeof import("../../src/population-port.ts");
type PartArgs = import("../../src/intake.ts").PartArgs;

const resultLine = (what: string, told: unknown): void => { console.log(`RESULT ${what} ${typeof told === "string" ? told : JSON.stringify(told)}`); };
const faults: string[] = [];
/** A fact about the arrangement or the counting, without which no number of a long job means anything: only these hold the long jobs back. */
function fact(what: string, value: number | null | undefined, isRight: (value: number) => boolean = (number) => number > 0): void {
  const right = typeof value === "number" && Number.isFinite(value) && isRight(value);
  if (!right) faults.push(`${what}: ${String(value)}`);
  reading(`FIRST FACT ${what}:`, `${String(value)} ${right ? "as it must be" : "WRONG"}`);
}

/** What a Message names as its receiver's variable; no healthy instance has it. */
const orderOfSilent = (at: number): string => `silent-order-${String(at)}`;
const silentId = (world: World, at: number): string => `silent-${String(at)}-${world.name}`;

/** Instances whose Worker takes each Task and never answers, so that each question waits until the one who asks gives up. */
async function silentOnes(world: World, count: number, isOver: () => boolean): Promise<void> {
  const queue = `nobody-${world.name}`;
  for (let at = 0; at < count; at += 1) {
    const id = silentId(world, at);
    await world.client.workflow.start("runTrialReceiver", { workflowId: id, taskQueue: queue, workflowTaskTimeout: "120s" });
    const look = lookOf(populationPort.decodeCommand("publish", publicationOf("m", paid, orderOfSilent(at))).command);
    await world.client.workflow.getHandle(partId(world.name, paid)).signal(entriesSignal, { from: id, removals: [], puts: [{ id: 1, entry: { instance: id, life: 1, revision: 1, wait: "Waits 1 ", name: paid, key: `key-silent-${String(at)}`, vars: look?.vars ?? null } }] });
  }
  void (async () => {
    while (!isOver()) await world.client.withDeadline(Date.now() + 65_000, () => world.client.workflowService.pollWorkflowTaskQueue({ namespace, taskQueue: { name: queue, kind: 1 }, identity: "a Worker that hangs" })).catch(() => sleep(1_000));
  })();
}

const commandOf = (world: World, at: number): string => commandWorkflowId(world.name, `asks-${String(at)}`);
const openOnes = async (world: World): Promise<number> =>
  (await world.client.workflow.count(`WorkflowId STARTS_WITH "${commandWorkflowId(world.name, "asks-")}" AND ExecutionStatus = "Running"`)).count;
/** The histories of the commands from `first` on, every `step`th one. */
async function histories(world: World, sent: number, step: number): Promise<readonly Asked[]> {
  const ids = Array.from({ length: Math.ceil(sent / step) }, (_, at) => commandOf(world, at * step));
  const read: Asked[] = [];
  await Promise.all(Array.from({ length: 16 }, async () => { for (let id = ids.shift(); id !== undefined; id = ids.shift()) read.push(askedOf((await world.client.workflow.getHandle(id).fetchHistory()).events ?? [])); }));
  return read;
}

interface Long { readonly arm: string; readonly silent: number; readonly isSmall: boolean; readonly calmS: number; readonly fillS: number; readonly perMinute: number }
async function armOf({ arm, silent, isSmall, calmS, fillS, perMinute }: Long) {
  const name = `${isSmall ? "SMALL ROUND, NOT A RESULT: " : ""}${arm === "control" ? "control, nobody silent" : `${String(silent)} silent, ${arm} rule 32`}`;
  const world = await World.open("silent", "key", 2, 0.25, { people: "patient", isCured: true, sharesAsks: true, spreads: arm === "with" });
  let [isOver, isSending] = [false, true];
  try {
    const current = world.load("q");
    void steadily(current, 60, () => isOver);
    await sleep(isSmall ? 15_000 : 30_000);
    const calmFrom = Date.now();
    const before = await measured(`${name}, before`, world, current, calmS);
    const calm = spread(messageTimes(current.book, calmFrom, Date.now()));

    await silentOnes(world, silent, () => isOver);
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
    const firstRunId = (await part.describe()).raw.workflowExecutionInfo?.firstRunId ?? "";
    const runs = [];
    for (let runId: string | null = firstRunId; runId !== null;) {
      const events: Parameters<typeof runOf>[1] = (await world.client.workflow.getHandle(part.workflowId, runId).fetchHistory()).events ?? [];
      runs.push(runOf(runId, events));
      runId = events.at(-1)?.workflowExecutionContinuedAsNewEventAttributes?.newExecutionRunId ?? null;
    }
    const input = (await world.client.workflow.getHandle(part.workflowId, firstRunId).fetchHistory()).events?.[0]?.workflowExecutionStartedEventAttributes?.input?.payloads?.[0]?.data;
    const carries = input != null && (JSON.parse(Buffer.from(input).toString("utf8")) as PartArgs).limits.carries === true;
    const partLostTasks = gapsOf(runs, { atMs: to, attempt: 0 }).filter(({ fromMs, ms }) => fromMs + ms > from && fromMs < to).reduce((sum, { late, hidden }) => sum + late + hidden, 0);

    // All of them where the rate is judged; without the rule each comes back so often that a fifth of them tells enough.
    const step = arm === "with" ? 1 : 5;
    const asked = await histories(world, sent, step);
    const refused = asked.filter(({ kind }) => kind === "refused");
    const answeredEarly = asked.filter(({ toMs, kind }) => toMs !== null && toMs < endedMs && kind !== "refused").length;
    const back = mostBack(asked, Math.min(from, beganMs + 60_000), endedMs);
    const openMs = Math.max(0, ...asked.map(({ fromMs, toMs }) => (toMs ?? Date.now()) - fromMs));
    const allowed = silent === 1 ? 7 : 12;
    const { word, why } = silentWord({ messages: [calm.n, troubled.n], p95Ms: [calm.p95Ms, troubled.p95Ms], finishedAMinute: [before.window.finishedPerMinute, during.window.finishedPerMinute], lost: during.window.lost,
      foundNobody: foundNobody(current), silentAnswered: answeredEarly, partLostTasks, machinePercent: during.use.machinePercent }, arm === "with" ? { mostBackOf: back, allowed, refused, openMs } : null);
    const row = { word, why, messagesBefore: calm, messagesWith: troubled, finishedAMinute: [before.window.finishedPerMinute, during.window.finishedPerMinute], sent, unsent, openEachMinute: open,
      refused: refused.length * step, refusedNames: [...new Set(refused.map(({ silent: of }) => of?.replace(world.name, "P") ?? "nobody"))], comeBackASecondInOneWorker: back * step, longestOpenS: rounded(openMs / 1_000, 0),
      afterTheEnd: { releasedS, stillOpen: left, kinds: Object.fromEntries([...new Set(asked.filter(({ toMs }) => toMs !== null && toMs >= endedMs).map(({ kind }) => String(kind)))].map((kind) => [kind, asked.filter((each) => each.toMs !== null && each.toMs >= endedMs && String(each.kind) === kind).length * step])) },
      workersPercent: [before.use, during.use].map(({ workersOfTheirSharePercent: each }) => rounded(each.reduce((sum, value) => sum + value, 0) / each.length, 0)), machinePercent: during.use.machinePercent,
      eventsOfOneCommand: spread(asked.map(({ events }) => events)), searchesOfOneCommand: spread(asked.map(({ searches }) => searches.length)), partRuns: runs.length, partLostTasks, carries };
    (isSmall ? reading : resultLine)(`${name}:`, arm === "control" ? { ...row, word: word === "REFUTED" ? "THE MEASURE MOVES BY ITSELF" : word === "NOT REFUTED" ? "THE MEASURE STANDS" : word } : row);
    return { ...row, metSilent: asked.reduce((sum, { searches }) => sum + searches.filter(({ silent: of }) => of !== null).length, 0), answeredEarly };
  } finally {
    [isOver, isSending] = [true, false];
    await world.close();
  }
}

async function arm(): Promise<void> {
  const silent = setting("ARM", "with") === "control" ? 0 : Number(setting("SILENT", "1"));
  await within(`${String(silent)} silent`, 1_420, async () => { await armOf({ arm: setting("ARM", "with"), silent, isSmall: false, calmS: leastMessages + 10, fillS: 600, perMinute: 150 }); });
}

async function small(): Promise<void> {
  const which = setting("ARM", "with");
  await (async () => {
    const row = await armOf({ arm: which, silent: 2, isSmall: true, calmS: 30, fillS: 45, perMinute: 300 });
    fact("Messages of the healthy ones before and with them", Math.min(row.messagesBefore.n, row.messagesWith.n));
    fact("commands sent", row.sent, (sent) => sent >= 200);
    fact("commands that could not be sent", row.unsent, (unsent) => unsent === 0);
    fact("commands open while they are silent", Math.min(...row.openEachMinute));
    fact("searches that name a silent instance", row.metSilent);
    fact("commands that a silent instance answered", row.answeredEarly, (early) => early === 0);
    fact("searches of commands that came back, a second in one Worker", row.comeBackASecondInOneWorker);
    fact("the part was begun as one that carries its words", Number(row.carries));
    fact("percent of its share that the Workers used", Math.max(...row.workersPercent));
  })().catch((error: unknown) => { faults.push(`FAILED ${kindOf(error)}`); });
  resultLine(`SMALL ROUND ${which}:`, faults.length === 0 ? "WHOLE" : `NOT WHOLE, THE LONG JOBS DO NOT RUN: ${JSON.stringify(faults)}`);
  output(`whole_${which}`, String(faults.length === 0));
}

/** What the server says to one Workflow that sends to another, and what the SDK makes of it. It holds nothing back. */
async function words(): Promise<void> {
  const world = await World.open("words", "plain", 1, 1);
  try {
    const queue = intakeQueue(world.name);
    const { workflow } = world.client;
    const tell = async (what: string, to: string, bytes = 0): Promise<{ readonly told: string; readonly error: string; readonly name: string } | null> => {
      const id = `tells-${what.replaceAll(" ", "-")}-${world.name}`;
      const answer = await workflow.start("runTrialTells", { workflowId: id, taskQueue: queue, args: [{ to, bytes }] })
        .then(async (handle) => await Promise.race([handle.result(), sleep(60_000).then(() => null)]) as { readonly told: string; readonly error: string; readonly name: string } | null, (error: unknown) => ({ told: "", name: kindOf(error), error: String((error as Error).message) }))
        .catch((error: unknown) => ({ told: "the sender has failed", name: kindOf(error), error: `${String((error as Error).message)} ${String((error as Error).cause ?? "")}` }));
      const { status: { name: status } } = await workflow.getHandle(id).describe();
      reading(`WORDS ${what}:`, { ...answer, senderIs: status });
      return answer;
    };
    const receiver = async (what: string, on = queue) => await workflow.start("runTrialReceiver", { workflowId: `receives-${what}-${world.name}`, taskQueue: on });
    const wrong: string[] = [];
    const expect = async (what: string, to: string, told: string): Promise<void> => { const answer = await tell(what, to); if (answer?.told !== told) wrong.push(`${what}: ${String(answer?.told)} instead of ${told}`); };

    await expect("to one that is open", (await receiver("open")).workflowId, "stored");
    await expect("to one that never was", `never-${world.name}`, "gone");
    const ended = await receiver("ended");
    await ended.signal(trialNumberSignal, -1);
    await ended.result();
    await expect("to one that ended by itself", ended.workflowId, "gone");
    const terminated = await receiver("terminated");
    await terminated.terminate("by the trial");
    await expect("to one that an operator ended", terminated.workflowId, "gone");

    // Nobody serves it, so that its Run goes on and fills up.
    const full = await receiver("full", `nobody-${world.name}`);
    let [stored, refusal] = [0, null as string | null];
    const fillsUntilMs = Date.now() + 240_000;
    await Promise.all(Array.from({ length: 100 }, async () => {
      while (refusal === null && stored < 10_100 && Date.now() < fillsUntilMs) await full.signal(trialNumberSignal, 1).then(() => { stored += 1; }, async (error: unknown) => {
        const said = `${kindOf(error)}: ${String((error as Error).message)} ${String((error as Error).cause ?? "")}`;
        if (/limit/u.test(said) && !/rate limit|Concurrent|Busy/iu.test(said)) refusal = said.slice(0, 400); else await sleep(200);
      });
    }));
    reading("WORDS a client hears from a full Run:", { stored, refusal });
    await expect("to one whose Run is full", full.workflowId, "later");
    // Rule 30: what becomes of a Workflow that sends more than 2 MiB.
    await tell("2,200,000 bytes", (await receiver("large")).workflowId, 2_200_000);

    const lives = await workflow.execute("runTrialLives", { workflowId: `lives-${world.name}`, taskQueue: queue, args: [{ earlier: [] }] }) as readonly { readonly startTime: number; readonly runStartTime: number }[];
    reading("WORDS the start times that the SDK names in two Runs of one chain:", { lives, startTimeIs: lives[0]?.startTime === lives[1]?.startTime ? "the chain's" : "the Run's" });
    resultLine("HOW THE SERVER WORDS ITS REFUSALS:", wrong.length === 0 ? "NOT REFUTED" : `REFUTED ${JSON.stringify(wrong)}`);
  } finally {
    await world.close();
  }
}

/** The program that reads a written history again, in the Workers' own image: it needs no server. */
async function cost(): Promise<void> {
  for (const share of [1, 0.125]) {
    const said = await docker("run", "--rm", "--cpu-period", String(period.fine), "--cpu-quota", String(Math.round(share * period.fine)), "--volume", `${process.cwd()}:${process.cwd()}`, "--workdir", process.cwd(), setting("WORKER_IMAGE", ""), "timeout", "55", "node", "--no-warnings", "packages/temporal-host/test/measure/replay-cost.ts").catch((error: unknown) => String((error as { readonly stdout?: string }).stdout ?? error));
    for (const line of said.split("\n").filter((each) => each.startsWith("{"))) reading(`COST with ${String(share)} of a processor:`, line);
  }
}

const modes: Readonly<Record<string, () => Promise<void>>> = { words: async () => { await words(); await cost(); }, small, arm };
const chosen = modes[mode];
if (chosen === undefined) throw new Error(`no such mode: ${mode}`);
await prepared().then(chosen).catch((error: unknown) => { resultLine(`${mode} ${setting("ARM", "")}: FAILED`, error instanceof Error ? `${error.message} ${String(error.cause ?? "")}`.replaceAll("\n", " ").slice(0, 900) : String(error)); process.exitCode = 1; });
process.exit();
