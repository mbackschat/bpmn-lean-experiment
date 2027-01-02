/**
 * What Messages do while Workers, or everything, stand still; the limits were written before, in `INTAKE-6-FULL.md`.
 *   seen         how a real server shows that no Worker serves an instance. V1 begins only if it shows that as rule 32 takes for granted.
 *   small-stop   everything is ended and started again with a few Messages on their way.
 *   stop         V1: WHAT (`instances` or `everything`) is ended, by HOW (`kill` or `stop`), for longer than the patience of rule 11 that this trial sets.
 *   order        O: nothing is ended; pairs of Messages with one key, the second sent once the first was accepted.
 *   small-kill   V2 with few parts.
 *   kill         V2: a Worker dies that holds 300 parts, while they are asked.
 * Never merged.
 */
import { beginOf, each, eventsOf, fact, orderOfSilent, proves, readNow, resultLine, runs, silentId, silentOnes, until } from "./intake-entries.ts";
import { Sendings, killedWord, orderWord, stopWord, unansweredOf, type Ended, type Pairs } from "./full-rows.ts";
import { World, mode, reading, rounded, setting, within } from "./intake-world.ts";
import { spread } from "./throughput-statistics.ts";
import { End } from "./task-rows.ts";
import { kindOf, sleep } from "./throughput-load.ts";
import { keyOf, keyedPublicationOf, modelsOfIntake, paid, publicationOf } from "./throughput-model.ts";
import { docker, logsOf, namespace, prepared } from "./throughput-parts.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { Asked, commandWorkflowId, entriesSignal, keyWorkflowId, looksQuery, partId, partNumber, standingQuery, trialNumberSignal } = await load("intake") as typeof import("../../src/intake.ts");
type Asked = import("../../src/intake.ts").Asked;
type CommandOutcome = import("../../src/intake.ts").CommandOutcome;
type HeldEntry = import("../../src/intake.ts").HeldEntry;
const { acceptMessage, startCommand } = await load("intake-client") as typeof import("../../src/intake-client.ts");
const { whySilent } = await load("intake-activities") as typeof import("../../src/intake-activities.ts");
const { intakeQueue } = await load("handler-queue") as typeof import("../../src/handler-queue.ts");

const cured = { people: "patient", isCured: true, sharesAsks: true, ownWorkers: 1 } as const;
type Publication = Parameters<typeof acceptMessage>[3];
/** As whoever sends: the same identifier again until Temporal has taken it. */
async function accepted(world: World, publication: Publication): Promise<void> {
  for (;;) {
    try { await world.client.withDeadline(Date.now() + 10_000, () => acceptMessage(world.client, world.name, world.name, publication, true)); return; } catch { await sleep(5_000); }
  }
}
/** How each of these commands ended, and when. */
async function endsOf(world: World, ids: readonly string[]): Promise<readonly (Ended & { readonly atMs: number | null })[]> {
  return await each(ids, 16, async (id) => {
    const handle = world.client.workflow.getHandle(commandWorkflowId(world.name, id));
    const told = await handle.describe().catch(() => null);
    if (told === null || told.status.name === "RUNNING") return { id, kind: null, code: null, silent: null, atMs: null };
    if (told.status.name !== "COMPLETED") return { id, kind: told.status.name, code: null, silent: null, atMs: told.closeTime?.getTime() ?? null };
    const { kind, code, silent } = await handle.result() as CommandOutcome;
    return { id, kind, code, silent: silent ?? null, atMs: told.closeTime?.getTime() ?? null };
  });
}
const kindsOf = (ends: readonly Ended[]): Readonly<Record<string, number>> => {
  const kinds: Record<string, number> = {};
  for (const { kind, code } of ends) { const name = kind === null ? "open" : `${kind}${code === null ? "" : ` ${code}`}`; kinds[name] = (kinds[name] ?? 0) + 1; }
  return kinds;
};

// How a server shows that nobody serves an instance.

interface Shown { readonly s: number; readonly why: Asked | string; readonly newestPollS: number | null }
/** What rule 32 makes of this Workflow now, and how long ago the last Worker asked for Tasks of its queue. */
async function shownOf(world: World, workflowId: string, taskQueue: string, sinceMs: number): Promise<Shown> {
  const { pollers } = await world.client.workflowService.describeTaskQueue({ namespace, taskQueue: { name: taskQueue, kind: 1 }, taskQueueType: 1 });
  const newest = Math.max(...(pollers ?? []).map(({ lastAccessTime: at }) => Number(at?.seconds ?? 0) * 1_000 + (at?.nanos ?? 0) / 1e6));
  return { s: rounded((Date.now() - sinceMs) / 1_000, 1), why: await whySilent(world.client, workflowId).catch(kindOf), newestPollS: Number.isFinite(newest) ? rounded((Date.now() - newest) / 1_000, 1) : null };
}
/** The moments at which what is shown changed. */
const turnsOf = (shown: readonly Shown[]): readonly Shown[] => shown.filter(({ why }, at) => at === 0 || shown[at - 1]!.why !== why);

async function seen(): Promise<void> {
  await proves("seen", "HOW THE SERVER SHOWS THAT NOBODY SERVES AN INSTANCE", async () => {
    const world = await World.open("seen", "plain", 2, 1, cured);
    let isOver = false;
    try {
      const [serving] = world.workers.names as [string];
      const instance = await world.start(await world.deploy("waits", await modelsOfIntake.waits()), "I");
      const receiver = async (what: string, taskQueue: string): Promise<string> => (await world.client.workflow.start("runTrialReceiver", { workflowId: `${what}-${world.name}`, taskQueue })).workflowId;
      const unserved = await receiver("unserved", `unserved-${world.name}`);
      if (!await until(60, async () => (await world.client.workflow.getHandle(partId(world.name, paid)).query(standingQuery)).entries === 1)) throw new Error("the instance does not stand in its part");
      await silentOnes(world, 1, () => isOver);

      const beganMs = Date.now();
      const [idle, never, hangs]: [Shown[], Shown[], Shown[]] = [[], [], []];
      while (Date.now() < beganMs + 150_000) {
        idle.push(await shownOf(world, instance, world.name, beganMs));
        never.push(await shownOf(world, unserved, `unserved-${world.name}`, beganMs));
        hangs.push(await shownOf(world, silentId(world, 0), `nobody-${world.name}`, beganMs));
        await sleep(2_000);
      }
      reading("SEEN, an instance with nothing to do, its Worker lives:", { looks: idle.length, oldestNewestPollS: Math.max(...idle.map(({ newestPollS }) => newestPollS ?? Infinity)), turns: turnsOf(idle) });
      reading("SEEN, nobody ever served it:", turnsOf(never));
      reading("SEEN, a Worker takes its Tasks and never answers:", { looks: hangs.length, turns: turnsOf(hangs) });
      fact("looks at a served instance that took it for unserved, in 150 s", idle.filter(({ why }) => why === Asked.Away).length, (count) => count === 0);
      fact("looks at it that failed", [...idle, ...never, ...hangs].filter(({ why }) => !(Object.values(Asked) as readonly string[]).includes(why)).length, (count) => count === 0);
      fact("looks at an instance that nobody ever served that did not say so", never.filter(({ why }) => why !== Asked.Away).length, (count) => count === 0);
      fact("looks at a hanging one that took it for unserved", hangs.filter(({ why }) => why === Asked.Away).length, (count) => count === 0);
      fact("seconds until a hanging one counts as silent", hangs.find(({ why }) => why === Asked.Silent)?.s, (value) => value <= 45);

      for (const how of ["kill", "stop", "pause"] as const) {
        const due = await receiver(`due-${how}`, world.name);
        await until(30, async () => await world.homeOf(due) === serving);
        const fromMs = Date.now();
        if (how === "pause") await world.workers.pauseOne(serving, true); else await world.workers.halt([serving], how);
        // Its next Task is due at the Worker that is gone: no other fault than that.
        await world.client.workflow.getHandle(due).signal(trialNumberSignal, 1);
        const [calm, asked]: [Shown[], Shown[]] = [[], []];
        await until(how === "pause" ? 175 : 130, async () => {
          calm.push(await shownOf(world, instance, world.name, fromMs));
          asked.push(await shownOf(world, due, world.name, fromMs));
          return calm.at(-1)?.why === Asked.Away && asked.at(-1)?.why === Asked.Away;
        }, 1_000);
        const awayS = [calm, asked].map((shown) => shown.find(({ why }) => why === Asked.Away)?.s ?? null);
        reading(`SEEN, its Worker is ended by ${how}:`, { awayAfterS: awayS, nothingToDo: turnsOf(calm), aTaskDue: turnsOf(asked) });
        if (how === "pause") await world.workers.pauseOne(serving, false); else await world.workers.again([serving]);
        const backMs = Date.now();
        await until(60, async () => (await shownOf(world, instance, world.name, backMs)).why !== Asked.Away, 1_000);
        const backS = rounded((Date.now() - backMs) / 1_000, 1);
        const wrong = asked.filter(({ why }) => why === Asked.Silent).length;
        if (how === "pause") { reading("SEEN, expected where a Worker is cut off without an end:", { awayAfterS: "up to 155", isSo: awayS.every((s) => s !== null && s <= 155) }); continue; }
        for (const [what, s] of [["with nothing to do", awayS[0]], ["with a Task due", awayS[1]]] as const) fact(`${how}: seconds until an instance ${what} counts as unserved`, s, (value) => value <= 100);
        fact(`${how}: looks that took the instance with a Task due for silent`, wrong, (count) => count === 0);
        fact(`${how}: seconds until it counts as served again`, backS, (value) => value <= 30);
      }
    } finally {
      isOver = true;
      await world.close();
    }
  });
}

// V1

interface StopSetup { readonly what: "instances" | "everything"; readonly how: "kill" | "stop"; readonly instances: number; readonly stoodS: number; readonly patienceS: number; readonly withControl: boolean }
async function stopOf(name: string, { what, how, instances, stoodS, patienceS, withControl }: StopSetup) {
  if (what === "everything" && setting("STORE", "") !== "postgresql") throw new Error("the store is in memory, so nothing survives its end");
  const world = await World.open("stops", "plain", 2, 1, cured);
  let isOver = false;
  try {
    const silenceMs = Number(setting("INTAKE_SILENCE_MS", "600000"));
    const ended = what === "instances" ? world.workers.names.slice(0, 1) : [...world.workers.names];
    const waits = await world.deploy("waits", await modelsOfIntake.waits());
    const ids = Array.from({ length: instances }, (_, at) => `I-${String(at)}`);
    await each(ids, 6, async (id) => await world.start(waits, id));
    const standing = async (): Promise<number> => (await world.client.workflow.getHandle(partId(world.name, paid)).query(standingQuery)).entries;
    if (!await until(60, async () => await standing() >= instances)) throw new Error("not every instance stands in its part");
    if (withControl) await silentOnes(world, 1, () => isOver);

    // By the key and by a variable in turns, a third of them in the last moment before the end, and the others while nothing stands.
    const messageOf = (at: number): string => `M-${String(at)}`;
    const send = async (at: number): Promise<void> => { const id = ids[at]!; await accepted(world, at % 2 === 0 ? keyedPublicationOf(messageOf(at), paid, keyOf(id)) : publicationOf(messageOf(at), paid, id)); };
    const third = Math.floor(instances / 3);
    const sendings = new Sendings();
    const some = (from: number, to: number): void => { for (let at = from; at < to; at += 1) sendings.send(messageOf(at), () => send(at)); };
    const control = publicationOf("control", paid, orderOfSilent(0));
    if (withControl && what === "everything") { await accepted(world, control); await sleep(60_000); }
    some(0, third);
    await sleep(300);
    const endedMs = Date.now();
    await world.workers.halt(ended, how);
    if (what === "everything") for (const each of ["temporal", "postgresql"]) await docker(how, each);
    if (withControl && what === "instances") sendings.send("control", () => accepted(world, control));
    await sleep(stoodS * 125);
    some(third, 2 * third);
    // A second one with the same key behind some of them.
    const behind = Array.from({ length: Math.min(5, Math.floor(third / 2)) }, (_, at) => 2 * Math.ceil(third / 2) + 2 * at);
    for (const at of behind) sendings.behind(messageOf(at), `second-${String(at)}`, () => accepted(world, keyedPublicationOf(`second-${String(at)}`, paid, keyOf(ids[at]!))));
    await sleep(Math.max(0, endedMs + stoodS * 900 - Date.now()));
    some(2 * third, instances);
    await sleep(Math.max(0, endedMs + stoodS * 1_000 - Date.now()));
    const resumedMs = Date.now();
    if (what === "everything") {
      await docker("start", "postgresql");
      if (!await until(60, async () => { await docker("exec", "postgresql", "pg_isready", "--host", "127.0.0.1", "--username", "temporal"); return true; }, 1_000)) throw new Error("PostgreSQL does not come back");
      await docker("start", "temporal");
      if (!await until(120, async () => { await world.client.workflow.getHandle(partId(world.name, paid)).describe(); return true; }, 1_000)) throw new Error("Temporal does not come back");
    }
    await world.workers.again(ended);
    const backMs = Date.now();
    reading(`${name}: stood for s, and came back in s`, [rounded((resumedMs - endedMs) / 1_000, 0), rounded((backMs - resumedMs) / 1_000, 0)]);

    const [first, second] = [ids.map((_, at) => messageOf(at)), behind.map((at) => `second-${String(at)}`)];
    await until(patienceS, async () => (await endsOf(world, [...first, ...second])).every(({ kind }) => kind !== null), 3_000);
    const [toTake, after] = [await endsOf(world, first), await endsOf(world, second)];
    // Which one stood in the line of its key first, by that line's own history: a pair that came turned is the trial's fault, and one turned later the engine's.
    const lines = await each(behind, 5, async (at) => ({ key: keyOf(ids[at]!), cameTurned: (await lineOf(world, keyOf(ids[at]!)))[0] !== commandWorkflowId(world.name, messageOf(at)) }));
    for (const at of behind) if (toTake[at]?.kind !== "committed") await tellTurned(world, keyOf(ids[at]!), [messageOf(at), `second-${String(at)}`]);
    const wentOn = (await each(ids, 16, async (id) => (await world.client.workflow.getHandle(world.workflowIdOf(id)).describe()).status.name)).filter((status) => status === "COMPLETED").length;
    const longest = silenceMs / 1_000 + 140;
    if (withControl) await until(longest + 60, async () => (await endsOf(world, ["control"])).every(({ kind }) => kind !== null), 3_000);
    const [refused] = withControl ? await endsOf(world, ["control"]) : [];
    const sentMs = withControl ? (await world.client.workflow.getHandle(commandWorkflowId(world.name, "control")).describe()).startTime.getTime() : 0;
    // Time in which everything stood does not count; while only the instances' Workers stood the clock ran on.
    const controlS = refused?.atMs == null ? null : rounded((refused.atMs - sentMs - (what === "everything" ? backMs - endedMs : 0)) / 1_000, 0);
    const unanswered = (await each(world.workers.names, 2, async (worker) => unansweredOf(await logsOf(worker, endedMs)))).flat();
    const row = { toTake, behind: after, instancesEnded: wentOn, control: refused ?? { id: "control", kind: null, code: null, silent: null }, controlS, controlFromTo: [silenceMs / 1_000, longest] as const, stoodS: rounded((resumedMs - endedMs) / 1_000, 0), leastStoodS: stoodS - 10 };
    return { row, numbers: { what, how, messages: kindsOf(toTake), second: kindsOf(after), cameTurned: lines.filter(({ cameTurned }) => cameTurned), instancesEnded: wentOn, control: row.control, controlCountedS: controlS, controlMayBe: row.controlFromTo, stoodS: row.stoodS,
      lastAnswerAfterTheReturnS: rounded((Math.max(...toTake.map(({ atMs }) => atMs ?? Infinity)) - backMs) / 1_000, 1), afterTheReturnMs: spread(toTake.flatMap(({ atMs }) => atMs === null || atMs < backMs ? [] : [atMs - backMs])),
      answeredBeforeTheReturn: toTake.filter(({ atMs }) => atMs !== null && atMs < resumedMs).length, questionsWithoutAnswer: { byTheRooms: unanswered.filter(({ byRoom }) => byRoom).length, byCommands: unanswered.filter(({ byRoom }) => !byRoom).length } } };
  } finally {
    isOver = true;
    await world.close();
  }
}

async function stop(): Promise<void> {
  const [what, how] = [setting("WHAT", "instances") as StopSetup["what"], setting("HOW", "kill") as StopSetup["how"]];
  const name = `V1, ${what === "instances" ? "the instances' Worker" : "everything"} ended by ${how}`;
  await within(name, 1_140, async () => {
    const { row, numbers } = await stopOf(name, { what, how, instances: 60, stoodS: what === "instances" ? 480 : 300, patienceS: 240, withControl: true });
    resultLine(`${name}:`, stopWord(row));
    resultLine(`${name}, its numbers:`, numbers);
  });
}
async function smallStop(): Promise<void> {
  await proves("stops", "SMALL ROUND OF V1", async () => {
    const { row, numbers } = await stopOf("SMALL ROUND, NOT A RESULT", { what: "everything", how: "kill", instances: 12, stoodS: 40, patienceS: 120, withControl: false });
    reading("SMALL ROUND, NOT A RESULT:", numbers);
    fact("Messages that were answered after everything was ended and started again, of 12", row.toTake.filter(({ kind }) => kind !== null).length, (value) => value === 12);
    fact("instances that went on, of 12", row.instancesEnded);
    fact("s for which everything stood", row.stoodS, (value) => value >= 40);
  });
}

// O

/** The commands in the order in which they came into the line of a key, by its history. */
async function lineOf(world: World, key: string): Promise<readonly string[]> {
  const { runs: all } = await readNow(world, keyWorkflowId(world.name, key));
  const events = (await each(all, 1, async ({ runId }) => await eventsOf(world, keyWorkflowId(world.name, key), runId))).flat();
  const wants = events.map((event) => event.workflowExecutionSignaledEventAttributes).filter((signal) => signal?.signalName === "intakeWant");
  return [...new Set(wants.map((signal) => JSON.parse(Buffer.from(signal?.input?.payloads?.[0]?.data as Uint8Array).toString("utf8")) as string))];
}
/** What the history of each Run of a chain says, short enough to be read in the log: who of a turned pair did what, and when. */
async function storyOf(world: World, workflowId: string): Promise<readonly string[]> {
  const { runs: all } = await readNow(world, workflowId);
  return (await each(all, 1, async ({ runId }) => await eventsOf(world, workflowId, runId))).flat().flatMap((event) => {
    const [kind, told] = Object.entries(event).find(([name, value]) => name.endsWith("EventAttributes") && value != null) ?? [];
    if (kind === undefined || kind.startsWith("workflowTask")) return [];
    const { signalName, activityType, workflowExecution } = told as { readonly signalName?: string | null; readonly activityType?: { readonly name?: string | null } | null; readonly workflowExecution?: { readonly workflowId?: string | null } | null };
    const atMs = Number(event.eventTime?.seconds ?? 0) * 1_000 + Math.round((event.eventTime?.nanos ?? 0) / 1e6);
    return [[new Date(atMs).toISOString().slice(11, 23), kind.replace("EventAttributes", ""), signalName, activityType?.name, workflowExecution?.workflowId?.split(":").at(-1)].filter((word) => word != null && word !== "").join(" ")];
  });
}
/** Every turned pair keeps its histories, or nobody can say afterwards who turned it. */
async function tellTurned(world: World, key: string, ids: readonly string[]): Promise<void> {
  for (const workflowId of [keyWorkflowId(world.name, key), ...ids.map((id) => commandWorkflowId(world.name, id))]) reading(`A TURNED PAIR, the history of ${workflowId}:`, await storyOf(world, workflowId).catch((error: unknown) => kindOf(error)));
}
async function order(): Promise<void> {
  await within("O", 720, async () => {
    const world = await World.open("order", "plain", 2, 1, cured);
    try {
      const waits = await world.deploy("waits", await modelsOfIntake.waits());
      const [bursts, atOnce] = [12, 20];
      const ids = Array.from({ length: bursts * atOnce }, (_, at) => `O-${String(at)}`);
      await each(ids, 6, async (id) => await world.start(waits, id));
      const standing = async (): Promise<number> => (await world.client.workflow.getHandle(partId(world.name, paid)).query(standingQuery)).entries;
      if (!await until(60, async () => await standing() >= ids.length)) throw new Error("not every instance stands in its part");
      const isInLine = (at: number): boolean => Math.floor(at / atOnce) % 2 === 0;
      const tookMs: [inLine: number[], left: number[]] = [[], []];
      const ways = ["once", "twice at once", "again behind the second"] as const;
      const others: Promise<unknown>[] = [];
      /** Every third burst of those in the line. */
      const isStanding = (burst: number): boolean => burst % 6 === 2;
      for (let burst = 0; burst < bursts; burst += 1) {
        // While the lines stand still the requests gather at the server, whose order alone counts then.
        const stands = isStanding(burst);
        if (stands) await world.workers.pauseOne("worker-2", true);
        // Twenty pairs at once, as in the stop after which two of five were turned round.
        await each(ids.slice(burst * atOnce, (burst + 1) * atOnce), atOnce, async (id, each) => {
          const at = burst * atOnce + each;
          const send = async (which: "first" | "second"): Promise<unknown> => await (isInLine(at) ? acceptMessage : startCommand)(world.client, world.name, world.name, keyedPublicationOf(`${which}-${String(at)}`, paid, keyOf(id)), true);
          const way = isInLine(at) ? ways[at % ways.length]! : "once";
          for (const which of ["first", "second"] as const) {
            const fromMs = performance.now();
            // Two senders with one identifier: the second Message goes as soon as one of them has heard, and the other may still be on its way into the line.
            if (way === "twice at once" && which === "first") { const sent = [send(which), send(which)]; others.push(Promise.allSettled(sent)); await Promise.any(sent); } else await send(which);
            tookMs[isInLine(at) ? 0 : 1].push(performance.now() - fromMs);
          }
          if (way === "again behind the second") await send("first");
        });
        if (stands) { await sleep(3_000); await world.workers.pauseOne("worker-2", false); }
        await sleep(5_000);
      }
      await Promise.all(others);
      const [first, second] = ["first", "second"].map((which) => ids.map((_, at) => `${which}-${String(at)}`)) as [string[], string[]];
      await until(120, async () => (await endsOf(world, [...first, ...second])).every(({ kind }) => kind !== null), 3_000);
      const [firsts, seconds] = [await endsOf(world, first), await endsOf(world, second)];
      const lines = await each(ids, 8, async (id) => await lineOf(world, keyOf(id)));
      const pairsOf = (inLine: boolean): Pairs & { readonly secondCameFirst: number; readonly turnedAsTheyCame: number } => {
        const those = ids.map((_, at) => at).filter((at) => isInLine(at) === inLine);
        const isTurned = (at: number): boolean => firsts[at]?.kind === "noMatch" && seconds[at]?.kind === "committed";
        const cameTurned = (at: number): boolean => lines[at]?.[0] === commandWorkflowId(world.name, second[at]!);
        return { pairs: those.length, turned: those.filter(isTurned).length, inOrder: those.filter((at) => firsts[at]?.kind === "committed" && seconds[at]?.kind === "noMatch").length,
          secondCameFirst: those.filter(cameTurned).length, turnedAsTheyCame: those.filter((at) => isTurned(at) && cameTurned(at)).length };
      };
      for (const at of ids.keys()) if (isInLine(at) && firsts[at]?.kind !== "committed") await tellTurned(world, keyOf(ids[at]!), [first[at]!, second[at]!]);
      const [inLine, left] = [pairsOf(true), pairsOf(false)];
      resultLine("O, the order of a key with nothing ended:", orderWord(inLine, left));
      resultLine("O, its numbers:", { inLineWhenAccepted: inLine, leftToTheirOwnStep: left, acceptedInMs: { inLine: spread(tookMs[0]), left: spread(tookMs[1]) } });
    } finally { await world.close(); }
  });
}

// V2

interface KillSetup { readonly parts: number; readonly entriesEach: number; readonly afterS: number }
async function killOf(name: string, { parts, entriesEach, afterS }: KillSetup) {
  const world = await World.open("killed", "plain", 2, 1, cured);
  let isOver = false;
  try {
    const { workflow } = world.client;
    const holder = world.workers.names.at(-1)!;
    // One name for each part, so that a Message for it asks this part alone.
    const byPart = new Map<number, string>();
    for (let at = 0; byPart.size < parts; at += 1) { const its = `asked-${String(at)}`; if (!byPart.has(partNumber(its))) byPart.set(partNumber(its), its); }
    const names = [...byPart.values()];
    const sinks = Array.from({ length: 60 }, (_, at) => `hears-${world.name}-${String(at)}`);
    await each(sinks, 10, async (workflowId) => { await workflow.start("runTrialReceiver", { workflowId, taskQueue: `nobody-${world.name}` }); });
    const entryOf = (at: number, number: number): HeldEntry => ({ instance: `order-${String(at)}-${String(number)}`, life: 1, revision: 1, wait: "Paid 1 ", name: names[at]!, key: `key-${String(at)}-${String(number)}`, vars: [["customer", number], ["orderId", number + 1], ["positions", number + 2]] });
    const put = async (at: number, number: number): Promise<void> => {
      await workflow.signalWithStart("runIntakePart", { workflowId: partId(world.name, names[at]!), taskQueue: intakeQueue(world.name), signal: entriesSignal, signalArgs: [{ from: sinks[(at + number) % sinks.length]!, puts: [{ id: number, entry: entryOf(at, number) }], removals: [] }], args: [beginOf()], workflowIdConflictPolicy: "USE_EXISTING" });
    };
    const builtMs = Date.now();
    await each(names, 40, async (_, at) => { for (let number = 0; number < entriesEach; number += 1) await put(at, number); });
    await sleep(10_000);
    const heir = await world.joined("parts", 1);
    await sleep(10_000);
    const homes = await each(names, 16, async (its) => await world.homeOf(partId(world.name, its)).catch(kindOf));
    const held = names.map((_, at) => at).filter((at) => homes[at] === holder);
    const events = await each(held.slice(0, 20), 8, async (at) => (await workflow.getHandle(partId(world.name, names[at]!)).describe()).historyLength);
    reading(`${name}: the parts`, { parts, heldByTheOneThatDies: held.length, builtInS: rounded((Date.now() - builtMs) / 1_000, 0), eventsOfTwentyOfThem: spread(events) });

    const messages: string[] = [];
    const [more, stored] = [new Map<number, number>(), new Map<number, number>()];
    const under = new Set<Promise<unknown>>();
    const follows = (what: Promise<unknown>): void => { const one = what.catch(() => undefined).finally(() => { under.delete(one); }); under.add(one); };
    const sending = (async () => {
      for (const fromMs = Date.now(); !isOver; await sleep(Math.max(0, fromMs + messages.length * 500 - Date.now()))) {
        const at = messages.length * 37 % parts;
        const id = `asks-${String(messages.length)}`;
        messages.push(id);
        follows(accepted(world, messages.length % 2 === 0 ? keyedPublicationOf(id, names[at]!, `nobody-${id}`) : publicationOf(id, names[at]!, "nobody")));
        // Entries go on meanwhile, one a second.
        if (messages.length % 2 === 0) { const to = messages.length * 53 % parts; const number = entriesEach + (more.get(to) ?? 0); more.set(to, number - entriesEach + 1); follows(until(60, async () => { await put(to, number); stored.set(to, (stored.get(to) ?? 0) + 1); return true; }, 1_000)); }
      }
    })();
    await sleep(20_000);
    const killedMs = Date.now();
    await world.workers.halt([holder], "kill");
    const answeredS: (number | null)[] = await each(held, 16, async (at) => {
      let s: number | null = null;
      await until(Math.max(1, (killedMs + Math.max(afterS, 200) * 1_000 - Date.now()) / 1_000), async () => {
        await world.client.withDeadline(Date.now() + 5_000, () => workflow.getHandle(partId(world.name, names[at]!)).query(looksQuery, [{ name: names[at]!, vars: [] }]));
        s = rounded((Date.now() - killedMs) / 1_000, 1);
        return true;
      });
      return s;
    });
    reading(`${name}: seconds from the death to the first answer of each part`, { ...spread(answeredS.map((s) => (s ?? Infinity) * 1_000)), withoutAnswer: answeredS.filter((s) => s === null).length });
    await sleep(Math.max(0, killedMs + afterS * 1_000 - Date.now()));
    isOver = true;
    await sending;
    await Promise.all(under);
    await until(90, async () => (await endsOf(world, messages)).every(({ kind }) => kind !== null), 3_000);
    const ends = await endsOf(world, messages);
    const begun = await each(messages, 16, async (id) => (await workflow.getHandle(commandWorkflowId(world.name, id)).describe()).startTime.getTime());
    const tookMs = ends.flatMap(({ atMs }, at) => atMs === null ? [] : [atMs - begun[at]!]);
    const read = await each(names, 8, async (its) => (await readNow(world, partId(world.name, its))).runs.flatMap(({ tasks }) => tasks));
    const lost = read.flat().filter(({ end }) => end === End.Late);
    const holds = await each(names, 16, async (its) => (await workflow.getHandle(partId(world.name, its)).query(standingQuery)).entries);
    const should = names.map((_, at) => entriesEach + (stored.get(at) ?? 0));
    const row = { held: held.length, answeredS, messages: ends, lostTasks: lost.filter(({ identity }) => identity !== holder).length, entriesMissing: should.reduce((sum, count, at) => sum + Math.max(0, count - holds[at]!), 0) };
    return { row, numbers: { held: held.length, heir, answers: kindsOf(ends), messagesMs: spread(tookMs), messagesSent: ends.length, lostWithTheDeadOne: lost.length - row.lostTasks, lostByTheOther: row.lostTasks, entriesMissing: row.entriesMissing,
      firstAnswerS: spread(answeredS.map((s) => (s ?? Infinity) * 1_000)), refusedEnds: read.flat().filter(({ end }) => end === End.Refused).length, rebuiltFirst: (await eventsOf(world, partId(world.name, names[held[0] ?? 0]!))).length } };
  } finally {
    isOver = true;
    await world.close();
  }
}
async function kill(): Promise<void> {
  await within("V2", 900, async () => {
    const { row, numbers } = await killOf("V2", { parts: 300, entriesEach: 20, afterS: 240 });
    resultLine("V2, a Worker dies that holds 300 parts while they are asked:", killedWord(row));
    resultLine("V2, its numbers:", numbers);
  });
}
async function smallKill(): Promise<void> {
  await proves("killed", "SMALL ROUND OF V2", async () => {
    const { row, numbers } = await killOf("SMALL ROUND, NOT A RESULT", { parts: 30, entriesEach: 6, afterS: 60 });
    reading("SMALL ROUND, NOT A RESULT:", numbers);
    fact("parts of 30 that the Worker that dies held", row.held, (value) => value >= 25);
    fact("parts that answered afterwards", row.answeredS.filter((s) => s !== null).length, (value) => value === row.held);
    fact("Messages with an answer", row.messages.filter(({ kind }) => kind !== null).length, (value) => value >= 60);
    fact("Tasks that the dead one or nobody lost, read from the parts", row.lostTasks, (value) => value >= 0);
  });
}

await runs({ seen, "small-stop": smallStop, stop, order, "small-kill": smallKill, kill }, mode, prepared);
