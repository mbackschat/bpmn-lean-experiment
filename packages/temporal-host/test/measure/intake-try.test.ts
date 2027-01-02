/** PROBE, never merged: the whole protocol of the scalable intake over the stand-in for Temporal, before a real server meets it. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ProcessClient } from "@bpmn-lean/temporal-host/client";

import type { HostConfig, HostSnapshot } from "../../src/host-contract.ts";
import type { CommandOutcome, EntriesMessage, Found, HeldEntry, Look, PartArgs, PartLimits } from "../../src/intake.ts";
import type { EffectResult, JsonValue } from "../../src/port.ts";
import { queryClient } from "../fixtures/query-service.ts";
import { TemporalStandIn, allHandlersFinished, condition, defineSignal, getExternalWorkflowHandle, inOrder, setHandler, type Scheduler } from "../temporal-stand-in.ts";
import { standingIn } from "./slow-rows.ts";
import { completionOf, confirmed, keyOf, keyedPublicationOf, ordinary, paid, publicationOf, startOf, suffixesOf, waiter, type Kind } from "./throughput-model.ts";

Object.assign(process.env, { INTAKE_MOST: "6", INTAKE_REST: "4", INTAKE_PER_SECOND: "1000" });
const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { createRunProcess } = await load("workflow-host") as typeof import("../../src/workflow-host.ts");
const { createHostActivities } = await load("activities") as typeof import("../../src/activities.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../../src/kernel-port.ts");
const { lookOf, populationPort } = await load("population-port") as typeof import("../../src/population-port.ts");
const workflows = await load("intake-workflows") as typeof import("../../src/intake-workflows.ts");
const { Line, Places, createIntakeActivities, createIntakeLocalActivities, createRoomLocalActivities } = await load("intake-activities") as typeof import("../../src/intake-activities.ts");
const { acceptMessage, askForTurn, sendMessage, startCommand } = await load("intake-client") as typeof import("../../src/intake-client.ts");
const { bitOf, partId, partNumber } = await load("intake") as typeof import("../../src/intake.ts");

const config: HostConfig = { scheduling: "durable" as HostConfig["scheduling"], historyEventBudget: null };
const shuffled = (seed: number): Scheduler => {
  let state = seed;
  const next = (below: number): number => { state = (Math.imul(state, 1_103_515_245) + 12_345) >>> 0; return Math.floor(state / 2 ** 32 * below); };
  return { ...inOrder, pick: (open) => { const now = open.flatMap(({ timer }, at) => timer ? [] : [at]); return now.length === 0 ? 0 : now[next(now.length)]!; } };
};

/** A population of its own name, since a Worker process remembers the way to its parts. */
function world(population: string, program: JsonValue, scheduler: Scheduler = inOrder, isCured = false, sharesAsks = false, { limits, signalsOfARun }: { readonly limits?: PartLimits; readonly signalsOfARun?: number } = {}) {
  const temporal = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, populationPort), runIntakePart: workflows.runIntakePart, runIntakeKey: workflows.runIntakeKey, runIntakeCommand: workflows.runIntakeCommand, runIntakeRoom: workflows.runIntakeRoom },
    activities: { ...createHostActivities({ scriptTimeoutMs: 1_000, effects: async () => ({ kind: "success", outputs: [] }) as unknown as EffectResult }),
      ...createIntakeActivities(undefined, sharesAsks, limits), ...createIntakeLocalActivities(), ...createRoomLocalActivities() } as never,
    scheduler, ...signalsOfARun === undefined ? {} : { signalsOfARun },
  });
  const client = temporal.client();
  const processes = new ProcessClient(client, "q");
  const sent = <T>(call: () => Promise<T>): { answer: T | null; error: unknown } => {
    const held: { answer: T | null; error: unknown } = { answer: null, error: null };
    void temporal.as("a client", call).then((value) => { held.answer = value; }, (error: unknown) => { held.error = error; });
    return held;
  };
  const until = (reached?: () => boolean, patient = true): Promise<boolean> => temporal.settle(reached, { patient, limit: 5_000 }).catch((error: unknown) => {
    const moves = temporal.history.filter((label) => !/waited|^(answer of )?result |endedOf|^timer|\bA\b/u.test(label)).slice(0, 90);
    const failures = [...temporal.executions].flatMap(([id, runs]) => runs.flatMap(({ taskFailure }) => taskFailure === null ? [] : [`${id}: ${taskFailure instanceof Error ? String(taskFailure.stack) : String(taskFailure)}`]));
    throw new Error(`failed tasks: ${failures[0] ?? "none"}; the last moves: ${moves.map((label) => label.slice(0, 130)).reduce((all, label) => `${all}\n${label}`)}`, { cause: error });
  });
  return {
    temporal, sent,
    start: (id: string) => sent(() => processes.start({ workflowId: id, program, config, population: { population, deploymentId: 1 }, start: startOf(id) })),
    complete: (id: string, task: string) => sent(() => processes.command(id, completionOf(id, task, 1, []))),
    send: (command: Parameters<typeof sendMessage>[3]): { answer: CommandOutcome | null; error: unknown } => sent(async () => {
      // Whoever hears that it is still being tried asks again under the same identifier.
      for (;;) { const outcome = await sendMessage(client, population, "q", command, isCured); if (outcome.kind !== "pending") return outcome; }
    }),
    /** One sender, who sends each only after the one before it was accepted, and then hears all answers. */
    inTurn: (...commands: readonly Parameters<typeof sendMessage>[3][]) => sent(async () => {
      const accepted: string[] = [];
      for (const command of commands) accepted.push(await acceptMessage(client, population, "q", command, isCured));
      return await Promise.all(accepted.map(async (id) => (await client.workflow.getHandle(id).result() as CommandOutcome).kind));
    }),
    until,
    quiet: () => until(undefined, false),
    waits: (id: string): readonly string[] => {
      const page = temporal.peek(id, "hostView", 0) as { readonly text: string } | undefined;
      return page === undefined ? [] : ((JSON.parse(page.text) as HostSnapshot).view?.openWaits ?? []).map(({ id: { elementId } }) => elementId).sort();
    },
    standing: (id: string) => temporal.peek(id, "intakeStanding") as { readonly entries: number; readonly children: { readonly ids: readonly string[] } | null },
    fine: () => { for (const [id, runs] of temporal.executions) for (const run of runs) assert.equal(run.taskFailure, null, `no Workflow Task of ${id} fails`); },
  };
}

for (const [kind, isCured] of [["message", false], ["message", true], ["plain", false]] as const satisfies (readonly [Kind, boolean])[]) for (const seed of [0, 1, 2, 3]) {
  const population = `ordinary-${kind}-${String(isCured)}-${String(seed)}`;
  test(`an ordinary instance of the kind ${kind} goes its way, ${isCured ? "looks together, " : ""}order ${String(seed)}`, async () => {
    const all = world(population, await ordinary(kind), seed === 0 ? inOrder : shuffled(seed), isCured);
    const begun = all.start("A");
    await all.quiet();
    assert.equal(begun.answer?.outcome, "committed");
    assert.deepEqual(all.waits("A"), ["Approve"]);
    const approved = all.complete("A", "Approve");
    await all.quiet();
    assert.equal(approved.answer?.outcome, "committed");
    if (kind === "message") {
      const nobody = all.send(keyedPublicationOf("m-other", paid, "key-B"));
      await all.quiet();
      assert.equal(nobody.error, null);
      assert.ok(await all.until(() => nobody.answer !== null));
      assert.equal(nobody.answer?.kind, "noMatch");
      const byKey = all.send(keyedPublicationOf("m-key", paid, keyOf("A")));
      assert.ok(await all.until(() => byKey.answer !== null));
      assert.deepEqual([byKey.answer?.kind, byKey.answer?.effort.questions], ["committed", 1]);
      const byVariable = all.send(publicationOf("m-variable", confirmed, "A"));
      assert.ok(await all.until(() => byVariable.answer !== null));
      assert.deepEqual([byVariable.answer?.kind, byVariable.answer?.effort.questions], ["committed", 1]);
      const again = all.send(publicationOf("m-again", confirmed, "A"));
      assert.ok(await all.until(() => again.answer !== null));
      assert.equal(again.answer?.kind, "noMatch");
    }
    assert.ok(await all.until(() => all.waits("A").includes("Ship")), "the Timer fires");
    const shipped = all.complete("A", "Ship");
    await all.until(() => all.temporal.run("A")?.status === "COMPLETED");
    await all.quiet();
    assert.equal(shipped.answer?.outcome, "committed");
    assert.equal(all.temporal.run("A")?.status, "COMPLETED");
    if (kind === "message") {
      assert.deepEqual([paid, confirmed].map((name) => all.standing(partId(population, name)).entries), [0, 0]);
      assert.equal(all.temporal.run(`intake-key:${population}:${keyOf("A")}`)?.status, "COMPLETED");
    }
    console.log(`Events, order ${String(seed)}, ${kind}: ${[...all.temporal.executions].map(([id, runs]) => `${id.slice(0, 40)} ${String(runs.reduce((sum, { info }) => sum + info.historyLength, 0))}`).join("; ")}`);
    all.fine();
  });
}

for (const [isCured, sharesAsks, carries] of [[false, false, false], [true, false, false], [true, true, false], [true, true, true]] as const) for (const seed of [0, 1, 2, 3, 4, 5]) {
  test(`a part that holds too many divides, and each Message still finds its one instance, ${isCured ? "looks together, " : ""}${sharesAsks ? "questions together, " : ""}${carries ? "over many Runs that carry their words, " : ""}order ${String(seed)}`, async () => {
    const population = `crowd-${String(isCured)}-${String(sharesAsks)}-${String(carries)}-${String(seed)}`;
    const all = world(population, await waiter(paid, "Crowd"), seed === 0 ? inOrder : shuffled(seed), isCured, sharesAsks, carries ? { limits: { most: 6, rest: 4, perSecond: 1_000, runEvents: 12, carries } } : {});
    const ids = Array.from({ length: 16 }, (_, at) => `I${String(at)}`);
    const starts = ids.slice(0, 10).map((id) => all.start(id));
    // Some Messages are on their way while the part divides.
    const early = ids.slice(0, 5).map((id) => all.send(keyedPublicationOf(`early-${id}`, paid, keyOf(id))));
    await all.quiet();
    starts.push(...ids.slice(10).map((id) => all.start(id)));
    await all.quiet();
    assert.ok(starts.every(({ answer }) => answer?.outcome === "committed"));
    assert.notEqual(all.standing(partId(population, paid)).children, null, "it divided");
    if (carries) assert.ok((all.temporal.executions.get(partId(population, paid)) ?? []).length >= 3, "it changed its Run");
    await all.until(() => early.every(({ answer }) => answer !== null));
    const reached = new Set(ids.slice(0, 5).filter((_, at) => early[at]!.answer?.kind === "committed"));
    for (const { answer } of early) assert.ok(["committed", "noMatch"].includes(answer?.kind ?? ""), JSON.stringify(answer));
    const late = ids.map((id, at) => [id, at % 2 === 0 ? all.send(keyedPublicationOf(`late-${id}`, paid, keyOf(id))) : all.send(publicationOf(`late-${id}`, paid, id))] as const);
    await all.until(() => late.every(([, { answer }]) => answer !== null));
    for (const [id, { answer }] of late) assert.equal(answer?.kind, reached.has(id) ? "noMatch" : "committed", `${id} ${JSON.stringify(answer)}`);
    await all.quiet();
    for (const id of ids) assert.equal(all.temporal.run(id)?.status, "COMPLETED");
    all.fine();
  });
}

test("a Workflow that waits for its handlers ends only after the Signal that one of them sends is stored", async () => {
  const [ask, answer] = [defineSignal("ask"), defineSignal("answer")];
  const temporal = new TemporalStandIn({ activities: {} as never, scheduler: inOrder, workflows: {
    asked: async () => {
      let isAsked = false;
      setHandler(ask, async () => { isAsked = true; await getExternalWorkflowHandle("asking").signal(answer); });
      await condition(() => isAsked);
      await condition(allHandlersFinished);
    },
    asking: async () => {
      let isAnswered = false;
      setHandler(answer, () => { isAnswered = true; });
      await getExternalWorkflowHandle("asked").signal(ask);
      await condition(() => isAnswered);
    },
  } });
  const started = ["asked", "asking"].map((name) => temporal.as("a client", async () => temporal.client().workflow.start(name, { workflowId: name, taskQueue: "q", args: [] })));
  await temporal.settle(undefined, { patient: false, limit: 1_000 });
  await Promise.all(started);
  assert.deepEqual(["asked", "asking"].map((name) => temporal.run(name)?.status), ["COMPLETED", "COMPLETED"]);
});

test("a look goes only into a question that is sent after it began, and hears the answer to its own", async () => {
  const sent: { readonly names: readonly string[]; readonly answer: (told: null) => void }[] = [];
  const line = new Line((looks) => new Promise((answer) => { sent.push({ names: looks.map(({ name }) => name), answer }); }).then(() => ({ entries: looks.map(({ name }) => [{ name }]) as never, puts: 7 })));
  const soon = Date.now() + 5_000;
  const look = (name: string) => line.look({ name, vars: [] }, soon).then(({ answer }) => answer);
  const first = look("a");
  const [second, third] = [look("b"), look("c")];
  assert.deepEqual(sent.map(({ names }) => names), [["a"]], "the others do not join what is sent");
  sent[0]!.answer(null);
  assert.deepEqual(await first, { entries: [{ name: "a" }], puts: 7 });
  await new Promise(setImmediate);
  assert.deepEqual(sent.map(({ names }) => names), [["a"], ["b", "c"]]);
  sent[1]!.answer(null);
  assert.deepEqual([await second, await third], [{ entries: [{ name: "b" }], puts: 7 }, { entries: [{ name: "c" }], puts: 7 }]);
  const late = line.look({ name: "d", vars: [] }, Date.now() + 20);
  await assert.rejects(late, "it leaves when its time is over");
});

test("one troubled receiver holds four places at most, and who leaves the line gives none away", async () => {
  const places = new Places(16, 4);
  let [silent, others] = [0, 0];
  const never = new Promise<void>(() => undefined);
  const stuck = Array.from({ length: 150 }, () => places.with("silent", Date.now() + 50, async () => { silent += 1; await never; }).catch(() => "gave up"));
  await Promise.all(Array.from({ length: 200 }, (_, at) => places.with(`other ${String(at)}`, Date.now() + 5_000, async () => { others += 1; await new Promise(setImmediate); })));
  assert.deepEqual([silent, others], [4, 200]);
  await Promise.race([Promise.all(stuck.slice(4)), new Promise((resolve) => { setTimeout(resolve, 500); })]);
  let more = 0;
  const held = Array.from({ length: 20 }, (_, at) => places.with(`later ${String(at)}`, Date.now() + 100, async () => { more += 1; await never; }).catch(() => "gave up"));
  await Promise.all(held.slice(12));
  assert.equal(more, 12, "the twelve places that the silent one does not hold are all there");
});

test("64 pairs of Message names have 128 parts", () => {
  const suffixes = suffixesOf(64, partNumber);
  assert.equal(suffixes.length, 64);
  assert.equal(new Set([paid, confirmed].flatMap((name) => suffixes.map((suffix) => partNumber(name + suffix)))).size, 128);
});

test("commands share a question to an instance, go to the room of a silent one at once, and ask it again only when the room says that it is back", async () => {
  const look: Look = { name: paid, vars: [] };
  const part = partId("silence", paid);
  const entry: HeldEntry = { instance: "silent", life: 1, revision: 1, wait: "Waits 1 ", name: paid, key: null, vars: null };
  let [isSilent, questions, mostAtOnce] = [true, 0, 0];
  const activities = createIntakeActivities(queryClient(async (id, name, args) => {
    if (id === part) return { entries: (args[0] as readonly Look[]).map(() => [entry]) };
    assert.deepEqual([id, name], ["silent", "intakeAskTogether"]);
    questions += 1;
    const asks = args[0] as readonly unknown[];
    mostAtOnce = Math.max(mostAtOnce, asks.length);
    await new Promise((resolve) => { setTimeout(resolve, 20); });
    if (isSilent) throw Object.assign(new Error("busy"), { code: 8 });
    return asks.map(() => ({ kind: "waits", life: 1, revision: 1, waits: [["Waits 1 ", 1]], accepts: [] }));
  }), true);
  const find = (back?: string): Promise<Found> => activities.findReceivers({ ...back === undefined ? {} : { back }, population: "silence", command: populationPort.decodeCommand("publish", publicationOf("m", paid, "nobody")).command, look, turn: null, search: "s" });
  const some = await Promise.all(Array.from({ length: 30 }, () => find()));
  assert.deepEqual([...new Set(some.map(({ kind }) => kind))], ["later"], "silence is never a no");
  assert.ok(questions < 25, `one command's questions, not those of 30: ${String(questions)}`);
  const before = questions;
  const beganMs = Date.now();
  const met = await find();
  assert.deepEqual([met.kind, met.kind === "later" && met.effort.metSilent, questions], ["later", 1, before]);
  assert.ok(Date.now() - beganMs < 500);
  isSilent = false;
  await new Promise((resolve) => { setTimeout(resolve, 1_100); });
  // Only the room asks a silent one, or each Worker process would do so beside it.
  assert.deepEqual([(await find()).kind, questions], ["later", before]);
  assert.equal((await find("silent")).kind, "none");
  const last = await Promise.all(Array.from({ length: 10 }, () => find()));
  assert.deepEqual([...new Set(last.map(({ kind }) => kind))], ["none"]);
  assert.ok(mostAtOnce >= 8, `they share: ${String(mostAtOnce)}`);
});

/** One name whose part is a signpost to two halves, the right one answering first. `happens` has the odd moments between its answer and the left one's, and the even ones between two looks. */
function halves(population: string, happens: (moment: number, say: { readonly begins: (side: 0 | 1, instance: string) => void; readonly ends: (instance: string) => void }) => void) {
  const held = [new Map<string, HeldEntry>(), new Map<string, HeldEntry>()] as const;
  const [puts, looks] = [[0, 0], [0, 0]];
  // A Worker process remembers a part by its name.
  const [left, right] = [`${population} left`, `${population} right`] as const;
  const say = {
    begins: (side: 0 | 1, instance: string): void => { puts[side]! += 1; held[side].set(instance, { instance, life: 1, revision: 1, wait: "Waits 1 ", name: paid, key: null, vars: null }); },
    ends: (instance: string): void => { for (const side of held) side.delete(instance); },
  };
  const activities = createIntakeActivities(queryClient(async (id, _name, args) => {
    if (id === partId(population, paid)) return { children: { bit: 32, ids: [left, right] } };
    // Whoever is asked is somebody who waited, and says so with a code of its own.
    if (id !== left && id !== right) return (args[0] as readonly unknown[]).map(() => ({ kind: "refused", code: `found ${id}` }));
    const side = id === left ? 0 : 1;
    const look = looks[side]! += 1;
    if (side === 1 && look > 1) happens(2 * look - 2, say);
    if (side === 0) { while (looks[1]! < look) await new Promise(setImmediate); await new Promise(setImmediate); happens(2 * look - 1, say); }
    return { puts: puts[side], entries: (args[0] as readonly Look[]).map(() => [...held[side].values()]) };
  }), true);
  const publication = populationPort.decodeCommand("publish", publicationOf("m", paid, "nobody")).command;
  return { say, looks, find: (look: Look = { name: paid, vars: [] }): Promise<Found> => activities.findReceivers({ population, command: publication, look, turn: null, search: "s" }) };
}
const foundBy = (found: Found): string => found.kind === "refused" ? found.code : found.kind;

test("the senders of the trial keep their rate and take back what they put, and the part holds what is left", async () => {
  const trial = await load("intake-trial-workflows") as typeof import("../../src/intake-trial-workflows.ts");
  const temporal = new TemporalStandIn({ workflows: { runIntakePart: workflows.runIntakePart as never, runTrialFeeds: trial.runTrialFeeds as never, runTrialReceiver: trial.runTrialReceiver as never }, activities: createIntakeActivities(undefined, false) as never, scheduler: inOrder });
  const begin = (type: string, workflowId: string, args: unknown): void => { void temporal.as("a client", async () => temporal.client().workflow.start(type, { workflowId, taskQueue: "q", args: [args] as never })); };
  const limits = { most: 700, rest: 500, perSecond: 1_000, runEvents: 250, carries: true, bytesAnEvent: 1_200, settleMs: 1_000 };
  begin("runIntakePart", "busy", { limits, bit: -1, entries: [], children: null, nextId: 0, cleared: 0 } satisfies PartArgs);
  const beginsMs = temporal.now + 1_000;
  for (let first = 0; first < 6; first += 1) { begin("runTrialReceiver", `hears-${String(first)}`, null); begin("runTrialFeeds", `feeds-${String(first)}`, { part: "busy", name: paid, listener: `hears-${String(first)}`, first, of: 6, perSecond: 10, beginsMs, keeps: 2 }); }
  await temporal.settle(() => temporal.now >= beginsMs + 30_000, { patient: true, limit: 50_000 });
  const puts = (temporal.executions.get("busy") ?? []).reduce((sum, { signaled }) => sum + signaled.filter(({ args }) => ((args[0] as EntriesMessage | undefined)?.puts.length ?? 0) > 0).length, 0);
  assert.ok(puts >= 299 && puts <= 301, `ten a second for half a minute: ${String(puts)}`);
  const held = () => (temporal.peek("busy", "intakeStanding") as { readonly entries: number }).entries;
  assert.ok(held() >= 12 && held() <= 18, `two rounds of six, and those half-way: ${String(held())}`);
  for (let first = 0; first < 6; first += 1) void temporal.as("a client", async () => temporal.client().workflow.getHandle(`feeds-${String(first)}`).signal("trialGo"));
  await temporal.settle(undefined, { patient: false, limit: 50_000 });
  for (let first = 0; first < 6; first += 1) assert.ok((temporal.executions.get(`hears-${String(first)}`)?.[0]?.signaled.length ?? 0) >= 45);
  for (const [id, runs] of temporal.executions) for (const run of runs) assert.equal(run.taskFailure, null, `no Workflow Task of ${id} fails`);
});

test("a Message finds who waits in one half of a divided part as somebody in the other half ends between the two answers", async () => {
  const all = halves("passes-on", (moment, { begins, ends }) => { if (moment === 1) { begins(1, "Y"); ends("X"); } });
  all.say.begins(0, "X");
  assert.equal(foundBy(await all.find()), "found Y");
});

test("it looks until nothing came between two looks, since a wait may be shorter than a look", async () => {
  // Each begins where nobody looks at that moment, before the one before it ends.
  const all = halves("short-waits", (moment, { begins, ends }) => { if (moment <= 5) { begins(moment % 2 === 1 ? 1 : 0, `W${String(moment)}`); ends(`W${String(moment - 1)}`); } });
  all.say.begins(0, "W0");
  assert.equal(foundBy(await all.find()), "found W5");
  assert.deepEqual(all.looks, [4, 4]);
});

test("where nobody waits the second look of both halves is the last, and where entries never stop it ends after five more", async () => {
  const quiet = halves("quiet", () => undefined);
  assert.equal(foundBy(await quiet.find()), "none");
  assert.deepEqual(quiet.looks, [2, 2]);
  const busy = halves("busy", (moment, { begins, ends }) => { begins(1, `B${String(moment)}`); ends(`B${String(moment)}`); });
  assert.equal(foundBy(await busy.find()), "none");
  assert.deepEqual(busy.looks, [6, 6]);
});

test("a part begins a new Run at the number of Events that is set, and its count and entries go along", async () => {
  const all = world("short-runs", await waiter(paid, "Short"));
  const id = partId("short-runs", paid);
  const limits = { most: 700, rest: 500, perSecond: 1_000, runEvents: 12 };
  const send = (at: number) => all.sent(async () => all.temporal.client().workflow.signalWithStart("runIntakePart", { workflowId: id, taskQueue: "q", signal: "intakeEntries",
    signalArgs: [{ from: "nobody", removals: [], puts: [{ id: at, entry: { instance: `I${String(at)}`, revision: 1, wait: "Waits 1 ", name: paid, key: null, vars: null } }] }],
    args: [{ limits, bit: -1, entries: [], children: null, nextId: 0, cleared: 0 }], workflowIdReusePolicy: "REJECT_DUPLICATE", workflowIdConflictPolicy: "USE_EXISTING" }));
  for (let at = 0; at < 40; at += 1) { const sent = send(at); await all.quiet(); assert.equal(sent.error, null); }
  const runs = all.temporal.executions.get(id) ?? [];
  assert.ok(runs.length >= 3, `it changed its Run: ${JSON.stringify(runs.map(({ status, info }) => [status, info.historyLength]))}`);
  assert.equal(all.standing(id).entries, 40);
  assert.equal((all.temporal.peek(id, "intakeLook", { name: paid, vars: [] }) as { readonly puts: number }).puts, 40, "a look sees what came to the Runs before");
  all.fine();
});

const sizeOf = (value: unknown): number => Buffer.byteLength(JSON.stringify(value ?? null));
/** What a client tells comes at once, and what a Workflow sends is stored only when nothing else is left: words are always under way. */
const wordsLast: Scheduler = { ...inOrder, pick: (open) => {
  const rank = ({ actor, timer }: (typeof open)[number]): number => timer ? 3 : actor.startsWith("Signals of ") ? 2 : actor.startsWith("task ") ? 0 : 1;
  const least = Math.min(...open.map(rank));
  return open.findIndex((move) => rank(move) === least);
} };
/** A part over the stand-in, and everything that it tells to others, in the order in which Temporal stored it. */
function partAlone(name: string, scheduler: Scheduler, given: Partial<PartArgs>, signalsOfARun?: number) {
  const heard: { readonly to: string; readonly ids: readonly number[] }[] = [];
  const passed: { readonly to: string; readonly message: EntriesMessage }[] = [];
  const listener = (to: string) => async (): Promise<void> => {
    setHandler(defineSignal<[readonly number[]]>("intakeStored"), (ids) => { heard.push({ to, ids: ids as readonly number[] }); });
    setHandler(defineSignal<[EntriesMessage]>("intakeEntries"), (message) => { passed.push({ to, message: message as EntriesMessage }); });
    await condition(() => false);
  };
  const others = ["I0", "I1", "I2", "I3", "I4", "left", "right"];
  const temporal = new TemporalStandIn({ workflows: { runIntakePart: workflows.runIntakePart as never, ...Object.fromEntries(others.map((id) => [`listens as ${id}`, listener(id)])) }, activities: createIntakeActivities(undefined, false, given.limits) as never, scheduler, ...signalsOfARun === undefined ? {} : { signalsOfARun } });
  const sent: Promise<unknown>[] = [];
  const begin = (type: string, id: string, args: readonly unknown[]): void => {
    sent.push(temporal.as("a client", async () => temporal.client().workflow.start(type, { workflowId: id, taskQueue: "q", args: args as never })));
  };
  const args: PartArgs = { limits: { most: 700, rest: 500, perSecond: 1_000, runEvents: 30 }, bit: -1, entries: [], children: null, nextId: 0, cleared: 0, ...given };
  return {
    temporal, heard, passed,
    begin: async (): Promise<void> => { for (const id of others) begin(`listens as ${id}`, id, []); begin("runIntakePart", name, [args]); await temporal.settle(undefined, { patient: false, limit: 5_000 }); },
    tell: (message: EntriesMessage): void => { sent.push(temporal.as("a client", async () => temporal.client().workflow.getHandle(name).signal("intakeEntries", message))); },
    settled: async (): Promise<void> => { await temporal.settle(undefined, { patient: false, limit: 20_000 }); await Promise.all(sent); },
    runs: () => (temporal.executions.get(name) ?? []).map(({ info }) => info.historyLength),
    standing: () => temporal.peek(name, "intakeStanding") as { readonly entries: number; readonly isBusy: boolean },
    fine: (): void => { for (const [id, runs] of temporal.executions) for (const run of runs) assert.equal(run.taskFailure, null, `no Workflow Task of ${id} fails`); },
  };
}
const held = (at: number): HeldEntry => ({ instance: `I${String(at % 5)}`, life: 1, revision: at + 1, wait: `Waits ${String(at)} `, name: paid, key: null, vars: null });
const putOf = (at: number): EntriesMessage => ({ from: `I${String(at % 5)}`, puts: [{ id: at, entry: held(at) }], removals: [] });

test("a part whose words are always under way still ends its Run at the line, and says again what nobody may have heard", async () => {
  const part = partAlone("carries", wordsLast, { limits: { most: 700, rest: 500, perSecond: 1_000, runEvents: 30, carries: true } });
  await part.begin();
  for (let at = 0; at < 60; at += 1) part.tell(putOf(at));
  await part.settled();
  const ended = part.runs().slice(0, -1);
  assert.ok(ended.length >= 3, `it changed its Run: ${JSON.stringify(part.runs())}`);
  // Five receivers: a Run begins with at most five words, which count twice each and do not bring its end nearer.
  assert.ok(Math.max(...ended) <= 30 + 2 * 5 + 10, `no Run grows far beyond its line: ${JSON.stringify(part.runs())}`);
  for (let at = 0; at < 60; at += 1) assert.ok(part.heard.some(({ to, ids }) => to === `I${String(at % 5)}` && ids.includes(at)), `the word for ${String(at)}`);
  for (const { ids } of part.heard) assert.equal(new Set(ids).size, ids.length, "no word stands twice in one Signal");
  assert.deepEqual([part.standing().entries, part.standing().isBusy], [60, false]);
  part.fine();
});

test("a Run of a part is as short as what it holds allows, since a refused end has a Worker read all of it again", async () => {
  const lengths = async (name: string, entries: readonly HeldEntry[]): Promise<number> => {
    const part = partAlone(name, inOrder, { limits: { most: 700, rest: 500, perSecond: 100_000, runEvents: 40, bytesAnEvent: 1_200, carries: true }, entries });
    await part.begin();
    for (let at = 1_000; at < 1_060; at += 1) { part.tell(putOf(at)); await part.settled(); }
    assert.ok(part.runs().length >= 3, JSON.stringify(part.runs()));
    part.fine();
    return Math.min(...part.runs().slice(0, -1));
  };
  const [little, much] = [await lengths("holds-little", []), await lengths("holds-much", Array.from({ length: 500 }, (_, at) => held(at)))];
  const moreEvents = Math.floor(sizeOf(Array.from({ length: 500 }, (_, at) => held(at))) / 1_200);
  assert.ok(moreEvents > 20 && little >= 40 && little <= 52, `${String(little)} Events, ${String(moreEvents)} more`);
  assert.ok(much >= 40 + moreEvents && much <= 40 + moreEvents + 15, `${String(much)} Events for ${String(moreEvents)} more`);
});

/** Here a word is stored only when nothing is left but time that passes, and with `isStuck` only after that. */
const slowWords = (isStuck: boolean): Scheduler => ({ ...inOrder, pick: (open) => {
  const rank = ({ actor, timer }: (typeof open)[number]): number => timer ? 3 : actor.startsWith("Signals of ") ? isStuck ? 4 : 2 : actor.startsWith("task ") ? 0 : 1;
  const least = Math.min(...open.map(rank));
  return open.findIndex((move) => rank(move) === least);
} });
for (const [what, isStuck] of [["on their way", false], ["stuck", true]] as const) {
  test(`a Run that must end first lets its words arrive, each of which would refuse its end, but a second at most: ${what}`, async () => {
    const part = partAlone(`settles-${String(isStuck)}`, slowWords(isStuck), { limits: { most: 700, rest: 500, perSecond: 100_000, runEvents: 20, settleMs: 1_000, carries: true } });
    await part.begin();
    for (let at = 0; at < 60; at += 1) part.tell(putOf(at));
    const beganMs = part.temporal.now;
    if (isStuck) { await part.temporal.settle(() => part.runs().length >= 2, { patient: true, limit: 20_000 }); assert.equal(part.temporal.now - beganMs, 1_000); }
    await part.settled();
    const begun = (part.temporal.executions.get(`settles-${String(isStuck)}`) ?? []).slice(1).map(({ args }) => args as PartArgs);
    assert.ok(begun.length >= 1, JSON.stringify(part.runs()));
    const ids = part.heard.flatMap((each) => each.ids);
    for (let at = 0; at < 60; at += 1) assert.ok(ids.includes(at), `the word for ${String(at)}`);
    const handedOn = begun[0]?.owed?.words.flatMap(([, each]) => each) ?? [];
    assert.equal(handedOn.includes(0), isStuck, `the first word was under way as the Run had to end: ${JSON.stringify(handedOn.slice(0, 20))}`);
    assert.equal((part.temporal.peek(`settles-${String(isStuck)}`, "intakeLook", { name: paid, vars: [] }) as { readonly puts: number }).puts, 60);
    part.fine();
  });
}

test("a Run that begins with more words than its line allows Events comes to its end all the same", async () => {
  const words = Array.from({ length: 5 }, (_, at) => [`I${String(at)}`, Array.from({ length: 300 }, (_id, id) => 10_000 + id)] as const);
  const part = partAlone("full", wordsLast, { limits: { most: 700, rest: 500, perSecond: 1_000, runEvents: 6, carries: true }, owed: { words, passes: [] } });
  await part.begin();
  for (let at = 0; at < 20; at += 1) { part.tell(putOf(at)); if (at % 4 === 3) await part.settled(); }
  await part.settled();
  for (const [to, ids] of words) assert.deepEqual([...new Set(part.heard.filter((each) => each.to === to).flatMap((each) => each.ids.filter((id) => id >= 10_000)))].sort((left, right) => left - right), ids, to);
  // A Run ends only as a Signal comes, so that none ends for the sake of the words it began with.
  assert.ok(part.runs().length <= 20 + 1, JSON.stringify(part.runs()));
  part.fine();
});

for (const seed of [1, 2, 3, 4, 5, 6]) {
  test(`a signpost passes each entry on over its changes of Run, and says it again only in the same order, order ${String(seed)}`, async () => {
    const part = partAlone("signpost", shuffled(seed), { limits: { most: 700, rest: 500, perSecond: 1_000, runEvents: 30, carries: true }, children: { bit: 32, ids: ["left", "right"] } });
    await part.begin();
    const told: EntriesMessage[] = Array.from({ length: 60 }, (_, at) => at % 2 === 0 ? putOf(at) : { from: `I${String((at - 1) % 5)}`, puts: [], removals: [{ ...held(at - 1), revision: 1_000 + at }] });
    for (const message of told) { part.tell(message); if (seed % 2 === 0) await part.settled(); }
    await part.settled();
    assert.ok(part.runs().length >= 2, `it changed its Run: ${JSON.stringify(part.runs())}`);
    for (let at = 0; at < 60; at += 2) {
      const its = part.passed.flatMap(({ message }) => [...message.puts.filter(({ entry }) => entry.wait === held(at).wait).map(() => "put"), ...message.removals.filter(({ wait }) => wait === held(at).wait).map(() => "removal")]);
      assert.deepEqual([...new Set(its)].sort(), ["put", "removal"], `entry ${String(at)}: ${JSON.stringify(its)}`);
      // Said again with what came behind it, so that the removal has the last word where it came last.
      if (seed % 2 === 0) assert.equal(its.at(-1), "removal", `entry ${String(at)}: ${JSON.stringify(its)}`);
    }
    if (seed % 2 === 0) for (let at = 0; at < 60; at += 2) {
      const order = part.passed.findIndex(({ message }) => message.puts.some(({ entry }) => entry.wait === held(at).wait));
      assert.ok(order <= part.passed.findIndex(({ message }) => message.removals.some(({ wait }) => wait === held(at).wait)), `the put of ${String(at)} goes first`);
    }
    part.fine();
  });
}

test("a part divides although entries come without end, and each is said to be stored by who holds it", async () => {
  // Three other things happen for each that a client does, so that there is no moment without a word under way while entries come.
  let turn = 0;
  const steady: Scheduler = { ...inOrder, pick: (open) => {
    turn += 1;
    const rank = ({ actor, timer }: (typeof open)[number]): number => timer ? 3 : actor.startsWith("task ") ? 0 : (actor === "a client") === (turn % 4 === 1) ? 1 : 2;
    const least = Math.min(...open.map(rank));
    return open.findIndex((move) => rank(move) === least);
  } };
  const part = partAlone("steady", steady, { limits: { most: 20, rest: 10, perSecond: 1_000, runEvents: 60, carries: true } });
  await part.begin();
  // Each with a key of its own, by which the part can divide.
  for (let at = 0; at < 150; at += 1) part.tell({ ...putOf(at), puts: [{ id: at, entry: { ...held(at), key: String(at) } }] });
  const children = (): readonly string[] => (part.temporal.peek("steady", "intakeStanding") as { readonly children: { readonly ids: readonly string[] } | null } | undefined)?.children?.ids ?? [];
  await part.temporal.settle(() => children().length > 0, { patient: false, limit: 20_000 });
  const taken = (part.temporal.executions.get("steady") ?? []).reduce((sum, { signaled }) => sum + signaled.filter(({ name }) => name === "intakeEntries").length, 0);
  assert.ok(children().length > 0 && taken < 120, `it divided after ${String(taken)} of 150 entries`);
  await part.settled();
  for (let at = 0; at < 150; at += 1) assert.ok(part.heard.some(({ to, ids }) => to === `I${String(at % 5)}` && ids.includes(at)), `the word for ${String(at)}`);
  const below = (id: string): number => { const { entries, children: its } = part.temporal.peek(id, "intakeStanding") as { readonly entries: number; readonly children: { readonly ids: readonly string[] } | null }; return its === null ? entries : its.ids.reduce((sum, each) => sum + below(each), 0); };
  assert.equal(below("steady"), 150);
  part.fine();
});

test("a word to a receiver whose Run takes no Signal more is said again and never dropped", async () => {
  const part = partAlone("no room", inOrder, { limits: { most: 700, rest: 500, perSecond: 1_000, runEvents: 30, carries: true } }, 12);
  await part.begin();
  // Each of the five hears at most twelve Signals; what goes together counts once.
  for (let at = 0; at < 10; at += 1) { part.tell(putOf(at)); await part.settled(); }
  const full = part.temporal.run("I0")!;
  while (full.signaled.length < 12) part.temporal.signal(full, "intakeStored", [[-1]]);
  part.tell(putOf(10));
  await part.settled();
  assert.ok(!part.heard.some(({ ids }) => ids.includes(10)));
  assert.equal(part.standing().isBusy, true, "it knows that the word is owed");
  full.signaled.length = 0;
  await part.temporal.settle(() => part.heard.some(({ ids }) => ids.includes(10)), { patient: true, limit: 1_000 });
  assert.ok(part.heard.some(({ ids }) => ids.includes(10)), "once there is room it is said");
  part.fine();
});

test("a Message to an instance without room is refused and never told that the instance has ended", async () => {
  const population = "no-room";
  const all = world(population, await waiter(paid, "Crowd"), inOrder, true, true);
  const begun = all.start("A");
  await all.quiet();
  assert.equal(begun.answer?.outcome, "committed");
  const run = all.temporal.run("A")!;
  while (run.signaled.length < 10_000) run.signaled.push({ name: "filled", args: [], heard: true });
  const message = all.send(keyedPublicationOf("m", paid, keyOf("A")));
  await all.until(() => message.answer !== null);
  assert.deepEqual([message.answer?.kind, message.answer?.code], ["refused", "no-room"]);
  run.signaled.length = 0;
  const again = all.send(keyedPublicationOf("m-2", paid, keyOf("A")));
  await all.until(() => again.answer !== null);
  assert.equal(again.answer?.kind, "committed");
  all.fine();
});

test("a stop of an hour does not count as time in which an instance had no room", async () => {
  const population = "no-room-in-a-stop";
  const all = world(population, await waiter(paid, "Crowd"), inOrder, true, true);
  all.start("A");
  await all.quiet();
  const run = all.temporal.run("A")!;
  while (run.signaled.length < 10_000) run.signaled.push({ name: "filled", args: [], heard: true });
  const message = all.send(keyedPublicationOf("m", paid, keyOf("A")));
  const beganMs = all.temporal.now;
  await all.until(() => all.temporal.now > beganMs + 60_000);
  all.temporal.now += 3_600_000;
  const resumedMs = all.temporal.now;
  await all.until(() => message.answer !== null || all.temporal.now > resumedMs + 60_000);
  const meanwhile = message.answer;
  assert.equal(meanwhile, null, "it is still tried");
  run.signaled.length = 0;
  await all.until(() => message.answer !== null);
  assert.equal(message.answer?.kind, "committed");
  all.fine();
});

/** What the command `held` asks for by a step of its own comes as late as it can, as where its Worker has much to do. */
const late = (held: string, then: Scheduler): Scheduler => ({ ...then, pick: (open) => {
  const others = open.filter(({ timer, label }) => !timer && !(label.includes("askForTurn") && label.includes(held)));
  return others.length === 0 ? then.pick(open) : open.indexOf(others[then.pick(others)]!);
} });
for (const seed of [0, 1, 2, 3]) {
  const order = (held: string): Scheduler => late(held, seed === 0 ? inOrder : shuffled(seed));
  test(`Messages with one key take their turns as they were accepted, though the first one's own step comes last, order ${String(seed)}`, async () => {
    const all = world(`turns-${String(seed)}`, await waiter(paid, "Crowd"), order("first"), true, true);
    all.start("A");
    await all.quiet();
    const heard = all.inTurn(...["first", "second", "third"].map((id) => keyedPublicationOf(id, paid, keyOf("A"))));
    assert.ok(await all.until(() => heard.answer !== null));
    assert.deepEqual(heard.answer, ["committed", "noMatch", "noMatch"]);
    all.fine();
  });
  test(`of two Messages with one key for two waits of one instance none is lost, order ${String(seed)}`, async () => {
    const all = world(`two-waits-${String(seed)}`, await ordinary("message"), order("m-paid"), true, true);
    all.start("A");
    await all.quiet();
    all.complete("A", "Approve");
    await all.quiet();
    const heard = all.inTurn(keyedPublicationOf("m-paid", paid, keyOf("A")), keyedPublicationOf("m-confirmed", confirmed, keyOf("A")));
    assert.ok(await all.until(() => heard.answer !== null));
    assert.deepEqual(heard.answer, ["committed", "committed"]);
    all.fine();
  });
}

test("order is promised for one business key alone: a Message that finds its instance by a variable and was accepted first may come after one with the key", async () => {
  const population = "two-ways";
  const held: Scheduler = { ...inOrder, pick: (open) => { const others = open.filter(({ timer, label }) => !timer && !label.includes("by-variable")); return others.length === 0 ? inOrder.pick(open) : open.indexOf(others[0]!); } };
  const all = world(population, await waiter(paid, "Crowd"), held, true, true);
  all.start("A");
  await all.quiet();
  const keyed = keyedPublicationOf("by-key", paid, keyOf("A"));
  const both = { ...keyed, criteria: [keyed, publicationOf("by-key", paid, "A")].flatMap((each) => each["criteria"] as readonly JsonValue[]) };
  const turns = [publicationOf("by-variable", paid, "A"), both].map((message) => lookOf(populationPort.decodeCommand("publish", message).command)?.key ?? null);
  assert.deepEqual(turns, [null, keyOf("A")], "a Message stands in one line at most, that of its business key");
  const accepted = all.sent(() => acceptMessage(all.temporal.client(), population, "q", publicationOf("by-variable", paid, "A"), true));
  await all.until(() => accepted.answer !== null);
  const second = all.send(both);
  await all.until(() => second.answer !== null);
  const first = all.send(publicationOf("by-variable", paid, "A"));
  await all.until(() => first.answer !== null);
  assert.deepEqual([first.answer?.kind, second.answer?.kind], ["noMatch", "committed"]);
  all.fine();
});

test("whether a Message whose way into the line failed is accepted nobody knows, its repeat brings it there, and a repeat after the end opens nothing", async () => {
  const population = "line-fails";
  const all = world(population, await waiter(paid, "Crowd"), inOrder, true, true);
  all.start("A");
  await all.quiet();
  const client = all.temporal.client();
  let fails = true;
  const workflow = new Proxy(client.workflow, { get: (of, name) => name === "signalWithStart" && fails ? async () => { throw new Error("the server is away"); } : Reflect.get(of, name) as unknown });
  const accept = (id: string) => all.sent(() => acceptMessage({ ...client, workflow } as never, population, "q", keyedPublicationOf(id, paid, keyOf("A")), true));
  const [failed] = [accept("first"), await all.until(undefined, false)];
  assert.match(String(failed.error), /unknown whether it is accepted.*same identifier/u);
  // It was begun and may act at any time, so "not accepted" would be untrue.
  assert.equal(all.temporal.run(`intake-command:${population}:first`)?.status, "RUNNING");
  const told = all.sent(() => sendMessage({ ...client, workflow } as never, population, "q", keyedPublicationOf("first", paid, keyOf("A")), true));
  await all.until(() => told.answer !== null || told.error !== null, false);
  assert.deepEqual([told.answer?.kind, told.answer?.code], ["unknown", "send-again"]);
  fails = false;
  const repeated = accept("first");
  await all.until(() => repeated.answer !== null);
  const second = accept("second");
  await all.until(() => second.answer !== null);
  await all.quiet();
  const heard = all.sent(async () => await Promise.all(["first", "second"].map(async (id) => (await client.workflow.getHandle(`intake-command:${population}:${id}`).result() as CommandOutcome).kind)));
  await all.until(() => heard.answer !== null);
  assert.deepEqual(heard.answer, ["committed", "noMatch"]);
  const keys = (): number | undefined => all.temporal.executions.get(`intake-key:${population}:${keyOf("A")}`)?.length;
  const before = keys();
  const late = accept("first");
  await all.quiet();
  assert.deepEqual([late.error, keys()], [null, before]);
  all.fine();
});

for (const dies of ["before the line", "in the line", "with the turn"] as const) test(`a sender that dies, or a command that is ended, ${dies}, holds up the next Message of its key for a minute or so at most`, async () => {
  const population = `dies-${dies.replaceAll(" ", "-")}`;
  const all = world(population, await waiter(paid, "Crowd"), inOrder, true, true);
  all.start("A");
  await all.quiet();
  const client = all.temporal.client();
  const message = (id: string) => keyedPublicationOf(id, paid, keyOf("A"));
  const command = (id: string): string => `intake-command:${population}:${id}`;
  const key = `intake-key:${population}:${keyOf("A")}`;
  const fromMs = all.temporal.now;
  if (dies === "before the line") {
    // It was never accepted. The command goes on by itself, so whoever repeats it hears its answer.
    const begun = all.sent(() => startCommand(client, population, "q", message("first"), true));
    await all.until(() => begun.answer !== null);
    const second = all.send(message("second"));
    await all.until(() => second.answer !== null);
    const first = all.send(message("first"));
    await all.until(() => first.answer !== null);
    assert.deepEqual([first.answer?.kind, second.answer?.kind].sort(), ["committed", "noMatch"]);
  } else {
    // Its name stands in the line and no command of that name runs, as after an end from outside; nobody else holds the key.
    const names = dies === "in the line" ? ["second", "gone", "third"] : ["gone", "second", "third"];
    for (const id of names) {
      const told = id === "gone" ? all.sent(() => askForTurn(client, "q", population, keyOf("A"), command(id))) : all.sent(() => acceptMessage(client, population, "q", message(id), true));
      await all.until(() => told.answer !== null || told.error !== null || (id === "gone" && all.temporal.run(key) !== undefined));
    }
    const last = all.send(message("third"));
    await all.until(() => last.answer !== null);
    assert.equal(last.answer?.kind, "noMatch");
  }
  assert.ok(all.temporal.now - fromMs <= 75_000, `it took ${String((all.temporal.now - fromMs) / 1_000)} s`);
  await all.quiet();
  assert.equal(all.temporal.run(key)?.status, "COMPLETED", "and the line ends");
  all.fine();
});

test("a Message that is sent again keeps its first place in the line, and who has the turn and is ended from outside gives it on within a minute", async () => {
  const turns: string[] = [];
  const over = new Set<string>();
  const temporal = new TemporalStandIn({ activities: createIntakeActivities() as never, scheduler: inOrder, workflows: {
    runIntakeKey: workflows.runIntakeKey as never,
    waits: async (...args: readonly unknown[]) => { const id = String(args[0]); setHandler(defineSignal("intakeTurn"), () => { turns.push(id); }); await condition(() => over.has(id)); },
  } });
  const say = (call: () => Promise<unknown>): void => { void temporal.as("a client", call); };
  const wants = async (id: string): Promise<void> => { say(() => askForTurn(temporal.client(), "q", "P", "k", id)); await temporal.settle(undefined, { patient: false, limit: 1_000 }); };
  for (const id of ["first", "second", "third"]) say(async () => temporal.client().workflow.start("waits", { workflowId: id, taskQueue: "q", args: [id] }));
  await temporal.settle(undefined, { patient: false, limit: 1_000 });
  for (const id of ["first", "second", "third", "second"]) await wants(id);
  assert.deepEqual(turns, ["first"]);
  const fromMs = temporal.now;
  temporal.terminate("first");
  await temporal.settle(() => turns.length > 1, { patient: true, limit: 5_000 });
  assert.ok(temporal.now - fromMs <= 61_000, `the next one waited ${String((temporal.now - fromMs) / 1_000)} s`);
  say(async () => temporal.client().workflow.getHandle("intake-key:P:k").signal("intakeDone", "second"));
  await temporal.settle(() => turns.length > 2, { patient: true, limit: 5_000 });
  assert.deepEqual(turns, ["first", "second", "third"]);
});

test("the Workflow of a key changes its Run in the middle of a turn, and the turn stays where it was", async () => {
  const turns: string[] = [];
  let mayEnd = false;
  const temporal = new TemporalStandIn({ activities: createIntakeActivities() as never, scheduler: inOrder, workflows: {
    runIntakeKey: workflows.runIntakeKey as never,
    waits: async (...args: readonly unknown[]) => { setHandler(defineSignal("intakeTurn"), () => { turns.push(String(args[0])); }); await condition(() => mayEnd); },
  } });
  const sent: Promise<unknown>[] = [];
  const say = (call: () => Promise<unknown>): void => { sent.push(temporal.as("a client", call)); };
  for (const id of ["first", "second"]) say(async () => temporal.client().workflow.start("waits", { workflowId: id, taskQueue: "q", args: [id] }));
  say(async () => temporal.client().workflow.start("runIntakeKey", { workflowId: "key", taskQueue: "q", args: [{ waiting: ["first", "second"] }] }));
  await temporal.settle(undefined, { patient: false, limit: 1_000 });
  // Long before Temporal suggests it, since a refused end has a Worker read all of it again.
  temporal.run("key")!.info.historyLength = 250;
  say(async () => temporal.client().workflow.getHandle("key").signal("intakeWant", "second"));
  await temporal.settle(undefined, { patient: false, limit: 1_000 });
  assert.equal(temporal.executions.get("key")?.length, 2);
  assert.deepEqual(turns, ["first", "first"], "only the first one has the turn, and hears it again");
  say(async () => temporal.client().workflow.getHandle("key").signal("intakeDone", "first"));
  await temporal.settle(undefined, { patient: false, limit: 1_000 });
  await Promise.all(sent);
  assert.deepEqual(turns, ["first", "first", "second"]);
  mayEnd = true;
});

/** The five Musts of the cold reading of 2 January 2027, each by its own course of events. */
const below = (temporal: TemporalStandIn, id: string): number => {
  const { entries, children } = temporal.peek(id, "intakeStanding") as { readonly entries: number; readonly children: { readonly ids: readonly string[] } | null };
  return children === null ? entries : children.ids.reduce((sum, each) => sum + below(temporal, each), 0);
};
/** An entry with `count` variables, as an instance with many inputs tells it. */
const wide = (at: number, count: number): HeldEntry => ({ ...held(at), key: String(at), vars: Array.from({ length: count }, (_, each) => [`variable${String(each)}`, 4_000_000_000 + each] as const) });

test("Must 1: an entry that stands behind its removal costs one question and is removed", async () => {
  const part = partId("stale", paid);
  const entry: HeldEntry = { instance: "A", life: 1, revision: 1, wait: "Waits 1 ", name: paid, key: null, vars: null };
  let questions = 0;
  const told: unknown[] = [];
  const client = queryClient(async (id) => {
    if (id === part) return { entries: [[entry]] };
    questions += 1;
    // Nobody looks for ever here: the search of version 5 asked 1,134 times in 50 s.
    if (questions > 20) return [{ kind: "refused", code: "asked-too-often" }];
    return [{ kind: "waits", life: 1, revision: 9, waits: [["Waits 2 ", 9]], accepts: [["Waits 2 ", {}, {}]] }];
  });
  const handle = client.workflow.getHandle.bind(client.workflow);
  Object.assign(client.workflow, { getHandle: (id: string) => Object.assign(handle(id), { describe: async () => ({ raw: { pendingWorkflowTask: null } }), signal: async (_signal: unknown, message: unknown) => { told.push([id, message]); } }) });
  const activities = createIntakeActivities(client, true);
  const found = await activities.findReceivers({ population: "stale", command: populationPort.decodeCommand("publish", publicationOf("m", paid, "nobody")).command, look: { name: paid, vars: [] }, turn: null, search: "s" });
  assert.equal(found.kind, "one", JSON.stringify(found));
  assert.ok(questions <= 2, `${String(questions)} questions`);
  assert.deepEqual(told, [[part, { from: "", puts: [], removals: [{ instance: "A", life: 1, revision: 9, wait: "Waits 1 ", name: paid, key: null }] }]]);
});

test("Must 2: one child that takes nothing does not keep a signpost from passing on to the other", async () => {
  let isStuck = false;
  /** What both had heard when nothing else could happen but that the stuck one takes its Signal. */
  let before: readonly number[] | null = null;
  const scheduler: Scheduler = { ...inOrder, pick: (open) => {
    const rank = (move: (typeof open)[number]): number => isStuck && move.actor.startsWith("Signals of ") && / to left( #\d+)?$/u.test(move.label) ? 9 : move.timer ? 7 : move.actor === "a client" ? 5 : 1;
    const least = Math.min(...open.map(rank));
    if (least === 9) { isStuck = false; before = [heard("left"), heard("right")]; return 0; }
    return open.findIndex((move) => rank(move) === least);
  } };
  const part = partAlone("signpost", scheduler, { limits: { most: 700, rest: 500, perSecond: 100_000, runEvents: 30, carries: true }, children: { bit: 0, ids: ["left", "right"] } });
  await part.begin();
  isStuck = true;
  const puts = Array.from({ length: 200 }, (_, at): EntriesMessage => ({ from: "I0", puts: [{ id: at, entry: { ...held(at), key: String(at) } }], removals: [] }));
  const due = puts.filter(({ puts: [put] }) => bitOf(put!.entry, 0) === 1).length;
  for (const message of puts) part.tell(message);
  const heard = (to: string): number => new Set(part.passed.flatMap((each) => each.to === to ? each.message.puts.map(({ id }) => id) : [])).size;
  await part.settled();
  assert.deepEqual(before, [0, due]);
  assert.equal(heard("left"), 200 - due);
  part.fine();
});

test("Must 3: a part divides although a child is ended from outside meanwhile, and no entry is lost", async () => {
  let ended: string | null = null;
  // The first child is ended as it is about to say what it holds.
  const scheduler: Scheduler = { ...inOrder, pick: (open) => {
    const rank = ({ actor, timer }: (typeof open)[number]): number => actor.startsWith("Signals of big.") ? 5 : timer ? 7 : 1;
    const least = Math.min(...open.map(rank));
    if (least === 5 && ended === null) { ended = [...part.temporal.executions.keys()].find((id) => id.startsWith("big."))!; part.temporal.terminate(ended); }
    return open.findIndex((move) => rank(move) === least);
  } };
  const part = partAlone("big", scheduler, { limits: { most: 20, rest: 10, perSecond: 100_000, runEvents: 30, carries: true }, entries: Array.from({ length: 24 }, (_, at) => ({ ...held(at), key: String(at) })) });
  await part.begin();
  for (let at = 100; at < 130; at += 1) part.tell({ ...putOf(at), puts: [{ id: at, entry: { ...held(at), key: String(at) } }] });
  const children = () => (part.temporal.peek("big", "intakeStanding") as { readonly children: { readonly ids: readonly string[] } | null } | undefined)?.children ?? null;
  await part.temporal.settle(() => children() !== null, { patient: true, limit: 3_000 }).catch(() => undefined);
  assert.notEqual(ended, null);
  assert.notEqual(children(), null, "it divided");
  assert.ok(!children()!.ids.includes(ended!), "and points at no child that has ended");
  await part.temporal.settle(() => below(part.temporal, "big") === 54 && Array.from({ length: 30 }, (_, at) => 100 + at).every((id) => part.heard.some(({ ids }) => ids.includes(id))), { patient: true, limit: 3_000 });
  part.fine();
});

test("Must 4: no Signal passes 200 KB and no Run begins with more than 448, however wide the entries are", async () => {
  const limits = { most: 700, rest: 500, perSecond: 100_000, runEvents: 30, carries: true };
  const part = partAlone("wide", inOrder, { limits, entries: Array.from({ length: 300 }, (_, at) => wide(at, 32)) });
  await part.begin();
  for (let at = 300; at < 1_400; at += 50) part.tell({ from: "I0", puts: Array.from({ length: 50 }, (_, each) => ({ id: at + each, entry: wide(at + each, 32) })), removals: [] });
  await part.settled();
  const runs = [...part.temporal.executions].flatMap(([id, its]) => its.map((run) => [id, run] as const));
  const signals = runs.flatMap(([id, run]) => run.signaled.map(({ args }) => [sizeOf(args), id] as const)).sort(([left], [right]) => right - left);
  const begun = runs.map(([id, run]) => [sizeOf(run.args), id] as const).sort(([left], [right]) => right - left);
  assert.ok(signals[0]![0] <= 200_000, `a Signal of ${JSON.stringify(signals[0])}`);
  // What the test itself begins with is no Run that a part handed on.
  assert.ok(begun[0]![0] <= 448 * 1_024, `a Run begins with ${JSON.stringify(begun[0])}`);
  assert.equal(below(part.temporal, "wide"), 1_400);
  for (let id = 300; id < 1_400; id += 1) assert.ok(part.heard.some(({ ids }) => ids.includes(id)), `the word for ${String(id)}`);
  part.fine();
});

test("a part that 1,155 instances stand in holds none of them itself once it has divided, and its halves hold them all", async () => {
  const part = partAlone("full count", inOrder, { limits: { most: 700, rest: 500, perSecond: 100_000, runEvents: 250, carries: true } });
  await part.begin();
  for (let at = 0; at < 1_155; at += 35) part.tell({ from: "I0", puts: Array.from({ length: 35 }, (_, each) => ({ id: at + each, entry: { ...held(at + each), key: String(at + each) } })), removals: [] });
  await part.settled();
  const ask = async (id: string) => part.temporal.peek(id, "intakeStanding") as Awaited<ReturnType<Parameters<typeof standingIn>[0]>>;
  assert.equal((await ask("full count")).entries, 0);
  const { entries, parts, largest } = await standingIn(ask, "full count");
  assert.deepEqual([entries, parts >= 2, largest <= 700], [1_155, true, true], JSON.stringify({ entries, parts, largest }));
  part.fine();
});

test("Must 5: a Run hands on at most 1,000 words, and who misses one hears it after asking again", async () => {
  const part = partAlone("words", wordsLast, { limits: { most: 20_000, rest: 15_000, perSecond: 100_000, runEvents: 12, carries: true } });
  await part.begin();
  // Two thousand words for each of five instances, none of which Temporal has stored as the Run must end. The same entry each time, so that only the words grow.
  const many = (to: number): EntriesMessage => ({ from: `I${String(to)}`, puts: Array.from({ length: 2_000 }, (_, at) => ({ id: to + 5 * at, entry: held(to) })), removals: [] });
  for (let to = 0; to < 5; to += 1) part.tell(many(to));
  for (let at = 0; at < 12; at += 1) part.tell({ from: "I0", puts: [], removals: [] });
  await part.settled();
  const runs = part.temporal.executions.get("words")!;
  assert.ok(runs.length >= 2, "it changed its Run");
  const carried = runs.slice(1).map(({ args }) => ((args as PartArgs).owed?.words ?? []));
  const most = Math.max(...carried.map((words) => words.reduce((sum, [, ids]) => sum + ids.length, 0)));
  assert.ok(most > 0 && most <= 1_000, `${String(most)} words handed on`);
  assert.ok(Math.max(...carried.map(sizeOf)) <= 100_000);
  const heard = (): Set<number> => new Set(part.heard.flatMap(({ ids }) => ids));
  for (let round = 0; round < 12 && heard().size < 10_000; round += 1) {
    const known = heard();
    for (let to = 0; to < 5; to += 1) { const { puts, ...rest } = many(to); part.tell({ ...rest, puts: puts.filter(({ id }) => !known.has(id as number)) }); }
    await part.settled();
  }
  assert.equal(heard().size, 10_000);
  part.fine();
});

for (const seed of [0, 1, 2, 3]) {
  test(`Must 1 over the whole protocol: an entry that a signpost passed on late stops no Message and is removed, order ${String(seed)}`, async () => {
    const population = `late-${String(seed)}`;
    const all = world(population, await ordinary("message"), seed === 0 ? inOrder : shuffled(seed), true, true);
    const begun = all.start("A");
    await all.quiet();
    assert.equal(begun.answer?.outcome, "committed");
    all.complete("A", "Approve");
    await all.quiet();
    const part = partId(population, paid);
    const told = all.temporal.run(part)!.signaled.flatMap(({ name, args }) => name === "intakeEntries" ? (args[0] as EntriesMessage).puts : []);
    assert.equal(told.length, 1);
    const first = all.send(keyedPublicationOf("first", paid, keyOf("A")));
    assert.ok(await all.until(() => first.answer !== null));
    assert.equal(first.answer?.kind, "committed");
    await all.quiet();
    assert.equal(all.standing(part).entries, 0, "the instance had it removed");
    // The instance is still open, and its old entry comes once more, behind the removal.
    all.temporal.signal(all.temporal.run(part)!, "intakeEntries", [{ from: "A", puts: told, removals: [] }]);
    await all.quiet();
    assert.equal(all.standing(part).entries, 1);
    const second = all.send(keyedPublicationOf("second", paid, keyOf("A")));
    assert.ok(await all.until(() => second.answer !== null));
    assert.deepEqual([second.answer?.kind, second.answer?.effort.questions], ["noMatch", 1]);
    await all.quiet();
    assert.equal(all.standing(part).entries, 0, "and the command had it removed");
    all.fine();
  });
}

test("a Message finds an instance whose part holds a later entry than it knows, before it has said its entries anew", async () => {
  const population = "reset-unsaid";
  const all = world(population, await waiter(paid, "Reset"), inOrder, true, true);
  all.start("A");
  await all.quiet();
  const part = partId(population, paid);
  const [told] = all.temporal.run(part)!.signaled.flatMap(({ name, args }) => name === "intakeEntries" ? (args[0] as EntriesMessage).puts : []);
  all.temporal.signal(all.temporal.run(part)!, "intakeEntries", [{ from: "nobody", puts: [{ id: 90, entry: { ...told!.entry, revision: 90 } }], removals: [] }]);
  await all.quiet();
  const mine = all.send(keyedPublicationOf("mine", paid, keyOf("A")));
  assert.ok(await all.until(() => mine.answer !== null));
  assert.equal(mine.answer?.kind, "committed");
  assert.equal(all.temporal.run("A")!.signaled.filter(({ name }) => name === "intakeRenew").length, 1);
  all.fine();
});

for (const seed of [0, 1, 2, 3]) {
  test(`an instance whose part holds a later entry than it knows says all its entries anew and is found, order ${String(seed)}`, async () => {
    const population = `reset-${String(seed)}`;
    const all = world(population, await waiter(paid, "Reset"), seed === 0 ? inOrder : shuffled(seed), true, true);
    const begun = all.start("A");
    await all.quiet();
    assert.equal(begun.answer?.outcome, "committed");
    const part = partId(population, paid);
    const [told] = all.temporal.run(part)!.signaled.flatMap(({ name, args }) => name === "intakeEntries" ? (args[0] as EntriesMessage).puts : []);
    // As a reset in Temporal leaves it: of its later steps only the part still knows, here of this wait and of one that it does not have any more.
    const later = [told!.entry, { ...told!.entry, wait: "Gone 1 " }].map((entry, at) => ({ id: 90 + at, entry: { ...entry, revision: 90 } }));
    all.temporal.signal(all.temporal.run(part)!, "intakeEntries", [{ from: "nobody", puts: later, removals: [] }]);
    await all.quiet();
    assert.equal(all.standing(part).entries, 2);
    // A command that met one of them twice says so; a second word for the same changes nothing.
    for (let time = 0; time < 2; time += 1) { all.temporal.signal(all.temporal.run("A")!, "intakeRenew", [{ life: told!.entry.life, revision: 90 }]); await all.quiet(); }
    const entries = (all.temporal.peek(part, "intakeLook", { name: paid, vars: [] }) as { readonly entries: readonly HeldEntry[] }).entries;
    assert.deepEqual(entries.map(({ wait, life }) => [wait, life > told!.entry.life]), [["Gone 1 ", false], [told!.entry.wait, true]]);
    assert.equal(all.temporal.run(part)!.signaled.length, 3, "it says them once");
    const mine = all.send(keyedPublicationOf("mine", paid, keyOf("A")));
    assert.ok(await all.until(() => mine.answer !== null));
    assert.deepEqual([mine.answer?.kind, mine.answer?.effort.questions], ["committed", 1]);
    assert.ok(await all.until(() => all.temporal.run("A")?.status === "COMPLETED"));
    await all.quiet();
    assert.equal(all.standing(part).entries, 0, "nothing of the time before the reset is left");
    all.fine();
  });
}

test("a part whose entries no bit tells apart does not divide, and is asked about all the same", async () => {
  const part = partAlone("alike", inOrder, { limits: { most: 6, rest: 4, perSecond: 1_000, runEvents: 30, carries: true } });
  await part.begin();
  // The cold reading met 129 parts here: each bit without a difference opened two more.
  for (let at = 0; at < 30; at += 1) part.tell({ from: "I0", puts: [{ id: at, entry: { ...held(at), instance: "I0", key: "one" } }], removals: [] });
  await part.settled();
  assert.deepEqual([...part.temporal.executions.keys()].filter((id) => id.startsWith("alike")), ["alike"]);
  assert.equal(part.standing().entries, 30);
  part.fine();
});

test("a part that must end its Run in the middle of a division goes on with it in the next one", async () => {
  // What the children say comes last, so that the division is never over before the Run must end.
  const scheduler: Scheduler = { ...inOrder, pick: (open) => {
    const rank = ({ actor, timer }: (typeof open)[number]): number => actor.startsWith("Signals of long.") ? 5 : timer ? 7 : 1;
    const least = Math.min(...open.map(rank));
    return open.findIndex((move) => rank(move) === least);
  } };
  const part = partAlone("long", scheduler, { limits: { most: 20, rest: 10, perSecond: 100_000, runEvents: 20, carries: true } });
  await part.begin();
  const put = (at: number): EntriesMessage => ({ ...putOf(at), puts: [{ id: at, entry: { ...held(at), key: String(at) } }] });
  for (let at = 0; at < 30; at += 1) part.tell(put(at));
  await part.temporal.settle(() => [...part.temporal.executions.keys()].some((id) => id.startsWith("long.")), { patient: false, limit: 5_000 });
  for (let at = 30; at < 150; at += 1) part.tell(put(at));
  // The first ten go again while it divides, so that nothing old may come back.
  for (let at = 0; at < 10; at += 1) part.tell({ from: `I${String(at % 5)}`, puts: [], removals: [{ instance: `I${String(at % 5)}`, life: 1, revision: 1_000, wait: held(at).wait, name: paid, key: String(at) }] });
  await part.settled();
  const between = (part.temporal.executions.get("long") ?? []).filter(({ args }) => (args as PartArgs).dividing !== undefined).length;
  assert.ok(between >= 1, `a Run ended during the division: ${JSON.stringify(part.runs())}`);
  assert.equal(below(part.temporal, "long"), 140);
  for (let at = 0; at < 150; at += 1) assert.ok(part.heard.some(({ ids }) => ids.includes(at)), `the word for ${String(at)}`);
  part.fine();
});

test("an entry of an instance that ended long ago counts as older than all of the one that bears its name now", async () => {
  const part = partId("named-again", paid);
  const entry = { instance: "A", life: 1_000, revision: 9, wait: "Waits 1 ", name: paid, key: null, vars: null } as HeldEntry;
  let questions = 0;
  const told: unknown[] = [];
  const client = queryClient(async (id) => {
    if (id === part) return { entries: [[entry]] };
    questions += 1;
    if (questions > 6) return [{ kind: "refused", code: "asked-too-often" }];
    return [{ kind: "waits", life: 2_000, revision: 1, waits: [["Waits 2 ", 1]], accepts: [] }];
  });
  const handle = client.workflow.getHandle.bind(client.workflow);
  Object.assign(client.workflow, { getHandle: (id: string) => Object.assign(handle(id), { signal: async (_signal: unknown, message: unknown) => { told.push(message); } }) });
  const found = await createIntakeActivities(client, true).findReceivers({ population: "named-again", command: populationPort.decodeCommand("publish", publicationOf("m", paid, "nobody")).command, look: { name: paid, vars: [] }, turn: null, search: "s" });
  assert.deepEqual([found.kind, questions], ["none", 1]);
  assert.deepEqual(told, [{ from: "", puts: [], removals: [{ instance: "A", life: 2_000, revision: 1, wait: "Waits 1 ", name: paid, key: null }] }]);
});

test("neither a late entry nor a late removal of an earlier life touches the entry of a later one", async () => {
  const part = partAlone("lives", inOrder, { limits: { most: 700, rest: 500, perSecond: 1_000, runEvents: 30, carries: true } });
  await part.begin();
  const now = { ...held(0), life: 2_000, revision: 1 } as HeldEntry;
  const { vars: _, ...old } = { ...now, life: 1_000, revision: 50 };
  part.tell({ from: "I0", puts: [{ id: 1, entry: now }], removals: [] });
  part.tell({ from: "I0", puts: [], removals: [old] });
  part.tell({ from: "I0", puts: [{ id: 2, entry: { ...old, vars: null } }], removals: [] });
  await part.settled();
  assert.deepEqual(part.temporal.peek("lives", "intakeLook", { name: paid, vars: [] }), { entries: [now], puts: 2 });
  part.fine();
});

test("a Message finds the instance that was begun again under an old name, whatever the earlier one still says", async () => {
  const population = "again";
  const all = world(population, await waiter(paid, "Crowd"), inOrder, true, true);
  const first = all.start("A");
  await all.quiet();
  assert.equal(first.answer?.outcome, "committed");
  const part = partId(population, paid);
  const puts = () => all.temporal.run(part)!.signaled.flatMap(({ name, args }) => name === "intakeEntries" ? (args[0] as EntriesMessage).puts : []);
  const earlier = puts();
  const taken = all.send(keyedPublicationOf("first", paid, keyOf("A")));
  assert.ok(await all.until(() => taken.answer !== null));
  await all.quiet();
  assert.equal(all.temporal.run("A")?.status, "COMPLETED");
  // Temporal forgets it after its retention, and somebody begins another one under the same name.
  all.temporal.now += 3 * 86_400_000;
  all.temporal.remove("A");
  const second = all.start("A");
  await all.quiet();
  assert.equal(second.answer?.outcome, "committed");
  const later = puts().slice(earlier.length);
  assert.equal(later.length, 1);
  assert.ok(!earlier.some(({ id }) => id === later[0]!.id), "no word for the earlier one is taken for a word to the later one");
  // A late word of the earlier one, which had come further.
  all.temporal.signal(all.temporal.run(part)!, "intakeEntries", [{ from: "A", puts: earlier.map(({ id, entry }) => ({ id, entry: { ...entry, revision: 1_000 } })), removals: [] }]);
  await all.quiet();
  const message = all.send(keyedPublicationOf("second", paid, keyOf("A")));
  assert.ok(await all.until(() => message.answer !== null));
  assert.equal(message.answer?.kind, "committed");
  await all.quiet();
  all.fine();
});
