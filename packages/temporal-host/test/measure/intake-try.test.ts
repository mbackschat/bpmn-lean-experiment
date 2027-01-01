/** PROBE, never merged: the whole protocol of the scalable intake over the stand-in for Temporal, before a real server meets it. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ProcessClient } from "@bpmn-lean/temporal-host/client";

import type { HostConfig, HostSnapshot } from "../../src/host-contract.ts";
import type { CommandOutcome, Found, HeldEntry, Look } from "../../src/intake.ts";
import type { EffectResult, JsonValue } from "../../src/port.ts";
import { queryClient } from "../fixtures/query-service.ts";
import { TemporalStandIn, inOrder, type Scheduler } from "../temporal-stand-in.ts";
import { completionOf, confirmed, keyOf, keyedPublicationOf, ordinary, paid, publicationOf, startOf, suffixesOf, waiter, type Kind } from "./throughput-model.ts";

Object.assign(process.env, { INTAKE_MOST: "6", INTAKE_REST: "4", INTAKE_PER_SECOND: "1000" });
const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { createRunProcess } = await load("workflow-host") as typeof import("../../src/workflow-host.ts");
const { createHostActivities } = await load("activities") as typeof import("../../src/activities.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../../src/population-port.ts");
const workflows = await load("intake-workflows") as typeof import("../../src/intake-workflows.ts");
const { Line, Places, createIntakeActivities, createIntakeLocalActivities } = await load("intake-activities") as typeof import("../../src/intake-activities.ts");
const { sendMessage } = await load("intake-client") as typeof import("../../src/intake-client.ts");
const { partId, partNumber } = await load("intake") as typeof import("../../src/intake.ts");

const config: HostConfig = { scheduling: "durable" as HostConfig["scheduling"], historyEventBudget: null };
const shuffled = (seed: number): Scheduler => {
  let state = seed;
  const next = (below: number): number => { state = (Math.imul(state, 1_103_515_245) + 12_345) >>> 0; return Math.floor(state / 2 ** 32 * below); };
  return { ...inOrder, pick: (open) => { const now = open.flatMap(({ timer }, at) => timer ? [] : [at]); return now.length === 0 ? 0 : now[next(now.length)]!; } };
};

/** A population of its own name, since a Worker process remembers the way to its parts. */
function world(population: string, program: JsonValue, scheduler: Scheduler = inOrder, isCured = false, sharesAsks = false) {
  const temporal = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, populationPort), runIntakePart: workflows.runIntakePart, runIntakeKey: workflows.runIntakeKey, runIntakeCommand: workflows.runIntakeCommand },
    activities: { ...createHostActivities({ scriptTimeoutMs: 1_000, effects: async () => ({ kind: "success", outputs: [] }) as unknown as EffectResult }),
      ...createIntakeActivities(undefined, sharesAsks), ...createIntakeLocalActivities() } as never,
    scheduler,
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
    send: (command: Parameters<typeof sendMessage>[3]): { answer: CommandOutcome | null; error: unknown } => sent(() => sendMessage(client, population, "q", command, isCured)),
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

for (const [isCured, sharesAsks] of [[false, false], [true, false], [true, true]] as const) for (const seed of [0, 1, 2, 3, 4, 5]) {
  test(`a part that holds too many divides, and each Message still finds its one instance, ${isCured ? "looks together, " : ""}${sharesAsks ? "questions together, " : ""}order ${String(seed)}`, async () => {
    const population = `crowd-${String(isCured)}-${String(sharesAsks)}-${String(seed)}`;
    const all = world(population, await waiter(paid, "Crowd"), seed === 0 ? inOrder : shuffled(seed), isCured, sharesAsks);
    const ids = Array.from({ length: 16 }, (_, at) => `I${String(at)}`);
    const starts = ids.slice(0, 10).map((id) => all.start(id));
    // Some Messages are on their way while the part divides.
    const early = ids.slice(0, 5).map((id) => all.send(keyedPublicationOf(`early-${id}`, paid, keyOf(id))));
    await all.quiet();
    starts.push(...ids.slice(10).map((id) => all.start(id)));
    await all.quiet();
    assert.ok(starts.every(({ answer }) => answer?.outcome === "committed"));
    assert.notEqual(all.standing(partId(population, paid)).children, null, "it divided");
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

test("a look goes only into a question that is sent after it began, and hears the answer to its own", async () => {
  const sent: { readonly names: readonly string[]; readonly answer: (told: null) => void }[] = [];
  const line = new Line((looks) => new Promise((answer) => { sent.push({ names: looks.map(({ name }) => name), answer }); }).then(() => ({ entries: looks.map(({ name }) => [{ name }]) as never })));
  const soon = Date.now() + 5_000;
  const look = (name: string) => line.look({ name, vars: [] }, soon).then(({ answer }) => answer);
  const first = look("a");
  const [second, third] = [look("b"), look("c")];
  assert.deepEqual(sent.map(({ names }) => names), [["a"]], "the others do not join what is sent");
  sent[0]!.answer(null);
  assert.deepEqual(await first, { entries: [{ name: "a" }] });
  await new Promise(setImmediate);
  assert.deepEqual(sent.map(({ names }) => names), [["a"], ["b", "c"]]);
  sent[1]!.answer(null);
  assert.deepEqual([await second, await third], [{ entries: [{ name: "b" }] }, { entries: [{ name: "c" }] }]);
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

test("commands share a question to an instance, pause at once at a silent one, and it is asked again until it answers", async () => {
  const look: Look = { name: paid, vars: [] };
  const part = partId("silence", paid);
  const entry: HeldEntry = { instance: "silent", revision: 1, wait: "Waits 1 ", name: paid, key: null, vars: null };
  let [isSilent, questions, mostAtOnce] = [true, 0, 0];
  const activities = createIntakeActivities(queryClient(async (id, name, args) => {
    if (id === part) return { entries: (args[0] as readonly Look[]).map(() => [entry]) };
    assert.deepEqual([id, name], ["silent", "intakeAskTogether"]);
    questions += 1;
    const asks = args[0] as readonly unknown[];
    mostAtOnce = Math.max(mostAtOnce, asks.length);
    await new Promise((resolve) => { setTimeout(resolve, 20); });
    if (isSilent) throw Object.assign(new Error("busy"), { code: 8 });
    return asks.map(() => ({ kind: "waits", waits: [["Waits 1 ", 1]], accepts: [] }));
  }), true);
  const find = (): Promise<Found> => activities.findReceivers({ population: "silence", command: populationPort.decodeCommand("publish", publicationOf("m", paid, "nobody")).command, look, turn: null, search: "s" });
  const some = await Promise.all(Array.from({ length: 30 }, find));
  assert.deepEqual([...new Set(some.map(({ kind }) => kind))], ["later"], "silence is never a no");
  assert.ok(questions < 25, `one command's questions, not those of 30: ${String(questions)}`);
  const before = questions;
  const beganMs = Date.now();
  const met = await find();
  assert.deepEqual([met.kind, met.kind === "later" && met.effort.metSilent, questions], ["later", 1, before]);
  assert.ok(Date.now() - beganMs < 500);
  isSilent = false;
  await new Promise((resolve) => { setTimeout(resolve, 1_100); });
  // The first tries it alone; the others pause meanwhile, and then all are heard.
  const tried = await Promise.all([find(), find(), find()]);
  assert.deepEqual(tried.map(({ kind }) => kind), ["none", "later", "later"]);
  const last = await Promise.all(Array.from({ length: 10 }, find));
  assert.deepEqual([...new Set(last.map(({ kind }) => kind))], ["none"]);
  assert.ok(mostAtOnce >= 8, `they share: ${String(mostAtOnce)}`);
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
  all.fine();
});
