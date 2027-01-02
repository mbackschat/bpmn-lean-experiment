/** PROBE, never merged: what a sender hears while an instance, its Worker or everything stands still (rules 5, 11 and 32 of version 7), over the stand-in for Temporal. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { WorkflowNotFoundError } from "@temporalio/client";

import type { Asked, CommandArgs, CommandOutcome, Found, HeldEntry, Look } from "../../src/intake.ts";
import type { JsonValue } from "../../src/port.ts";
import { overQueryService } from "../fixtures/query-service.ts";
import { TemporalStandIn, condition, defineSignal, getExternalWorkflowHandle, inOrder, setHandler } from "../temporal-stand-in.ts";
import { keyedPublicationOf, paid, publicationOf } from "./throughput-model.ts";

Object.assign(process.env, { INTAKE_PER_SECOND: "100000" });
const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const workflows = await load("intake-workflows") as typeof import("../../src/intake-workflows.ts");
const { createIntakeActivities, createRoomLocalActivities, whySilent } = await load("intake-activities") as typeof import("../../src/intake-activities.ts");
const { sendMessage } = await load("intake-client") as typeof import("../../src/intake-client.ts");
const { populationPort } = await load("population-port") as typeof import("../../src/population-port.ts");
const { noEffort, partId } = await load("intake") as typeof import("../../src/intake.ts");

const minute = 60_000;
const beganMs = 1_800_000_000_000;
const silence = { silent: "silent", waits: "waits", away: "away" } as const;
type Silence = (typeof silence)[keyof typeof silence];

/** Instances that answer nothing for a while, each waiting for a name of its own, and what the server shows of them meanwhile. */
function world(population: string, silentUntilMin: Readonly<Record<string, number>>, why: (atMin: number) => Silence = () => silence.silent, findsOne = false) {
  const nameOf = (instance: string): string => `waits-for-${instance}`;
  const questions: { readonly atMs: number; readonly to: string }[] = [];
  const searches = new Map<string, number>();
  let temporal: TemporalStandIn;
  const nowMs = (): number => temporal.now - beganMs;
  const workflow = overQueryService({ getHandle: () => ({ describe: async () => ({}) }) }, async ({ workflowId, args }) => {
    const until = silentUntilMin[workflowId];
    if (until === undefined) return { answered: { entries: (args[0] as readonly Look[]).map(({ name }) => Object.keys(silentUntilMin).filter((each) => nameOf(each) === name).map((instance) => ({ instance, life: 1, revision: 1, wait: "W 1 ", name, key: null, vars: null }))) } };
    questions.push({ atMs: nowMs(), to: workflowId });
    if (nowMs() < until * minute) throw Object.assign(new Error("busy"), { code: 8 });
    return { answered: (args[0] as readonly unknown[]).map(() => ({ kind: "waits", life: 1, revision: 1, waits: [["W 1 ", 1]], accepts: [] })) };
  });
  const asks = createIntakeActivities({ workflow } as never, true, undefined, (async () => why(nowMs() / minute) as Asked) as never);
  const own = { ...createIntakeActivities(undefined, true), ...createRoomLocalActivities() };
  temporal = new TemporalStandIn({ now: beganMs, scheduler: inOrder, workflows: { ...Object.fromEntries(Object.entries(workflows).filter(([name]) => name.startsWith("runIntake"))),
    /** An instance that takes a Message and answers it only after its silence. */
    takes: async () => { setHandler(defineSignal("intakeDeliver"), async (message: unknown) => {
      const { command } = message as { readonly command: string };
      await condition(() => false, Math.max(1, (silentUntilMin["X"] ?? 0) * minute + beganMs - Date.now()));
      await getExternalWorkflowHandle(command).signal(defineSignal<[unknown]>("intakeAnswer"), { kind: "committed" });
    }); await condition(() => false); } } as never,
  activities: { ...own, askSilent: asks.askSilent, findReceivers: async (args: CommandArgs) => {
    searches.set(args.look.name, (searches.get(args.look.name) ?? 0) + 1);
    return findsOne ? { kind: "one", instance: "X", delivery: {}, effort: noEffort } as Found : await asks.findReceivers(args);
  } } as never });
  const told = new Map<string, { readonly fromMs: number; toMs: number | null; outcome: CommandOutcome | null }>();
  return {
    temporal, questions, searches, told,
    begin: (type: string, id: string): void => { void temporal.as("a client", async () => temporal.client().workflow.start(type, { workflowId: id, taskQueue: "q", args: [] as never })); },
    send: (command: string, to: string, turn: string | null = null): void => {
      const name = nameOf(to);
      const mine = { fromMs: nowMs(), toMs: null as number | null, outcome: null as CommandOutcome | null };
      told.set(command, mine);
      const args: CommandArgs = { population, command: populationPort.decodeCommand("publish", publicationOf(command, name, "nobody")).command, look: { name, vars: [] }, turn, search: "s" };
      void temporal.as("a client", async () => {
        await temporal.client().workflow.start("runIntakeCommand", { workflowId: command, taskQueue: "q", args: [args] as never });
        mine.outcome = await temporal.client().workflow.getHandle(command).result() as CommandOutcome;
        mine.toMs = Date.now() - beganMs;
      });
    },
    /** Lets everything happen up to `min`. */
    until: async (min: number): Promise<void> => {
      void temporal.as("a clock", async () => { await new Promise((resolve) => { setTimeout(resolve, Math.max(1, min * minute - nowMs())); }); });
      await temporal.settle(() => nowMs() >= min * minute, { patient: true, limit: 2_000_000 });
    },
    kinds: () => Object.fromEntries([...told].map(([id, { outcome }]) => [id, outcome === null ? "open" : outcome.code ?? outcome.kind])),
    fine: () => { for (const [id, runs] of temporal.executions) for (const run of runs) assert.equal(run.taskFailure, null, `no Workflow Task of ${id} fails`); },
  };
}

test("after a stop of an hour a Message waits on for an instance that is still cold, and is not refused for time in which nobody asked", async () => {
  const all = world("stop", { cold: 63 });
  all.send("one", "cold");
  await all.until(1);
  all.temporal.now += 60 * minute;
  await all.until(66);
  assert.deepEqual(all.kinds(), { one: "noMatch" });
  all.fine();
});

test("while no Worker serves the instances for fifteen minutes no Message is refused, those that wait for the same key included", async () => {
  const all = world("update", { cold: 16 }, () => silence.away);
  all.send("one", "cold", "k");
  all.send("two", "cold", "k");
  all.send("three", "cold");
  await all.until(21);
  assert.deepEqual(all.kinds(), { one: "noMatch", two: "noMatch", three: "noMatch" });
  all.fine();
});

test("an instance that only waits to be rebuilt is waited for longer than ten minutes, and half an hour at most", async () => {
  const all = world("line", { soon: 25, never: 60 }, () => silence.waits);
  all.send("soon", "soon");
  all.send("never", "never");
  await all.until(28);
  assert.deepEqual(all.kinds(), { soon: "noMatch", never: "open" });
  await all.until(34);
  assert.deepEqual(all.kinds(), { soon: "noMatch", never: "no-answer" });
  all.fine();
});

test("behind a Message that hangs at a silent instance the others with its key hear so after ten minutes, later ones at once, and it stays open until it knows", async () => {
  const all = world("hangs", { X: 30 }, () => silence.silent, true);
  all.begin("takes", "X");
  all.send("first", "X", "k");
  all.send("second", "X", "k");
  await all.until(9);
  assert.deepEqual(all.kinds(), { first: "open", second: "open" });
  await all.until(13);
  assert.deepEqual(all.kinds(), { first: "open", second: "no-turn" });
  assert.equal(all.told.get("second")?.outcome?.silent, "X");
  all.send("third", "X", "k");
  await all.until(14);
  assert.deepEqual(all.kinds(), { first: "open", second: "no-turn", third: "no-turn" });
  await all.until(32);
  all.send("fourth", "X", "k");
  await all.until(33);
  assert.deepEqual(all.kinds(), { first: "committed", second: "no-turn", third: "no-turn", fourth: "committed" });
  all.fine();
});

test("150 Messages a minute at a silent instance take no step while they wait, each refusal names it, and from ten minutes on each hears so at once", async () => {
  const all = world("crowd", { silent: 14, healthy: 0 });
  const ofAMinute = 150;
  for (let at = 0; at < 13 * ofAMinute; at += 1) { await all.until(at / ofAMinute); all.send(`asks-${String(at)}`, "silent"); if (at % 50 === 0) all.send(`healthy-${String(at)}`, "healthy"); }
  for (let at = 0; at < 100; at += 1) all.send(`late-${String(at)}`, "silent");
  await all.until(17);
  const of = (prefix: string) => [...all.told].filter(([id]) => id.startsWith(prefix)).map(([id, told]) => ({ id, ...told }));
  const asks = of("asks-");
  const atHalf = asks.filter(({ fromMs, toMs }) => fromMs < 9 * minute && (toMs ?? Infinity) >= 9 * minute).length;
  const later = asks.filter(({ fromMs }) => fromMs > 11 * minute).map(({ fromMs, toMs }) => (toMs ?? Infinity) - fromMs);
  const events = all.temporal.executions.get("asks-10")?.reduce((sum, { info }) => sum + info.historyLength, 0);
  const room = [...all.temporal.executions].filter(([id]) => id.startsWith("intake-room:")).map(([id, runs]) => [id, runs.length, runs.reduce((sum, { info }) => sum + info.historyLength, 0)]);
  console.log("rule 32, 150 a minute:", JSON.stringify({ openAfterNine: atHalf, questions: all.questions.filter(({ to }) => to === "silent").length, searches: Object.fromEntries(all.searches), eventsOfOne: events, room, laterMs: Math.max(...later), kinds: [...new Set(Object.values(all.kinds()))] }));
  assert.equal(atHalf, 9 * ofAMinute);
  for (const { outcome, id } of [...asks, ...of("late-")]) assert.deepEqual([id, outcome?.code, outcome?.silent], [id, "no-answer", "silent"]);
  assert.ok((all.searches.get("waits-for-silent") ?? Infinity) === asks.length + 100, "each searches once");
  // A Worker whose own memory of the silence has lapsed asks once itself, for five seconds.
  assert.ok(Math.max(...later) <= 6_000, `a later one is refused after ${String(Math.max(...later))} ms`);
  assert.ok(Math.max(...of("healthy-").map(({ outcome }) => outcome?.findMs ?? Infinity)) < 1_000);
  assert.ok(all.questions.filter(({ to }) => to === "silent").length < 1_500, "one asks for all");
  all.fine();
});

test("once the instance answers all that wait for it go on, ten at once and eight a second", async () => {
  const all = world("back", { silent: 5 });
  for (let at = 0; at < 300; at += 1) all.send(`asks-${String(at)}`, "silent");
  await all.until(7);
  const lastMs = Math.max(...[...all.told.values()].map(({ toMs }) => toMs ?? Infinity)) - 5 * minute;
  console.log("rule 32, back:", JSON.stringify({ decidedWithinS: lastMs / 1_000, searches: Object.fromEntries(all.searches) }));
  assert.deepEqual([...new Set(Object.values(all.kinds()))], ["noMatch"]);
  assert.ok(lastMs <= 30_000 + 31_000 + 6_000, `the last was decided ${String(lastMs / 1_000)} s after the answer`);
  all.fine();
});

test("an identifier belongs to one content: a repeat hears the first answer, a refusal included, and another Message that it was used", async () => {
  const population = "content";
  const temporal = new TemporalStandIn({ workflows: Object.fromEntries(Object.entries(workflows).filter(([name]) => name.startsWith("runIntake"))) as never, activities: createIntakeActivities(undefined, true) as never, scheduler: inOrder });
  const send = async (command: JsonValue & { readonly commandId: string }): Promise<CommandOutcome | null> => {
    const held: { answer: CommandOutcome | null } = { answer: null };
    void temporal.as("a client", () => sendMessage(temporal.client(), population, "q", command, true)).then((answer) => { held.answer = answer; });
    await temporal.settle(() => held.answer !== null, { patient: true, limit: 5_000 });
    return held.answer;
  };
  const first = keyedPublicationOf("m-1", paid, "A");
  assert.equal((await send(first))?.kind, "noMatch");
  const turned = Object.fromEntries(Object.entries(first).reverse()) as typeof first;
  assert.notEqual(JSON.stringify(turned), JSON.stringify(first));
  assert.equal((await send(turned))?.kind, "noMatch", "the order of the members is no content");
  const other = await send(keyedPublicationOf("m-1", paid, "B"));
  assert.deepEqual([other?.kind, other?.code], ["refused", "command-content-mismatch"]);
});

const entry: HeldEntry = { instance: "I", life: 1, revision: 1, wait: "W 1 ", name: paid, key: null, vars: null };
/** One search whose Workflows answer by `serve`, and which of them Temporal knows. */
const findBy = async (population: string, serve: (id: string, asked: number) => { readonly rejected: number } | { readonly answered: unknown }, known: readonly string[]): Promise<Found> => {
  const counts = new Map<string, number>();
  const workflow = overQueryService({ getHandle: (id: string) => ({ describe: async () => { if (!known.includes(id)) throw new WorkflowNotFoundError("not found", id, undefined); return {}; }, signal: async () => undefined }) }, async ({ workflowId }) => {
    if (!known.includes(workflowId)) throw new WorkflowNotFoundError("not found", workflowId, undefined);
    counts.set(workflowId, (counts.get(workflowId) ?? 0) + 1);
    return serve(workflowId, counts.get(workflowId)!);
  });
  return createIntakeActivities({ workflow } as never, true).findReceivers({ population, command: populationPort.decodeCommand("publish", publicationOf("m", paid, "nobody")).command, look: { name: paid, vars: [] }, turn: null, search: "s" });
};
const waits = { answered: [{ kind: "waits", life: 1, revision: 1, waits: [["W 1 ", 1]], accepts: [["W 1 ", {}, {}], ["W 1 ", {}, {}]] }] };

for (const [what, status] of [["continued as new", 6], ["is paused", 8]] as const) {
  test(`a part or an instance whose Run ${what} just as it is asked is asked again, and is no "nobody"`, async () => {
    const population = `moves-${String(status)}`;
    const found = await findBy(population, (id, asked) => asked === 1 ? { rejected: status } : id === "I" ? waits : { answered: { entries: [[entry]] } }, [partId(population, paid), "I"]);
    assert.equal(found.kind, "several");
  });
}

test("a part that nobody opened holds nothing, and one that was closed from outside is no such word", async () => {
  assert.equal((await findBy("never", () => ({ rejected: 5 }), [])).kind, "none");
  assert.equal((await findBy("closed", () => ({ rejected: 5 }), [partId("closed", paid)])).kind, "later");
});

/** An instance as the server describes it: its last Events from the last one back, whether a Task of it is due, and how long ago each Worker asked for Tasks of its queue. */
async function whyOf(events: readonly object[], hasTask: boolean, polledAgoMs: readonly number[]): Promise<Asked> {
  const client = {
    options: { namespace: "n" },
    workflow: { getHandle: () => ({ describe: async () => ({ taskQueue: "q", runId: "r", raw: { pendingWorkflowTask: hasTask ? { attempt: 2 } : null } }) }) },
    workflowService: {
      describeTaskQueue: async () => ({ pollers: polledAgoMs.map((ms) => ({ lastAccessTime: { seconds: Math.floor((Date.now() - ms) / 1_000), nanos: 0 } })) }),
      getWorkflowExecutionHistoryReverse: async () => ({ history: { events }, nextPageToken: null }),
    },
  };
  return await whySilent(client as never, "I");
}
const [due, begun] = [{ workflowTaskScheduledEventAttributes: {} }, { workflowTaskStartedEventAttributes: {} }];
/** `temporal.api.enums.v1.TimeoutType`. */
const timeout = { startToClose: 1, scheduleToStart: 2 } as const;
for (const [what, expected, events, hasTask, polled] of [
  ["nobody has asked for its Tasks for over 90 s", silence.away, [due], true, [91_000, 200_000]],
  ["nobody ever asked", silence.away, [due], true, []],
  ["it has nothing to do and its Worker does not come to the question", silence.waits, [], false, [30_000]],
  ["the Worker that held it is gone and the others have not come to it", silence.waits, [due, { workflowTaskTimedOutEventAttributes: { timeoutType: timeout.scheduleToStart } }, due], true, [1_000]],
  ["a Task of it was only given back", silence.waits, [{ workflowTaskFailedEventAttributes: { failure: { applicationFailureInfo: { type: "GivenBack" } } } }, begun, due], true, [1_000]],
  ["its step does not come to an end", silence.silent, [due, { workflowTaskTimedOutEventAttributes: { timeoutType: timeout.startToClose } }, begun, due], true, [1_000]],
  ["its step fails", silence.silent, [due, { workflowTaskFailedEventAttributes: { failure: { message: "no" } } }, begun, due], true, [1_000]],
  ["a step failed before the last one that succeeded", silence.waits, [due, { workflowTaskCompletedEventAttributes: {} }, begun, due, { workflowTaskFailedEventAttributes: { failure: { message: "no" } } }], true, [1_000]],
] as const) test(`why an instance does not answer: ${what}`, async () => { assert.equal(await whyOf(events, hasTask, polled), expected); });

test("whoever waits for an answer hears after two minutes that the Message is not delivered yet and still being tried, and the same identifier brings the answer", async () => {
  const population = "pending";
  const temporal = new TemporalStandIn({ workflows: Object.fromEntries(Object.entries(workflows).filter(([name]) => name.startsWith("runIntake"))) as never, scheduler: inOrder,
    activities: { ...createIntakeActivities(undefined, true), ...createRoomLocalActivities(), findReceivers: async () => Date.now() - fromMs < 5 * minute ? { kind: "later", effort: noEffort, unasked: true } : { kind: "none", effort: noEffort } } as never });
  const fromMs = temporal.now;
  const heard: { readonly kind: string; readonly code: string | null; readonly afterS: number }[] = [];
  const ask = async (): Promise<void> => {
    const [before, sentMs] = [heard.length, temporal.now];
    void temporal.as("a client", () => sendMessage(temporal.client(), population, "q", publicationOf("m-1", paid, "A"), true)).then(({ kind, code }) => { heard.push({ kind, code, afterS: (temporal.now - sentMs) / 1_000 }); });
    await temporal.settle(() => heard.length > before, { patient: true, limit: 20_000 });
  };
  const shown = (): unknown => (temporal.run(`intake-command:${population}:m-1`)?.memo as Readonly<Record<string, unknown>>)["stillTried"];
  await ask();
  assert.deepEqual([heard[0]?.kind, heard[0]?.code], ["pending", "still-tried"]);
  assert.ok(heard[0]!.afterS >= 120 && heard[0]!.afterS <= 125);
  // Lists show it without a Worker, from the next try on.
  void temporal.as("a clock", async () => { await new Promise((resolve) => { setTimeout(resolve, 31_000); }); });
  const [atMs, made] = [temporal.now, temporal.history.length];
  await temporal.settle(() => temporal.now >= atMs + 31_000, { patient: true, limit: 20_000 });
  assert.deepEqual(shown(), { sinceMs: fromMs });
  assert.deepEqual(temporal.history.slice(made).filter((label) => label.includes("result ")), [], "who has heard so much waits no longer, or its question would stay open at the server");
  while (heard.at(-1)?.kind === "pending" && heard.length < 5) await ask();
  assert.equal(heard.at(-1)?.kind, "noMatch");
  assert.equal(shown(), null);
});
