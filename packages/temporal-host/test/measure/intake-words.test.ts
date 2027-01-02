/** PROBE, never merged: the real instance with its side of a stored question and of a Message that is left as a stored word, over the stand-in for Temporal. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ProcessClient } from "@bpmn-lean/temporal-host/client";

import type { HostConfig, HostSnapshot } from "../../src/host-contract.ts";
import type { CommandOutcome, WordAnswer, WordMessage } from "../../src/intake.ts";
import type { EffectResult, JsonValue } from "../../src/port.ts";
import { TemporalStandIn, condition, defineSignal, getExternalWorkflowHandle, inOrder, setHandler } from "../temporal-stand-in.ts";
import { completionOf, documents, keyOf, keyedPublicationOf, modelsOfCosts, paid, publicationOf, startOf } from "./throughput-model.ts";

Object.assign(process.env, { INTAKE_PER_SECOND: "1000", INTAKE_BY: "word" });
const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { createRunProcess } = await load("workflow-host") as typeof import("../../src/workflow-host.ts");
const { createHostActivities } = await load("activities") as typeof import("../../src/activities.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../../src/population-port.ts");
const workflows = await load("intake-workflows") as typeof import("../../src/intake-workflows.ts");
const { createIntakeActivities, createIntakeLocalActivities, createRoomLocalActivities } = await load("intake-activities") as typeof import("../../src/intake-activities.ts");
const { sendMessage } = await load("intake-client") as typeof import("../../src/intake-client.ts");
const config: HostConfig = { scheduling: "durable" as HostConfig["scheduling"], historyEventBudget: null };

function world(population: string, program: JsonValue, port = populationPort) {
  const heard: (readonly [string, WordAnswer])[] = [];
  const temporal = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, port), ...Object.fromEntries(Object.entries(workflows).filter(([name]) => name.startsWith("runIntake"))),
      /** Leaves the words that it is given, one after the other, and hears the answers. */
      leaves: async ({ to, words }: { readonly to: string; readonly words: readonly WordMessage[] }) => {
        setHandler(defineSignal<[string, WordAnswer]>("intakeWordAnswer") as never, ((id: string, answer: WordAnswer) => { heard.push([id, answer]); }) as never);
        for (const word of words) { const before = heard.length; await getExternalWorkflowHandle(to).signal(defineSignal("intakeWord") as never, word); await condition(() => heard.length > before); }
      } } as never,
    activities: { ...createHostActivities({ scriptTimeoutMs: 1_000, effects: async () => ({ kind: "success", outputs: [] }) as unknown as EffectResult }),
      ...createIntakeActivities(), ...createIntakeLocalActivities(), ...createRoomLocalActivities() } as never, scheduler: inOrder });
  const client = temporal.client();
  const processes = new ProcessClient(client, "q");
  const did = async <T>(call: () => Promise<T>, until?: () => boolean): Promise<T> => {
    const held: { answer?: T; error?: unknown; isOver: boolean } = { isOver: false };
    void temporal.as("a client", call).then((answer) => { held.answer = answer; held.isOver = true; }, (error: unknown) => { held.error = error; held.isOver = true; });
    await temporal.settle(until ?? (() => held.isOver), { patient: true, limit: 5_000 });
    await temporal.settle(undefined, { patient: false, limit: 5_000 });
    if (held.error !== undefined) throw held.error;
    return held.answer as T;
  };
  return { temporal, heard,
    start: (id: string) => did(() => processes.start({ workflowId: id, program, config, population: { population, deploymentId: 1 }, start: startOf(id) })),
    complete: (id: string, task: string) => did(() => processes.command(id, completionOf(id, task, 1, []))),
    send: (command: Parameters<typeof sendMessage>[3]): Promise<CommandOutcome> => did(() => sendMessage(client, population, "q", command)),
    leave: (from: string, to: string, words: readonly WordMessage[]) => did(async () => { await client.workflow.start("leaves", { workflowId: from, taskQueue: "q", args: [{ to, words }] as never }); }),
    waits: (id: string): readonly string[] => ((JSON.parse((temporal.peek(id, "hostView", 0) as { readonly text: string }).text) as HostSnapshot).view?.openWaits ?? []).map(({ id: { elementId } }) => elementId).sort(),
    signalsTo: (id: string): number => temporal.history.filter((label) => label.includes("intakeWord") && label.includes(id)).length,
    fine: () => { for (const [id, runs] of temporal.executions) for (const run of runs) assert.equal(run.taskFailure, null, `no Workflow Task of ${id} fails: ${String(run.taskFailure)}`); } };
}
const word = (from: string, at: number, command: JsonValue, take?: WordMessage["take"]): WordMessage =>
  ({ from, id: `${from}/${String(at)}`, name: paid, publication: populationPort.decodeCommand("publish", command as never).command, ...take === undefined ? {} : { take } });

test("the real instance takes the one Message that is left at it, in the large model too, and a repeat hears the same", async () => {
  for (const [name, program] of [[paid, await modelsOfCosts.waits(paid)], [documents, await modelsOfCosts.large()]] as const) {
    const all = world(`words-${name}`, program);
    await all.start("A");
    await all.start("B");
    if (name === documents) assert.deepEqual([all.waits("A").length, all.waits("A").filter((id) => /^(Soft|Hard|Final|Remind|Late|Deadline)_/u.test(id)).length], [16, 10], `open waits, and the Timers among them: ${all.waits("A").join()}`);
    const taken = await all.send(publicationOf("m", name, "A"));
    assert.deepEqual([taken.kind, taken.effort.questions], ["committed", 0], "nobody was asked");
    assert.deepEqual([(await all.send(publicationOf("m", name, "A"))).kind, (await all.send(publicationOf("m-2", name, "A"))).kind], ["committed", "noMatch"]);
    assert.equal((await all.send(keyedPublicationOf("m-3", name, keyOf("B")))).kind, "committed", "its key's line goes on");
    if (name === documents) assert.ok(all.waits("A").length >= 12 && !all.waits("A").includes("Host_Receive"), all.waits("A").join());
    all.fine();
  }
});

test("the instance changes nothing for a question, for a Message that comes too late or whose waits are others, and takes one command's Message once", async () => {
  const all = world("words-take", await modelsOfCosts.waits(paid));
  await all.start("A");
  const [now, command] = [all.temporal.now, publicationOf("m", paid, "A")];
  await all.leave("C", "A", [word("C", 1, command), word("C", 2, command, { waits: [], untilMs: now + 60_000 }), word("C", 3, command, { waits: [["Waits 1 ", 2]], untilMs: now - 1 })]);
  const [asked, others, late] = all.heard.map(([, answer]) => answer);
  assert.ok(asked?.kind === "waits" && asked.accepts.length === 1, JSON.stringify(asked));
  assert.deepEqual([others?.kind, late?.kind, all.temporal.run("A")?.status], ["waits", "late", "RUNNING"]);
  const waits = asked.waits;
  await all.leave("D", "A", [word("D", 1, command, { waits, untilMs: now + 60_000 })]);
  assert.deepEqual(all.heard.at(-1)?.[1], { kind: "taken", answer: { kind: "committed" } });
  assert.equal(all.temporal.run("A")?.status, "COMPLETED");
  all.fine();
});

test("an instance of the short model goes to its end with a Message left at it", async () => {
  const all = world("words-short", await modelsOfCosts.short());
  await all.start("A");
  await all.complete("A", "Approve");
  assert.equal((await all.send(keyedPublicationOf("m", paid, keyOf("A")))).kind, "committed");
  await all.temporal.settle(() => all.temporal.run("A")?.status === "COMPLETED", { patient: true, limit: 5_000 });
  all.fine();
});
test("the reader takes the model that waits for one person", async () => { assert.ok(await modelsOfCosts.person()); });

/** The Message `bad` breaks the matching, or what follows it, as an error in our own code would. */
const breaking = (at: "messageReceivers" | "messageDelivery"): typeof populationPort => ({ ...populationPort, [at]: (...args: readonly unknown[]) => {
  if (JSON.stringify(args).includes('"breaks"')) throw new TypeError("the matching breaks");
  return (populationPort[at] as (...given: readonly unknown[]) => unknown)(...args);
} });
const breaks = (id: string): JsonValue => JSON.parse(JSON.stringify(publicationOf(id, paid, "A")).replaceAll(`"${id}"`, '"breaks"')) as JsonValue;

test("a question that breaks the matching is refused with a code, by a question and by a stored word, and the instance goes on", async () => {
  const all = world("words-break", await modelsOfCosts.waits(paid), breaking("messageReceivers"));
  await all.start("A");
  const now = all.temporal.now;
  await all.leave("C", "A", [word("C", 1, breaks("x")), word("C", 2, breaks("x"), { waits: [["Waits 1 ", 2]], untilMs: now + 60_000 }), word("C", 3, publicationOf("m", paid, "A"))]);
  const [stored, left, next] = all.heard.map(([, answer]) => answer);
  assert.deepEqual([stored, left], [{ kind: "refused", code: "matching-failed" }, { kind: "refused", code: "matching-failed" }]);
  assert.equal(next?.kind, "waits");
  const ended = await all.send(breaks("x") as never);
  assert.deepEqual([ended.kind, ended.code], ["refused", "matching-failed"], "its sender hears why");
  assert.equal((await all.send(publicationOf("m", paid, "A"))).kind, "committed", "the next Message is taken");
  all.fine();
});

test("a Message that breaks behind its matching, before the instance takes it, is refused with a code too", async () => {
  const all = world("words-break-late", await modelsOfCosts.waits(paid), breaking("messageDelivery"));
  await all.start("A");
  const ended = await all.send(breaks("x") as never);
  assert.deepEqual([ended.kind, ended.code], ["refused", "matching-failed"]);
  assert.equal((await all.send(publicationOf("m", paid, "A"))).kind, "committed");
  all.fine();
});

test("a Message left at a silent instance has its end also where its history cannot be read or a step seems under way for ever", async () => {
  const effort = { looks: 0, parts: 0, questions: 0, again: 0, rounds: 0, givenUp: 0 };
  const never = new Error("the history cannot be read");
  for (const [name, hasRead, kind] of [["unreadable", async () => { throw never; }, "unknown"], ["under way", async () => null, "unknown"], ["unread", async () => false, "refused"]] as const) {
    const ends: (CommandOutcome & { readonly atMs: number })[] = [];
    const temporal = new TemporalStandIn({ scheduler: inOrder,
      workflows: { ...Object.fromEntries(Object.entries(workflows).filter(([type]) => type.startsWith("runIntake"))), silent: async () => { await condition(() => false); },
        runIntakeCommand: async (args: Parameters<typeof workflows.runIntakeCommand>[0]) => { const outcome = await workflows.runIntakeCommand(args); ends.push({ ...outcome, atMs: Date.now() }); return outcome; } } as never,
      activities: { ...createIntakeActivities(), ...createIntakeLocalActivities(), ...createRoomLocalActivities(), hasRead, seeSilent: async () => "silent", endedOf: async () => [],
        findReceivers: async () => ({ kind: "only", target: { instance: "S", isTroubled: false }, waits: [["W", 1]], heard: [], effort }) } as never });
    const begunMs = temporal.now;
    void temporal.as("a client", async () => {
      await temporal.client().workflow.start("silent", { workflowId: "S", taskQueue: "q", args: [] });
      await temporal.client().workflow.start("runIntakeCommand", { workflowId: "C", taskQueue: "q", args: [{ population: "words-end", command: {}, look: { name: paid, vars: [] }, turn: null, asks: "word" }] as never });
    });
    await temporal.settle(() => ends.length > 0 || temporal.now > begunMs + 3_600_000, { patient: true, limit: 20_000 });
    assert.equal(ends[0]?.kind, kind, name);
    assert.ok(ends[0]!.atMs - begunMs < 25 * 60_000, `${name}: ${String((ends[0]!.atMs - begunMs) / 1_000)} s`);
  }
});
