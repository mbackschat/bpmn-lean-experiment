/**
 * The judge itself (`interleaving-oracle.ts`): wrong runs it must not explain and the right ones beside them. A run is
 * made of the kernel's own answers with one thing falsified, or is one the host made that needs an excuse, with one thing
 * changed that the excuse does not cover; so each verdict that excuses a run has here the wrong run next to it.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { JsonValue } from "@bpmn-lean/temporal-host/host";

import { boundarySequence, boundarySequenceThrowing, wireProgram } from "../../temporal-host/test/fixtures/boundary-sequence.ts";
import { commandIdOf, following, nothing, operationsOf, run, type Json, type Operation, type Outcome, type Plan, type Workload } from "./host-interleavings.ts";
import { known } from "./interleaving-known.ts";
import { Kernel, Verdict, judge } from "./interleaving-oracle.ts";
import { complete, ownWorkload, publish, start } from "./interleaving-workloads.ts";

const broadcast: Json = { kind: "broadcast", commandId: "send", address: { name: "M" }, variables: [] };
const tasks = [["H1", ["M"]], ["H2", []], ["H3", ["M"]], ["H4", []]] as const;
const signals = { moving: await boundarySequence("signal", true, ...tasks) };
const messages = { moving: await boundarySequence("message", true, ...tasks) };

/** When a step was sent, when it was answered and, unless that was the end of it, when it ended. */
type Times = readonly (readonly [issued: number, answered: number, ended?: number])[];

/** The run in which `workload`'s steps, each at its time, did what the kernel does in `order`, by their indexes. */
function made(workload: Workload, times: Times, order: readonly number[]): Outcome {
  const operations = operationsOf(workload).map(({ step, index }): Operation => {
    const [issued, answered, ended = answered] = index < 0 ? [0, 0.5] : times[index]!;
    return { step, index, issued, answered, ended, answer: null };
  });
  const kernel = new Kernel(workload, operations);
  const ran: Operation[] = [];
  for (const operation of [...operations.filter(({ index }) => index < 0), ...order.map((index) => operations.find((other) => other.index === index)!)]) {
    ran.push(operation);
    operation.answer = { value: kernel.lastAnswer(ran), refusal: null, ordinal: null };
  }
  return { operations, states: kernel.result(ran).processStates, stuck: null, unfinished: false, history: [], happened: new Set() };
}

const named = (outcome: Outcome, command: string): Operation => outcome.operations.find(({ step }) => commandIdOf(step) === command)!;
const stateOf = (outcome: Outcome, instanceId: string): JsonValue => outcome.states.find((state) => (state as Json)["instanceId"] === instanceId)!;
/** `outcome` with `state` for its instance's. */
const withState = (outcome: Outcome, state: JsonValue): Outcome => ({ ...outcome,
  states: [...outcome.states.filter((other) => (other as Json)["instanceId"] !== (state as Json)["instanceId"]), state]
    .sort((left, right) => String((left as Json)["instanceId"]) < String((right as Json)["instanceId"]) ? -1 : 1) });
/** `outcome` with `command` as `change` has it. */
const withCommand = (outcome: Outcome, command: string, change: Partial<Operation>): Outcome =>
  ({ ...outcome, operations: outcome.operations.map((operation) => commandIdOf(operation.step) === command ? { ...operation, ...change } : operation) });
const withResolution = (outcome: Outcome, command: string, change: (resolution: Json) => Json): Outcome => {
  const answer = named(outcome, command).answer!;
  const value = answer.value as Json;
  return withCommand(outcome, command, { answer: { ...answer, value: { ...value, resolution: change(value["resolution"] as Json) } as JsonValue } });
};
const verdictOf = (workload: Workload, outcome: Outcome): string => {
  const { verdict, why } = judge(workload, outcome);
  return `${verdict}: ${why}`;
};
const passes = (workload: Workload, outcome: Outcome, verdict: Verdict): void => assert.ok(verdictOf(workload, outcome).startsWith(`${verdict}: `), verdictOf(workload, outcome));
const fails = (workload: Workload, outcome: Outcome): void => passes(workload, outcome, Verdict.Unexplained);

/** The run in which every decision of `plan` was made. */
async function planned(workload: Workload, plan: Plan): Promise<Outcome> {
  const { scheduler, unmet } = following(plan);
  const outcome = await run(workload, scheduler);
  assert.deepEqual(unmet(), []);
  return outcome;
}

/** The known run `id`, as the host makes it. */
async function hosted(id: string, verdict: Verdict): Promise<readonly [Workload, Outcome]> {
  const { workload, plan } = await known.find((entry) => entry.id === id)!.shows.failing!();
  const outcome = await planned(workload, plan);
  passes(workload, outcome, verdict);
  return [workload, outcome];
}

test("a broadcast that an input overlaps is still held to every receiver, told and changed", () => {
  const workload = ownWorkload("three", signals, [start("moving", "One"), start("moving", "Two"), start("moving", "Three"), broadcast, complete("moving", "One", "OnH1M")], 3, 5);
  const times: Times = [[1, 2], [3, 4], [5, 6], [7, 20], [9, 12]];
  const right = made(workload, times, [0, 1, 2, 3, 4]);
  const before = made(workload, times, [0, 1, 2]);
  passes(workload, right, Verdict.Serial);
  const missed = withResolution(withState(right, stateOf(before, "Three")), "send", (resolution) =>
    ({ ...resolution, entries: (resolution["entries"] as readonly Json[]).filter(({ target }) => (target as Json)["processInstanceId"] !== "Three") }));
  fails(workload, missed);
  fails(workload, { ...right, states: before.states });
  fails(workload, withState(right, stateOf(before, "One")));
  // Three waits all through, so no turn can have found it gone.
  fails(workload, withResolution(withState(right, stateOf(before, "Three")), "send", (resolution) => ({ ...resolution,
    entries: (resolution["entries"] as readonly Json[]).map((entry) => (entry["target"] as Json)["processInstanceId"] === "Three" ? { ...entry, kind: "skipped" } : entry) })));
});

test("a Message's failed delivery is excused only by an input to its own receiver, and only as the receiver refuses it", async () => {
  const workload = ownWorkload("two", messages, [start("moving", "One"), start("moving", "Two"), complete("moving", "Two", "H1"), publish("send"), complete("moving", "Two", "H2")], 3, 5);
  const times: Times = [[1, 2], [3, 4], [5, 6], [7, 20], [9, 12]];
  const target = (named(made(workload, times, [0, 1, 2, 3, 4]), "send").answer!.value as Json)["resolution"] as Json;
  const refused = withCommand(made(workload, times, [0, 1, 2, 4]), "send", { answer: { refusal: null, ordinal: 1, gone: true,
    value: { commandId: "send", resolution: { kind: "failed", target: target["target"], outcome: "rejected", code: "unknown-message-subscription" } } as JsonValue } });
  fails(workload, refused);

  const [gone, outcome] = await hosted("receiver gone", Verdict.ReceiverGone);
  // One goes on after `H1`, so neither another refusal nor the one of an instance that has ended is its own.
  for (const code of ["any-other-code", "workflow-closed"]) fails(gone, withResolution(outcome, "send", (resolution) => ({ ...resolution, code })));
  fails(gone, withResolution(outcome, "send", (resolution) => ({ ...resolution, target: { ...resolution["target"] as Json, elementId: "H3M" } })));
  const { issued } = named(outcome, "send");
  fails(gone, withCommand(outcome, "complete H1 of One", { issued: issued - 2, answered: issued - 1, ended: issued - 1 }));
});

test("a command's two possible snapshots are told apart by the receivers they leave to reach", async () => {
  // Found before Five waits again, the command goes to Two, which has moved on; after Two moved on, it goes to Five.
  const workload = ownWorkload("snapshots", messages, [start("moving", "Five"), start("moving", "Two"), complete("moving", "Five", "H1"),
    complete("moving", "Five", "H2"), complete("moving", "Two", "H1"), publish("send")], 3, 6, { callers: [0, 0, 0, 0, 0, 1], registry: { shards: 1, pageEntries: 1 } });
  passes(workload, await planned(workload, { ...nothing, ranks: [["registerPopulation of Process Five #3", 0.5], ["deliverInOrder of Ingress", 0.14]] }), Verdict.ReceiverGone);
});

test("a refusal is excused as told early only before a population command, while an input to the instance is unanswered", async () => {
  const alone = ownWorkload("alone", messages, [start("moving", "One"), complete("moving", "One", "H1", "first"), complete("moving", "One", "H1", "second")], 0, 0);
  fails(alone, made(alone, [[1, 2], [3, 4], [5, 6]], [0, 2, 1]));

  const [workload, outcome] = await hosted("told early", Verdict.ToldEarly);
  const { issued } = named(outcome, "send");
  fails(workload, withCommand(outcome, "start One", { answered: issued - 1, ended: issued - 1 }));
  fails(workload, withState(outcome, { ...stateOf(outcome, "One") as Json, status: "completed" } as JsonValue));
});

test("what was sent after an input's answer may come before the Signals it threw, but not miss what its own commit did", async () => {
  const throwing = { t: await boundarySequenceThrowing("Z", ["T1", []], ["T2", ["M"]]), waits: await boundarySequence("signal", true, ["W", ["Z"]]) };
  const opened = ownWorkload("opened", throwing, [start("t", "One"), complete("t", "One", "T1"), publish("send")], 1, 3, { callers: [0, 0, 0] });
  for (const ended of [4, 6]) fails(opened, made(opened, [[1, 2], [3, 4, ended], [5, 9]], [0, 2, 1]));

  const reached = ownWorkload("reached", throwing, [start("t", "One"), complete("t", "One", "T1"), start("waits", "Late")], 1, 3, { callers: [0, 0, 0] });
  passes(reached, made(reached, [[1, 2], [3, 4, 4], [5, 9]], [0, 1, 2]), Verdict.Serial);
  passes(reached, made(reached, [[1, 2], [3, 4, 6], [5, 9]], [0, 2, 1]), Verdict.LateCascade);
  fails(reached, made(reached, [[1, 2], [3, 4, 4], [5, 9]], [0, 2, 1]));
});

test("what fell between two receivers of a broadcast is held to every receiver, and to the one it concerns", async () => {
  const [workload, outcome] = await hosted("within a fan-out", Verdict.WithinFanOut);
  const waiting = made(workload, [[1, 2], [3, 4], [5, 6], [7, 8]], [0, 1, 2, 3]);
  fails(workload, withState(outcome, stateOf(waiting, "Late")));
  type Entry = { readonly target: Json };
  const entries = (change: (all: readonly Entry[]) => readonly Entry[]) =>
    withResolution(outcome, "send", (resolution) => ({ ...resolution, entries: change(resolution["entries"] as readonly Entry[]) }));
  const of = (instanceId: string) => ({ target }: Entry): boolean => target["processInstanceId"] === instanceId;
  fails(workload, entries((all) => all.filter((entry) => !of("Two")(entry))));
  fails(workload, entries((all) => all.filter((entry) => !of("Late")(entry))));
  fails(workload, entries((all) => [...all.filter(of("One")), ...all.filter(of("Late")), ...all.filter(of("Two")), ...all.filter(of("Late"))]));
  const { issued } = named(outcome, "send");
  fails(workload, withCommand(outcome, "start Late", { issued: issued - 2, answered: issued - 1, ended: issued - 1 }));
});

test("what fell between two receivers of a broadcast is told under a profile that takes no Signal for one occurrence", async () => {
  const [hears, outcome] = await hosted("within a fan-out", Verdict.WithinFanOut);
  const workload = { ...hears, sources: hears.sources.map((source) => {
    const { options, ...program } = source as { readonly options: Json };
    return { ...program, options: { ...options, signalDelivery: "broadcastOnly" } };
  }) } as Workload;
  passes(workload, outcome, Verdict.WithinFanOut);
  fails(workload, withResolution(outcome, "send", ({ entries, ...resolution }) => ({ ...resolution, entries: (entries as readonly JsonValue[]).slice(1) })));
});

test("a broadcast that read its receivers at two instants is held to both inputs having been under way with it", async () => {
  const [workload, outcome] = await hosted("CIB-LIM-0205", Verdict.MixedInstants);
  const { issued, ended } = named(outcome, "send");
  const [moved, later] = [named(outcome, "complete H2 of One"), named(outcome, "complete H1 of Two")].sort((left, right) => left.answered - right.answered) as [Operation, Operation];
  fails(workload, withCommand(outcome, commandIdOf(moved.step), { issued: issued - 2, answered: issued - 1, ended: issued - 1 }));
  fails(workload, withCommand(outcome, commandIdOf(later.step), { issued: ended + 1, answered: ended + 2, ended: ended + 2 }));
  fails(workload, withState(outcome, { ...stateOf(outcome, "Two") as Json, status: "completed" } as JsonValue));
});

test("two orders of one instance's inputs are told apart by the order in which its waits came to stand", async () => {
  const flows = [["Start", "Split"], ["Split", "T1"], ["Split", "T2"], ["T1", "C1"], ["T2", "C2"], ["C1", "U1"], ["C2", "U2"], ["U1", "Join"], ["U2", "Join"], ["Join", "End"]];
  const caught = (id: string): string => `<bpmn:intermediateCatchEvent id="${id}"><bpmn:signalEventDefinition id="${id}D" signalRef="M"/></bpmn:intermediateCatchEvent>`;
  const program = await wireProgram("signal", ["M"], `<bpmn:parallelGateway id="Split"/><bpmn:parallelGateway id="Join"/>${
    ["T1", "T2", "U1", "U2"].map((id) => `<bpmn:userTask id="${id}"/>`).join("")}${caught("C1")}${caught("C2")}${
    flows.map(([from, to], index) => `<bpmn:sequenceFlow id="F${String(index)}" sourceRef="${from!}" targetRef="${to!}"/>`).join("")}`);
  const workload = ownWorkload("parallel", { parallel: program }, [start("parallel", "One"), complete("parallel", "One", "T1"), complete("parallel", "One", "T2"), broadcast], 1, 3);
  const times: Times = [[1, 2], [3, 6], [4, 7], [8, 9]];
  for (const order of [[0, 1, 2, 3], [0, 2, 1, 3]]) passes(workload, made(workload, times, order), Verdict.Serial);
  // Sent one after the other, only one of the two orders is right.
  fails(workload, made(workload, [[1, 2], [3, 4], [5, 7], [8, 9]], [0, 2, 1, 3]));
});
