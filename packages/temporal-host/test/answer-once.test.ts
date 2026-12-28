/**
 * An input sent under the name of its content (`inputUpdateId`), as the engine API sends every one, takes effect once and
 * is answered as the first time however often it is sent: while its Run lasts by Temporal, after a rollover by what the
 * chain carries (`input-ledger.ts`), after the end by the closed chain's Query. The compiled Workflow and client run on the
 * stand-in for Temporal (`temporal-stand-in.ts`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { CommandResult } from "../src/host-contract.ts";
import type { RecordedInput } from "../src/input-ledger.ts";
import type { JsonValue } from "../src/port.ts";
import type { StartRequest } from "../src/process-port.ts";
import { boundarySequence } from "./fixtures/boundary-sequence.ts";
import * as fx from "./fixtures/capacity-journey.ts";
import { TemporalStandIn, inOrder, type Scheduler } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { ProcessClient } = await load("client") as typeof import("../src/client.ts");
const { inputUpdateId } = await load("population-address") as typeof import("../src/population-address.ts");
const { createMemoryProcessHost } = await load("memory-host") as typeof import("../src/memory-host.ts");
const { createRunProcess } = await load("workflow-host") as typeof import("../src/workflow-host.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { NotTakenError } = await load("not-taken") as typeof import("../src/not-taken.ts");
const { canonicalBytes, chainCapacity } = await load("capacity") as typeof import("../src/capacity.ts");
const ledger = await load("input-ledger") as typeof import("../src/input-ledger.ts");

const program = await boundarySequence("message", true, ["T1", []], ["T2", []], ["T3", []]);
const completing = (elementId: string, commandId = `complete-${elementId}`): JsonValue => ({ kind: "command", commandId,
  occurrence: { processInstanceId: "W", elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] } });

const waiting: Omit<StartRequest, "workflowId"> = { program,
  config: { scheduling: "external" as StartRequest["config"]["scheduling"], effectStartToCloseMs: 60_000, historyEventBudget: null },
  start: { kind: "start", commandId: "start", instanceId: "W", variables: [] } };

/**
 * One instance, which waits at `T1` unless `request` starts another, reached by clients of their own; `scheduler` decides
 * the order of events. Given `resumed`, its Run is the one that continued as new with that argument.
 */
async function begun(scheduler: Partial<Scheduler> = {}, request = waiting, resumed: unknown = null) {
  const temporal = new TemporalStandIn({ workflows, activities: {}, scheduler: { ...inOrder, ...scheduler } });
  const client = new ProcessClient(temporal.client(), "q");
  /** What the calls answer, all made at once and everything they set going over. */
  const answers = async <T>(...calls: readonly (() => Promise<T>)[]): Promise<readonly T[]> => {
    const answered = Promise.all(calls.map((call, index) => temporal.as(`client ${String(index)}`, call)));
    let done = false;
    void answered.then(() => { done = true; }, () => { done = true; });
    await temporal.settle(() => done);
    return answered;
  };
  if (resumed === null) await answers(() => client.start({ workflowId: "W", ...request }));
  else temporal.begin("runProcess", { workflowId: "W", args: [resumed] }, null);
  const send = (stimulus: JsonValue) => (): Promise<CommandResult> => client.command("W", stimulus, inputUpdateId("command", stimulus));
  return { temporal, answers, send, once: async (stimulus: JsonValue) => (await answers(send(stimulus)))[0]! };
}
const rolling: Partial<Scheduler> = { suggests: () => true };
const committed = (result: CommandResult): CommandResult => {
  assert.deepEqual([result.outcome, result.code], ["committed", null]);
  return result;
};

test("an input whose answer was lost is answered as the first time when sent again", async () => {
  const { once } = await begun({ loses: ({ label }) => label === "answer of command W" });
  await assert.rejects(once(completing("T1")), "the answer is lost");
  committed(await once(completing("T1")));
});

test("two callers who send one input at once are told the one commit", async () => {
  const { answers, send } = await begun();
  const [first, second] = await answers(send(completing("T1")), send(completing("T1")));
  assert.deepEqual(committed(first!), second);
});

test("an input sent again after its chain continued as new is answered as the first time, later commits aside", async () => {
  const { temporal, once } = await begun(rolling);
  const first = committed(await once(completing("T1")));
  committed(await once(completing("T2")));
  await temporal.settle();
  assert.ok(temporal.run("W")!.ordinal > 2, "Runs lie between");
  assert.deepEqual(await once(completing("T1")), first);
});

test("an input that comes while its Run ends goes on to the next Run at once, and is taken by that one alone", async () => {
  const late = ({ label }: { readonly label: string }): boolean => label === "command W #2";
  const { temporal, answers, send } = await begun({ ...rolling,
    pick: (open) => Math.max(0, open.findIndex((move) => !move.timer && !late(move))),
    meets: (request, { label }) => late(request) && label.startsWith("task W") });
  await temporal.settle();
  const began = temporal.now;
  const [first, second] = await answers(send(completing("T1")), send(completing("T2")));
  assert.ok(committed(second!).revision! > committed(first!).revision!);
  assert.ok(temporal.now - began < 1_000, "the client does not ask the closed Run for the forty seconds the SDK would");
  const sent = temporal.history.filter((label) => /^command W/u.test(label));
  assert.deepEqual(sent, ["command W", "command W #2", "command W #3"]);
  assert.ok(temporal.history.indexOf("command W #2") < temporal.history.indexOf("command W #3"));
});

test("a cancellation that comes while its Run ends is taken by the next Run alone, and told its commit when sent again after the end", async () => {
  const late = ({ label }: { readonly label: string }): boolean => label === "command W #2";
  const { temporal, answers, send, once } = await begun({ ...rolling,
    pick: (open) => Math.max(0, open.findIndex((move) => !move.timer && !late(move))),
    meets: (request, { label }) => late(request) && label.startsWith("task W") });
  await temporal.settle();
  const cancelling = (commandId: string): JsonValue => ({ kind: "cancelInstance", commandId, processInstanceId: "W", externallyTerminated: true });
  const [first, cancelled] = await answers(send(completing("T1")), send(cancelling("cancel")));
  assert.ok(committed(cancelled!).revision! > committed(first!).revision!);
  await temporal.settle();
  assert.equal(temporal.run("W")!.status, "COMPLETED");
  assert.deepEqual(await once(cancelling("cancel")), cancelled);
  assert.equal((await once(cancelling("another"))).code, "workflow-closed");
});

test("an input sent again after its instance ended is answered as the first time, whichever Run took it", async () => {
  const { temporal, once } = await begun(rolling);
  const answers = [];
  for (const elementId of ["T1", "T2", "T3"]) answers.push(committed(await once(completing(elementId))));
  await temporal.settle();
  assert.equal(temporal.run("W")!.status, "COMPLETED");
  for (const [index, elementId] of ["T1", "T2", "T3"].entries()) assert.deepEqual(await once(completing(elementId)), answers[index]);
});

test("other content under a command identifier is another input, judged on its own", async () => {
  const { temporal, once } = await begun(rolling);
  committed(await once(completing("T1", "same")));
  committed(await once(completing("T2", "same")));
  await temporal.settle();
  const other = { ...completing("T1", "same") as Record<string, JsonValue>, action: { kind: "completeUserTask", values: [{ name: "x", value: { kind: "string", value: "other" } }] } };
  assert.equal((await once(other)).outcome, "rejected");
  committed(await once(completing("T3", "same")));
  await temporal.settle();
  assert.equal((await once(other)).code, "workflow-closed");
});

test("a refused input is judged anew when sent again", async () => {
  const { once } = await begun();
  assert.equal((await once(completing("T2"))).outcome, "rejected", "T2 is not open yet");
  committed(await once(completing("T1")));
  committed(await once(completing("T2")));
});

test("a repeat that meets a full fence after a rollover is an answer still owed, no verdict, and is answered as the first time once there is room", async () => {
  const tasks = Array.from({ length: chainCapacity.updatesInFlight + 2 }, (_, index) => `T${String(index)}`);
  /** The registrations not answered yet, `null` while each is answered at once. */
  let held: (() => void)[] | null = null;
  const temporal = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, populationPort) } as unknown as typeof workflows,
    activities: { registerPopulation: () => new Promise((resolve) => { if (held === null) resolve({ kind: "current" }); else held.push(() => { resolve({ kind: "current" }); }); }) },
  });
  const client = new ProcessClient(temporal.client(), "q");
  const sent = (stimulus: JsonValue): { answer: unknown } => {
    const waits: { answer: unknown } = { answer: null };
    const settled = (answer: unknown): void => { waits.answer = answer; };
    void temporal.as("a client", () => client.command("W", stimulus, inputUpdateId("command", stimulus))).then(settled, settled);
    return waits;
  };
  const once = async (stimulus: JsonValue): Promise<unknown> => {
    const waits = sent(stimulus);
    await temporal.settle();
    return waits.answer;
  };
  const run = temporal.begin("runProcess", { workflowId: "W", args: [{ ...waiting, kind: "start", population: { population: "P", deploymentId: 1 },
    program: await boundarySequence("message", true, ...tasks.map((task) => [task, [`M${task}`]] as [string, string[]])) }] }, null);
  await temporal.settle();
  run.info.continueAsNewSuggested = true;
  const first = committed(await once(completing("T0")) as CommandResult);
  assert.equal(temporal.run("W")!.ordinal, 2, "the Run that took the input is over");

  held = [];
  const waiters = tasks.slice(1, -1).map((task) => sent(completing(task)));
  await temporal.settle();
  assert.deepEqual(waiters.map(({ answer }) => answer), waiters.map(() => null), "every place is taken");
  const refused = await once(completing("T0"));
  assert.ok(refused instanceof Error && !(refused instanceof NotTakenError), `no answer anybody records: ${String(refused)}`);
  assert.match(refused.message, /committed.*still owed/u);
  const other = await once(completing("T0", "another"));
  assert.ok(other instanceof NotTakenError, "an input the chain does not remember is not taken");
  assert.equal(other.code, "host.capacity.updatesInFlight");

  const waited = held;
  held = null;
  for (const answer of waited) answer();
  await temporal.settle();
  for (const { answer } of waiters) committed(answer as CommandResult);
  assert.deepEqual(await once(completing("T0")), first);
});

test("an input whose repeat meets a full fence while its first transmission is still on its way has no verdict, and the next call is told what became of it", async () => {
  const tasks = Array.from({ length: chainCapacity.updatesInFlight + 2 }, (_, index) => `T${String(index)}`);
  const [heldUp, once] = tasks.slice(-2) as [string, string];
  let held: (() => void)[] | null = null;
  let delays = false;
  const temporal = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, populationPort) } as unknown as typeof workflows,
    activities: { registerPopulation: () => new Promise((resolve) => { if (held === null) resolve({ kind: "current" }); else held.push(() => { resolve({ kind: "current" }); }); }) },
    scheduler: { ...inOrder, delays: ({ label }) => {
      const delayed = delays && label.startsWith("command W");
      if (delayed) delays = false;
      return delayed;
    } },
  });
  const client = new ProcessClient(temporal.client(), "q");
  const sent = (task: string): { answer: unknown } => {
    const waits: { answer: unknown } = { answer: null };
    const settled = (answer: unknown): void => { waits.answer = answer; };
    void temporal.as("a client", () => client.command("W", completing(task), inputUpdateId("command", completing(task)))).then(settled, settled);
    return waits;
  };
  temporal.begin("runProcess", { workflowId: "W", args: [{ ...waiting, kind: "start", population: { population: "P", deploymentId: 1 },
    program: await boundarySequence("message", true, ...tasks.map((task) => [task, [`M${task}`]] as [string, string[]])) }] }, null);
  await temporal.settle();
  held = [];
  const waiters = tasks.slice(0, -2).map(sent);
  await temporal.settle();
  assert.deepEqual(waiters.map(({ answer }) => answer), waiters.map(() => null), "every place is taken");
  delays = true;
  const repeated = sent(heldUp);
  await temporal.settle();
  assert.ok(repeated.answer instanceof Error && !(repeated.answer instanceof NotTakenError), String(repeated.answer));
  assert.match(repeated.answer.message, /host\.capacity\.updatesInFlight.*may still be taken/u);
  const single = sent(once);
  await temporal.settle();
  assert.ok(single.answer instanceof NotTakenError, "a call sent once is told at once that nothing was taken");

  const waited = held;
  held = null;
  for (const answer of waited) answer();
  await temporal.settle();
  temporal.arrive();
  await temporal.settle();
  const next = sent(heldUp);
  await temporal.settle();
  committed(next.answer as CommandResult);
  const last = sent(once);
  await temporal.settle();
  committed(last.answer as CommandResult);
  assert.equal(temporal.run("W")!.status, "COMPLETED");
});

test("an input whose repeat the kernel refuses while its first transmission is still on its way has no verdict either", async () => {
  let delays = true;
  const { temporal, answers, send, once } = await begun({ delays: ({ label }) => label === "command W" && delays });
  const [early] = await Promise.allSettled([answers(send(completing("T2")))]);
  assert.match(String((early as PromiseRejectedResult).reason), /unknown-user-task.*may still be taken/u);
  delays = false;
  committed(await once(completing("T1")));
  temporal.arrive();
  await temporal.settle();
  committed(await once(completing("T2")));
});

test("a chain that ended before it took any input still answers that it remembers none", async () => {
  const temporal = new TemporalStandIn({ activities: {},
    workflows: { runProcess: createRunProcess({ ...kernelPort, admit: () => "refused-here" }, populationPort) } as unknown as typeof workflows });
  temporal.begin("runProcess", { workflowId: "W", args: [{ ...waiting, kind: "start", population: null }] }, null);
  await temporal.settle();
  assert.equal(temporal.run("W")!.status, "COMPLETED");
  let answer: unknown = null;
  const settled = (value: unknown): void => { answer = value; };
  void temporal.as("a client", () => new ProcessClient(temporal.client(), "q").command("W", completing("T1"), inputUpdateId("command", completing("T1")))).then(settled, settled);
  await temporal.settle();
  assert.deepEqual(answer, { outcome: "rejected", code: "workflow-closed", revision: null });
});

const nameOf = (index: number): string => `${ledger.inputIdPrefix}${String(index).padStart(64, "0")}`;
const recorded = (count: number, revision = 1): readonly RecordedInput[] => Array.from({ length: count }, (_, index) => [nameOf(index), revision] as const);

test("the ledger holds commits under a content's name alone, the oldest yielding first", () => {
  assert.deepEqual(ledger.remembered([], "an identifier of the SDK's own", 1), []);
  assert.deepEqual(ledger.remembered([], undefined, 1), []);
  const full = ledger.remembered(recorded(ledger.inputLedgerCapacity), nameOf(9_999), 2);
  assert.equal(full.length, ledger.inputLedgerCapacity);
  assert.deepEqual([ledger.answeredInput(full, nameOf(0)), ledger.answeredInput(full, nameOf(9_999))], [null, { outcome: "committed", code: null, revision: 2 }]);
  // At their widest, as admission counts them, and one byte short of one more.
  const widest = recorded(100, Number.MAX_SAFE_INTEGER);
  assert.deepEqual(ledger.carriedInputs(widest, ledger.inputLedgerReserveBytes), widest.slice(-ledger.inputLedgerReserve));
  assert.equal(ledger.carriedInputs(widest, ledger.inputLedgerReserveBytes * 65 / 64 - 1).length, ledger.inputLedgerReserve);
});

for (const [when, scheduler] of [["before", {}], ["after", rolling]] as const) {
  test(`an input that committed and yielded in its chain's memory is refused when sent again ${when} the next rollover`, async () => {
    const first = await begun({ ...rolling, loses: ({ label }) => label === "answer of command W" });
    await assert.rejects(first.once(completing("T1")), "the answer is lost");
    await first.temporal.settle();
    const args = first.temporal.run("W")!.args as { readonly carry: { inputs: readonly RecordedInput[] } };
    assert.deepEqual(args.carry.inputs.map(([name]) => name), [inputUpdateId("command", completing("T1"))], "it committed");
    // As many inputs later as the chain remembers beside it; the next one makes it yield.
    args.carry.inputs = [...args.carry.inputs, ...recorded(ledger.inputLedgerCapacity - 1)];
    const { temporal, once } = await begun(scheduler, waiting, args);
    const { ordinal } = temporal.run("W")!;
    committed(await once(completing("T2")));
    await temporal.settle();
    assert.equal(temporal.run("W")!.ordinal > ordinal, when === "after");
    assert.equal((await once(completing("T1"))).outcome, "rejected");
  });
}

for (const [closes, later] of [["runs on", []], ["closed", ["T2", "T3"]]] as const) {
  test(`an input whose answer the client did not hear is answered by the Run that took it, though the chain forgot it since and ${closes}`, async () => {
    // The first answer does not arrive, and the client, which is there still, makes the same call again after a while.
    const { temporal, send, once } = await begun({ ...rolling, repeats: ({ label }) => label === "answer of command W" });
    let told: CommandResult | null = null;
    const first = temporal.as("the client that hears nothing", send(completing("T1"))).then((answer) => { told = answer; });
    const carried = () => (temporal.run("W")!.args as { readonly carry?: { inputs: readonly RecordedInput[] } }).carry;
    assert.ok(await temporal.settle(() => carried()?.inputs[0]?.[0] === inputUpdateId("command", completing("T1"))), "it committed and its Run is over");
    // As many inputs later as the chain remembers.
    carried()!.inputs = recorded(ledger.inputLedgerCapacity);
    for (const elementId of later) committed(await once(completing(elementId)));
    assert.equal(told, null);
    await temporal.settle(() => told !== null);
    await first;
    assert.ok(temporal.history.includes("  repeated: answer of command W"));
    committed(told!);
    await temporal.settle();
    assert.equal(temporal.run("W")!.status, closes === "closed" ? "COMPLETED" : "RUNNING");
    // The loss of a whole call stays one: the next call asks the Run that is current, which has forgotten the input.
    assert.equal((await once(completing("T1"))).outcome, "rejected");
  });
}

test("a chain that fills its continuation argument still takes its input and rolls over with the newest names", async () => {
  const { program: large, inputs, last } = await fx.continuationCase();
  const filling = { program: large, config: { ...waiting.config, historyEventBudget: 1 }, start: inputs[0]! };
  const knob = await fx.continuationKnob(async (candidate) => {
    const host = createMemoryProcessHost({ taskQueue: "q" });
    await host.start({ workflowId: "W", ...filling });
    for (const stimulus of inputs.slice(1)) await host.command("W", stimulus);
    return (await host.command("W", last(candidate))).outcome === "committed";
  });
  const { temporal, once } = await begun({}, filling);
  for (const stimulus of inputs.slice(1)) committed(await once(stimulus));
  await temporal.settle();
  // The same chain, had it taken as many inputs as it remembers.
  const args = temporal.run("W")!.args as { readonly carry: { inputs: readonly RecordedInput[] } };
  args.carry.inputs = recorded(ledger.inputLedgerCapacity);
  const resumed = await begun({}, filling, args);
  const exact = committed(await resumed.once(last(knob)));
  await resumed.temporal.settle();
  const carried = resumed.temporal.run("W")!.args as typeof args;
  assert.ok(canonicalBytes(carried) <= chainCapacity.continuationBytes);
  const names = carried.carry.inputs;
  assert.ok(names.length >= ledger.inputLedgerReserve && names.length < ledger.inputLedgerCapacity, `${String(names.length)} names carried`);
  assert.deepEqual(names.at(-1), [inputUpdateId("command", last(knob)), exact.revision]);
  assert.deepEqual(names.at(-2), recorded(ledger.inputLedgerCapacity).at(-1), "the newest are kept");
});
