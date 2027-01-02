/**
 * What a Run of a process chain takes from callers once its Event History fills (`capacity.ts`, `historyFence`). Temporal
 * ends a Run whose history passes its limit, and an Activity that never answers holds the drain, so callers are turned
 * away at the cut, to send their input again, while everything else goes on. The compiled Workflow and client run on the
 * real kernel over the stand-in for Temporal (`temporal-stand-in.ts`), which counts the history and enforces no limit on it.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { CommandResult, HostSnapshot } from "../src/host-contract.ts";
import type { EmitRequest } from "../src/population-contract.ts";
import type { JsonValue } from "../src/port.ts";
import type { RunProcessArgs } from "../src/protocol.ts";
import { boundarySequenceThrowing } from "./fixtures/boundary-sequence.ts";
import { flows, model, service, user } from "./fixtures/service-tasks.ts";
import { TemporalStandIn, inOrder, type Run } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createRunProcess } = await load("workflow-host") as typeof import("../src/workflow-host.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { inputUpdateId } = await load("population-address") as typeof import("../src/population-address.ts");
const { ProcessClient } = await load("client") as typeof import("../src/client.ts");
const { NotTakenError } = await load("not-taken") as typeof import("../src/not-taken.ts");
const { chainCapacity } = await load("capacity") as typeof import("../src/capacity.ts");

const MiB = 1_048_576;
/** The marks at which callers are turned away. */
const cut = { bytes: 16 * MiB, events: 16_000 };
const turnedAway = "host.capacity.history";

const occurrence = (elementId: string) => ({ processInstanceId: "I", elementId, activation: 1 });
const completing = (elementId: string): JsonValue =>
  ({ kind: "command", commandId: `complete-${elementId}`, occurrence: occurrence(elementId), action: { kind: "completeUserTask", values: [] } });
/** About 60 KB of a command for `U` that the kernel answers `unsupported`, so that it commits nothing. */
const refused = (index: number): JsonValue => ({ kind: "command", commandId: `refused-${String(index)}`, occurrence: occurrence("U"),
  action: { kind: "setVariables", local: true, values: ["a", "b", "c", "d"].map((name) =>
    ({ name, value: { kind: "stringList", value: Array.from({ length: 15 }, () => "x".repeat(1_000)) } })) } });

/** The chain of `program`, whose effects answer only when the test says so and whose Signals the ingress defers. */
async function open(program: JsonValue, population = false) {
  const asked: { readonly key: string; readonly answer: () => void }[] = [];
  const settings = { suggests: false };
  /** What the Runs find used as they begin, by their place in the chain. */
  const begins = new Map<number, { readonly bytes: number; readonly events: number }>();
  const answering = ({ key }: { readonly key: string }) => new Promise((resolve) => {
    asked.push({ key, answer: () => { resolve({ kind: "success", outputs: [] }); } });
  });
  const temporal: TemporalStandIn = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, populationPort) },
    activities: {
      executeEffect: answering,
      evaluateScript: answering,
      registerPopulation: async () => ({ kind: "current" }),
      offerEmit: async (_request: EmitRequest) => ({ kind: "deferred", run: "X" }),
    },
    scheduler: { ...inOrder, suggests: () => settings.suggests, pick: (moves) => {
      const run = temporal.run("W");
      const begin = run === undefined || run.begun ? undefined : begins.get(run.ordinal);
      if (run !== undefined && begin !== undefined) fill(run, begin);
      return inOrder.pick(moves);
    } },
  });
  temporal.begin("runProcess", { workflowId: "W", args: [{
    kind: "start", program, config: { scheduling: "durable", historyEventBudget: null },
    population: population ? { population: "P", deploymentId: 1 } : null,
    start: { kind: "start", commandId: "start", instanceId: "I", variables: [] },
  } as unknown as RunProcessArgs] }, null);
  const quiet = async (): Promise<void> => { await temporal.settle(undefined, { patient: false }); };
  await quiet();
  const client = new ProcessClient(temporal.client(), "q");
  const run = (): Run => {
    const current = temporal.run("W")!;
    assert.equal(current.taskFailure, null, "no Workflow Task fails");
    return current;
  };
  return {
    temporal, asked, settings, begins, quiet, run,
    /** Sends a command under the name of its content, as the engine API does; `null` while it waits. */
    send: async (stimulus: JsonValue): Promise<CommandResult | Error | null> => {
      let answered: CommandResult | Error | null = null;
      void temporal.as("a client", () => client.command("W", stimulus, inputUpdateId("command", stimulus)))
        .then((result) => { answered = result; }, (error: unknown) => { answered = error as Error; });
      await quiet();
      return answered;
    },
    snapshot: (): HostSnapshot => JSON.parse((temporal.peek("W", "hostView", 0) as { readonly text: string }).text) as HostSnapshot,
  };
}
type Chain = Awaited<ReturnType<typeof open>>;

/** Has `run` hold what a test says of its history. */
function fill(run: Run, { bytes, events }: { readonly bytes: number; readonly events: number }): void {
  run.info.historySize = bytes;
  run.info.historyLength = events;
}
const isTurnedAway = (answer: unknown): boolean => answer instanceof NotTakenError && answer.code === turnedAway;
const outcome = (answer: CommandResult | Error | null): string | null => answer === null || answer instanceof Error ? null : answer.outcome;

const cancelling: JsonValue = { kind: "cancelInstance", commandId: "cancel", processInstanceId: "I", externallyTerminated: true };
/** A small command for `U` that the kernel answers `unsupported`. */
const small = (index: number): JsonValue => ({ kind: "command", commandId: `small-${String(index)}`, occurrence: occurrence("U"),
  action: { kind: "setVariables", local: true, values: [{ name: "a", value: { kind: "stringList", value: ["x"] } }] } });
/** Beside an Activity that never answers, each mark past which a Run takes no ordinary new input, and what brings `chain` there. */
const marks: readonly (readonly [code: string, reach: (chain: Chain) => Promise<void>])[] = [
  [turnedAway, async (chain) => {
    assert.equal(outcome(await chain.send(small(0))), "unsupported");
    fill(chain.run(), { bytes: 0, events: cut.events });
  }],
  ["host.capacity.updates", async (chain) => {
    for (let sent = 0; sent < chainCapacity.updatesPerRun; sent += 1) assert.equal(outcome(await chain.send(small(sent))), "unsupported", String(sent));
  }],
];
const refusedWith = (answer: unknown): string | null => answer instanceof NotTakenError ? answer.code : null;

/** The User Task `B`, then `U` beside the Service Task `S`, or beside `step` of that name. */
const beside = (step = service("S")): Promise<JsonValue> => model(user("B"), user("U"), step,
  '<bpmn:parallelGateway id="Split"/><bpmn:parallelGateway id="Join"/>',
  flows(["Start", "B"], ["B", "Split"], ["Split", "U"], ["Split", "S"], ["U", "Join"], ["S", "Join"], ["Join", "End"]));
const alone = (): Promise<JsonValue> => model(user("U"), flows(["Start", "U"], ["U", "End"]));

/** An instance in its second Run, which `B`'s completion led to, and whose Activity for `S` does not answer. */
async function hanging(program = beside(), population = false): Promise<Chain & { readonly first: CommandResult | Error | null }> {
  const chain = await open(await program, population);
  chain.settings.suggests = true;
  const first = await chain.send(completing("B"));
  assert.equal(outcome(first), "committed");
  chain.settings.suggests = false;
  assert.deepEqual([chain.run().ordinal, chain.asked.length], [2, 1], "the next Run began the work");
  return { ...chain, first };
}

test("commands that commit nothing alone take a chain from Run to Run, each within its rollover trigger", async () => {
  const chain = await open(await alone());
  for (let sent = 1; sent <= 150; sent += 1) assert.equal(outcome(await chain.send(refused(sent))), "unsupported");
  const runs = chain.temporal.executions.get("W")!;
  assert.equal(runs.length, 3);
  assert.ok(runs.every(({ info }) => info.historySize < chainCapacity.historyBytes));
});

test("an Activity that never answers holds its Run, which turns callers away at the cut and goes on once it answers", async () => {
  const chain = await hanging();
  let sent = 0;
  let answer: CommandResult | Error | null = null;
  do answer = await chain.send(refused(sent += 1)); while (outcome(answer) === "unsupported" && sent < 400);
  assert.ok(isTurnedAway(answer), `the answer to command ${String(sent)}: ${String(answer)}`);
  const { info } = chain.run();
  assert.ok(info.historySize >= cut.bytes && info.historySize < cut.bytes + 2 * chainCapacity.stimulusBytes, String(info.historySize));

  assert.ok(isTurnedAway(await chain.send(completing("U"))), "one that would commit is turned away as well");
  assert.deepEqual([chain.run().ordinal, chain.run().status, chain.asked.length], [2, "RUNNING", 1], "the Activity is neither withdrawn nor asked again");
  const { view, halt } = chain.snapshot();
  assert.deepEqual([view?.status, halt, view?.openWaits.map(({ id }) => id.elementId).sort()], ["running", null, ["S", "U"]], "the open work is there to see");

  chain.asked[0]!.answer();
  await chain.quiet();
  assert.equal(chain.run().ordinal, 3);
  assert.equal(outcome(await chain.send(completing("U"))), "committed", "sent again, it is taken");
  assert.deepEqual(chain.run().closed, { value: { kind: "ended", status: "completed", revision: chain.snapshot().revision } });
});

for (const [mark, used] of [["bytes", { bytes: cut.bytes, events: 100 }], ["events", { bytes: MiB, events: cut.events }]] as const) {
  test(`past the cut in ${mark} an input the chain remembers still gets its first answer, and a new one is turned away`, async () => {
    const chain = await hanging();
    assert.equal(outcome(await chain.send(refused(1))), "unsupported");
    fill(chain.run(), used);
    assert.ok(isTurnedAway(await chain.send(refused(2))));
    assert.deepEqual(await chain.send(completing("B")), chain.first);
    assert.ok(isTurnedAway(await chain.send(refused(2))), "the repeat opens nothing");
    assert.equal(chain.run().ordinal, 2);
  });
}

test("a Run whose history jumps past the cut stands there while it only refuses, and continues as new for the next Update it accepts", async () => {
  // No input the tests know makes this jump; that none can is not shown (`capacity.ts`, `callerHistoryBytes`).
  const chain = await open(await alone());
  assert.equal(outcome(await chain.send(refused(1))), "unsupported");
  fill(chain.run(), cut);
  for (const index of [2, 3, 4]) assert.ok(isTurnedAway(await chain.send(refused(index))));
  await chain.temporal.settle();
  assert.deepEqual([chain.run().ordinal, chain.run().status], [1, "RUNNING"], "no refused call wakes the Run, and no time does");
  void chain.temporal.as("a client", () => chain.temporal.client().workflow.getHandle("W").executeUpdate("settle", { args: [] }));
  await chain.quiet();
  assert.equal(chain.run().ordinal, 2);
  assert.equal(outcome(await chain.send(refused(2))), "unsupported", "sent again, it is taken");
});

test("a Run takes its first input whatever its history holds, and continues as new once for it", async () => {
  for (const used of [cut, { bytes: cut.bytes - 1, events: cut.events - 1 }]) {
    const chain = await open(await alone());
    chain.begins.set(2, used);
    chain.settings.suggests = true;
    assert.equal(outcome(await chain.send(refused(1))), "unsupported");
    chain.settings.suggests = false;
    await chain.quiet();
    assert.equal(chain.run().ordinal, 2, "a Run past the cut from its beginning waits for something to take");
    assert.equal(outcome(await chain.send(refused(2))), "unsupported", "its first input is taken");
    await chain.quiet();
    assert.equal(outcome(await chain.send(refused(3))), "unsupported", "so is the next one");
    assert.equal(chain.run().ordinal, 3);
  }
});

test("a Run whose first input comes beside an Activity that never answers takes that one alone past the cut", async () => {
  const chain = await open(await beside());
  chain.begins.set(2, cut);
  chain.settings.suggests = true;
  assert.equal(outcome(await chain.send(completing("B"))), "committed");
  chain.settings.suggests = false;
  assert.equal(outcome(await chain.send(refused(1))), "unsupported");
  assert.ok(isTurnedAway(await chain.send(refused(2))));
  assert.deepEqual([chain.run().ordinal, chain.asked.length], [2, 1]);
});

test("an ended instance past the cut calls itself closed, answers what it remembers and still continues as new", async () => {
  const chain = await open(await boundarySequenceThrowing("Z", ["B", []]), true);
  const first = await chain.send(completing("B"));
  assert.deepEqual([outcome(first), chain.snapshot().view?.status, chain.snapshot().owed?.signals], ["committed", "completed", 1]);
  fill(chain.run(), cut);
  assert.deepEqual(await chain.send(completing("U")), { outcome: "rejected", code: "workflow-closed", revision: null });
  void chain.temporal.as("the ingress", () => chain.temporal.client().workflow.getHandle("W").executeUpdate("emitWake", { args: [{ run: "X", revisions: [] }] }));
  await chain.quiet();
  assert.equal(chain.run().ordinal, 2, "what the ingress sends wakes the closing Run");
  fill(chain.run(), cut);
  assert.deepEqual(await chain.send(completing("U")), { outcome: "rejected", code: "workflow-closed", revision: null });
  assert.deepEqual(await chain.send(completing("B")), first);
  assert.equal(chain.run().ordinal, 3);
});

for (const [mark, reach] of marks) {
  test(`past ${mark} a cancellation is taken and ends the instance beside an Activity that never answers, and an ordinary input is not`, async () => {
    const chain = await hanging();
    await reach(chain);
    assert.equal(refusedWith(await chain.send(completing("U"))), mark);
    const cancelled = await chain.send(cancelling);
    assert.equal(outcome(cancelled), "committed");
    const { revision, view } = chain.snapshot();
    assert.deepEqual([view?.status, chain.run().ordinal, chain.run().closed], ["cancelled", 2, { value: { kind: "ended", status: "cancelled", revision } }]);
    assert.deepEqual(await chain.send(cancelling), cancelled, "sent again, it is told its commit");
    chain.asked[0]!.answer();
    await chain.quiet();
    assert.deepEqual([chain.snapshot().revision, chain.asked.length], [revision, 1], "the late answer is dropped");
  });
}

// A Script is over within minutes, so there "busy" is true, and nobody waits for a service.
for (const [step, holds] of [[service("S"), true], ['<bpmn:scriptTask id="S" scriptFormat="javascript"><bpmn:script>1</bpmn:script></bpmn:scriptTask>', false]] as const) {
  test(`an input that a full Run refuses is told ${holds ? "that a service is under way" : "of no service while only a Script is"}`, async () => {
    for (const [mark, reach] of marks) {
      const chain = await hanging(beside(step));
      await reach(chain);
      const answer = await chain.send(completing("U"));
      assert.ok(answer instanceof NotTakenError);
      assert.deepEqual([answer.code, answer.waitsForService], [mark, holds]);
    }
  });
}

test("a full Run gives the kernel's own reason for what the kernel rejects, and promises nothing for what it cannot carry out", async () => {
  for (const [mark, reach] of marks) {
    const chain = await hanging();
    const early = await chain.send({ ...completing("S") as object, commandId: "early" } as JsonValue);
    assert.equal(outcome(early), "rejected");
    await reach(chain);
    assert.deepEqual(await chain.send({ ...completing("S") as object, commandId: "late" } as JsonValue), early);
    const answer = await chain.send(small(-1));
    assert.ok(answer instanceof NotTakenError);
    assert.deepEqual([answer.code, answer.waitsForService], [mark, false]);
  }
});

test("past the Updates its population may send it a Run refuses a delivery and a wake without taking them, and still takes a cancellation", async (context) => {
  const chain = await hanging(beside(), true);
  const table = chainCapacity as { updatesPerRun: number; populationUpdatesPerRun: number };
  const { updatesPerRun, populationUpdatesPerRun } = table;
  context.after(() => { Object.assign(table, { updatesPerRun, populationUpdatesPerRun }); });
  assert.equal(outcome(await chain.send(small(0))), "unsupported");
  Object.assign(table, { updatesPerRun: chain.run().updates.size, populationUpdatesPerRun: chain.run().updates.size + 3 });
  const sent = async (name: string, given: unknown): Promise<unknown> => {
    let told: unknown = null;
    void chain.temporal.as("the ingress", () => chain.temporal.client().workflow.getHandle("W").executeUpdate(name, { args: [given] }))
      .then((answer) => { told = answer; }, (error: { readonly cause?: { readonly message?: string; readonly details?: readonly unknown[] } }) => { told = [error.cause?.message, error.cause?.details]; });
    await chain.quiet();
    return told;
  };
  const delivery = (deliveryId: string) => sent("populationDeliver", { reach: "a reach", deliveryId, performing: null,
    delivery: { signal: { address: { tag: "named", name: "Z" }, variables: [], issuer: { tag: "command", commandId: deliveryId }, target: occurrence("nobody") } } });
  const skipped = { outcome: { kind: "skipped" }, handOver: null };
  for (const id of ["one", "two"]) assert.deepEqual(await delivery(id), skipped);
  assert.equal(refusedWith(await chain.send(completing("U"))), "host.capacity.updates", "callers are turned away before");
  assert.equal(await sent("emitWake", { run: "X", revisions: [] }), undefined);
  const taken = [...chain.run().updates.keys()];
  assert.deepEqual(await delivery("three"), ["host.capacity.updates", [{ kind: "skipped" }]], "the refusal says what the delivery would have come to");
  assert.deepEqual((await sent("emitWake", { run: "X", revisions: [] }) as readonly unknown[])[0], "host.capacity.updates");
  assert.deepEqual(await delivery("one"), skipped, "one it knows is answered");
  assert.deepEqual([[...chain.run().updates.keys()].slice(0, taken.length), chain.run().updates.size], [taken, taken.length + 1], "neither refusal took a place");
  assert.equal(outcome(await chain.send(cancelling)), "committed");
  assert.equal(chain.snapshot().view?.status, "cancelled");
});

test("past the cut any input that ends its instance is taken, a completion too, since it withdraws what the Run waits for", async () => {
  const chain = await hanging(model(user("B"), user("U"), service("S"),
    '<bpmn:parallelGateway id="Split"/><bpmn:endEvent id="Stop"><bpmn:terminateEventDefinition/></bpmn:endEvent>',
    flows(["Start", "B"], ["B", "Split"], ["Split", "U"], ["Split", "S"], ["U", "Stop"], ["S", "End"])));
  await marks[0]![1](chain);
  assert.equal(refusedWith(await chain.send(small(1))), turnedAway);
  assert.equal(outcome(await chain.send(completing("U"))), "committed");
  assert.deepEqual(chain.run().closed, { value: { kind: "ended", status: "completed", revision: chain.snapshot().revision } });
});

test("past the cut a cancellation whose publication is too large is refused for that each time, and leaves nothing behind", async () => {
  const chain = await hanging();
  await marks[0]![1](chain);
  const left = () => ({ state: chain.temporal.peek("W", "state", 0), view: chain.temporal.peek("W", "hostView", 0), publication: chain.temporal.peek("W", "publication", 0, 100),
    updates: [...chain.run().updates.keys()], sleeping: chain.temporal.sleeping("W") });
  const before = left();
  const table = chainCapacity as { cancellationPublicationBytes: number };
  const bound = table.cancellationPublicationBytes;
  try {
    table.cancellationPublicationBytes = 100;
    for (const _time of ["first", "again"]) {
      assert.deepEqual(await chain.send(cancelling), { outcome: "rejected", code: "host.capacity.publicationBatch", revision: null });
      assert.deepEqual(left(), before);
    }
  } finally {
    table.cancellationPublicationBytes = bound;
  }
  assert.equal(outcome(await chain.send(cancelling)), "committed");
});

/** `B`, then in a Sub-Process `U` beside the Service Task `S`, both ended by `U`'s completion, then `V`. */
const freeing = (): Promise<JsonValue> => model(user("B"), user("V"),
  `<bpmn:subProcess id="Sub"><bpmn:startEvent id="Begin"/><bpmn:parallelGateway id="Split"/>${user("U")}${service("S")}
    <bpmn:endEvent id="Stop"><bpmn:terminateEventDefinition/></bpmn:endEvent><bpmn:endEvent id="Done"/>
    ${flows(["Begin", "Split"], ["Split", "U"], ["Split", "S"], ["U", "Stop"], ["S", "Done"]).replaceAll('id="F', 'id="G')}</bpmn:subProcess>`,
  flows(["Start", "B"], ["B", "Sub"], ["Sub", "V"], ["V", "End"]));

for (const [mark, reach] of marks) {
  test(`past ${mark} the completion of a task that withdraws the Activity the Run waits for is taken, and the instance goes on in its next Run`, async () => {
    const chain = await hanging(freeing());
    await reach(chain);
    assert.equal(refusedWith(await chain.send(small(-1))), mark, "one that frees nothing is refused");
    const completed = await chain.send(completing("U"));
    assert.equal(outcome(completed), "committed");
    assert.deepEqual([chain.run().ordinal, chain.asked.length, chain.snapshot().view?.openWaits.map(({ id }) => id.elementId)], [3, 1, ["V"]]);
    assert.deepEqual(await chain.send(completing("U")), completed, "sent again, it is told its commit");
    assert.equal(outcome(await chain.send(completing("V"))), "committed");
  });
}

test("every Update an instance takes has a validator, which a full Run may refuse it by", async () => {
  const updates = Object.values(await load("protocol") as object).flatMap((defined) => (defined as { readonly type?: unknown } | null)?.type === "update" ? [(defined as { readonly name: string }).name] : []);
  const { handlers } = (await open(await alone(), true)).run();
  const taken = [...handlers].filter(([name]) => updates.includes(name));
  assert.equal(taken.length, 9, taken.map(([name]) => name).join());
  assert.deepEqual(taken.filter(([, { validator }]) => validator === undefined), []);
});
