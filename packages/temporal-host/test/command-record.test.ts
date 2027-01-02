/**
 * A population command sent again gets its first answer, and no instance changes, however many other commands the ingress
 * settled since and however often it continued as new: its first answer is recorded in a Workflow of its own before the
 * ingress settles it (`population-record.ts`). The memory population runs at the real bounds; the compiled Workflows,
 * Activities and clients run on the stand-in for Temporal (`temporal-stand-in.ts`), their ingress's ledger kept so small
 * that a few commands and one rollover make it forget.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { WorkflowUpdateFailedError } from "@temporalio/client";
import { MockActivityEnvironment } from "@temporalio/testing";

import type { HostConfig } from "../src/host-contract.ts";
import type { CommandAnswer, CommandReading, PopulationRefusal, PopulationResult } from "../src/population-contract.ts";
import type { SettledCommand, Unrecorded } from "../src/population-record.ts";
import type { JsonValue, PopulationPort } from "../src/port.ts";
import { boundarySequence, startedBy } from "./fixtures/boundary-sequence.ts";
import { TemporalStandIn, inOrder, type Scheduler } from "./temporal-stand-in.ts";
import { boundWith, createdIngress } from "./fixtures/created-ingress.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { ProcessClient, PopulationClient } = await load("client") as typeof import("../src/client.ts");
const { createMemoryProcessHost } = await load("memory-host") as typeof import("../src/memory-host.ts");
const { commandRecordWorkflowId, populationCommandDigest, populationIngressWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");
const { fittedIngress, ingressContinuationBytes, restingIngressBytes } = await load("population-carry") as typeof import("../src/population-carry.ts");
const { widestNotices } = await load("signal-notices") as typeof import("../src/signal-notices.ts");
const driver = await load("population") as typeof import("../src/population.ts");
const { emptyIngress, populationCapacity } = driver;
const { historyBudget } = await load("population-history") as typeof import("../src/population-history.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { MemoryPopulation, heldChains } = await load("population-memory") as typeof import("../src/population-memory.ts");
const { registryCapacity } = await load("population-registry") as typeof import("../src/population-registry.ts");
const { canonicalBytes, chainCapacity } = await load("capacity") as typeof import("../src/capacity.ts");
// A scan reads every registry shard, one after another; one is enough for a few instances.
Object.assign(registryCapacity, { shards: 1 });

const config: HostConfig = { scheduling: "external" as HostConfig["scheduling"], historyEventBudget: null };
const ingressId = populationIngressWorkflowId("P");

type Command = JsonValue & { readonly commandId: string };
const publication = (commandId: string, name = "M", mode = "executionsOnly"): Command =>
  ({ commandId, address: { name }, criteria: [], variables: [], mode });
const starting = (instanceId: string): JsonValue => ({ kind: "start", commandId: "start", instanceId, variables: [] });
const completing = (instanceId: string, elementId: string): JsonValue => ({ kind: "command", commandId: `complete ${elementId}`,
  occurrence: { processInstanceId: instanceId, elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] } });
const mismatch = { kind: "rejected", code: "command-content-mismatch" };

const settledAs = (answer: CommandAnswer | PopulationRefusal): CommandAnswer => "refused" in answer ? assert.fail(answer.refused) : answer;
const resolutionOf = (answer: CommandAnswer | PopulationRefusal): JsonValue => settledAs(answer).resolution;
/** The instance a delivery reached. */
const targetOf = (answer: CommandAnswer | PopulationRefusal): unknown =>
  (resolutionOf(answer) as { readonly target?: { readonly processInstanceId: string } }).target?.processInstanceId;

/** A Process that waits for the event `M` at its task `H1` and for nothing at `H2`. */
const waits = (event: "message" | "signal") => boundarySequence(event, true, ["H1", ["M"]], ["H2", []]);

/** The memory host's population with two deployments: it answers `publish`ed Messages, and `others` reach nobody. */
async function memory() {
  const host = createMemoryProcessHost({ taskQueue: "q", now: () => 0 });
  const population = host.createPopulation("P", config);
  const program = await waits("message");
  assert.ok("deploymentId" in await population.registerDeployment({ deploymentRequestId: "r", label: null, digest: "d", program }));
  let sent = 0;
  return {
    population, publish: (commandId: string, name?: string) => population.command("publish", publication(commandId, name)),
    start: (instanceId: string) => host.start({ workflowId: instanceId, program, config, population: { population: "P", deploymentId: 1 }, start: starting(instanceId) }),
    others: async (count: number) => {
      for (const last = sent + count; sent < last; sent += 1) {
        assert.deepEqual(resolutionOf(await population.command("publish", publication(`${String(sent).padStart(8, "0")}-0000-4000-8000-000000000000`, "nobody"))),
          { kind: "noMatch" });
      }
    },
  };
}

test("a publication sent again after 900 others is answered as the first time and reaches nobody else", async () => {
  const { publish, start, others, population } = await memory();
  await start("One");
  const first = await publish("m1");
  assert.equal(targetOf(first), "One");
  await start("Two");
  await others(900);
  assert.deepEqual(await population.result("m1"), { kind: "settled", answer: first });
  assert.deepEqual(resolutionOf(await publish("m1")), resolutionOf(first));
});

test("a command is not told that it conflicts with itself after a refusal of its identifier with other content", async () => {
  const { publish, start, others, population } = await memory();
  await start("One");
  const first = await publish("m1");
  await others(600);
  assert.deepEqual(resolutionOf(await publish("m1", "other")), mismatch);
  await others(600);
  assert.deepEqual(await population.result("m1"), { kind: "settled", answer: first }, "the identifier belongs to the first command");
  assert.deepEqual(resolutionOf(await publish("m1")), resolutionOf(first));
  assert.deepEqual(resolutionOf(await publish("m1", "other")), mismatch);
});

test("whoever names the content of a command hears its answer, or that the identifier belongs to another one", async () => {
  const { publish, start, others, population } = await memory();
  await start("One");
  const first = await publish("m1");
  const [own, other] = ["M", "other"].map((name) => populationCommandDigest("publish", publication("m1", name)));
  assert.deepEqual(await population.result("m1", own), { kind: "settled", answer: first });
  assert.deepEqual(await population.result("m1", other), { kind: "otherContent" });
  assert.deepEqual(resolutionOf(await publish("m1", "other")), mismatch);
  assert.deepEqual(await population.result("m1", other), { kind: "otherContent" }, "the refusal of its own sending says no more");
  assert.deepEqual(await population.result("m2", other), { kind: "unknown" });
  await others(900);
  assert.deepEqual([await population.result("m1", own), await population.result("m1", other)], [{ kind: "settled", answer: first }, { kind: "otherContent" }]);
});

/** Room beside the answer in flight for the queue and the last command or two. */
const smallLedger = boundWith(1_200, config);

/**
 * The host over the stand-in, `scheduler` deciding what is lost and which Workflow Task tells its Run to continue as new,
 * its ingress's continuation bound lowered to `continuationBytes`, `null` for the real one.
 */
function hosted(scheduler: Partial<Scheduler> = {}, continuationBytes: number | null = smallLedger) {
  const temporal = new TemporalStandIn({ workflows, scheduler: { ...inOrder, ...scheduler },
    nameOf: (type) => type === "runPopulationIngress" ? "Ingress" : type === "runCommandRecord" ? "CommandRecord" : null,
    activities: { ...createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 }) } });
  const processes = new ProcessClient(temporal.client(), "q");
  const population = new PopulationClient(temporal.client(), "P", config);
  createdIngress(temporal, config, { continuationBytes });
  /** What `call` answers, everything it set going over. */
  const answered = async <T>(call: () => Promise<T>): Promise<T> => {
    let settled: { readonly value: T } | { readonly error: unknown } | undefined;
    void temporal.as("a client", call).then((value) => { settled = { value }; }, (error: unknown) => { settled = { error }; });
    await temporal.settle();
    if (settled === undefined) return assert.fail(`no answer: ${temporal.history.slice(-3).join("; ")}`);
    if ("error" in settled) throw settled.error;
    return settled.value;
  };
  const command = (kind: string, content: Command) => answered(() => population.command(kind, content));
  const run = () => temporal.run(ingressId)!;
  const held = (commandId: string) => temporal.peek(ingressId, "populationResult", commandId, null) as PopulationResult;
  let sent = 0;
  const other = () => command("publish", publication(`other ${String(sent += 1)}`, "nobody"));
  const programs = new Map<number, JsonValue>();
  return {
    temporal, run, command, population, processes, answered,
    /** Lets the ingress forget `commandId`: others settle, and it continues as new until neither its ledger nor its Run holds it. */
    forget: async (commandId: string) => {
      for (let round = 0; held(commandId).kind !== "unknown"; round += 1) {
        assert.ok(round < 5, `the ingress still holds ${commandId}`);
        for (let index = 0; index < 4; index += 1) await other();
        // An answer read by a Query alone is carried on while it is young.
        temporal.now += populationCapacity.answerUnreadMs;
        const { ordinal } = run();
        run().info.continueAsNewSuggested = true;
        await other();
        assert.ok(run().ordinal > ordinal);
      }
    },
    deploy: async (program: JsonValue) => {
      const deployed = await answered(() => population.registerDeployment({ deploymentRequestId: `r${String(programs.size)}`, label: null, digest: "d", program }));
      if ("refused" in deployed) return assert.fail(deployed.refused);
      programs.set(deployed.deploymentId, program);
      return deployed;
    },
    start: async (instanceId: string, deploymentId = 1) => assert.equal((await answered(() => processes.start({ workflowId: instanceId,
      program: programs.get(deploymentId)!, config, population: { population: "P", deploymentId }, start: starting(instanceId) }))).outcome, "committed"),
    complete: async (instanceId: string, elementId: string) =>
      assert.equal((await answered(() => processes.command(instanceId, completing(instanceId, elementId)))).outcome, "committed"),
    /** How many instances run or ran. */
    instances: () => [...temporal.executions.values()].filter(([first]) => first!.type === "runProcess").length,
    /** Whether `instanceId` has left the task its event interrupts. */
    reached: (instanceId: string) => (temporal.peek(instanceId, "hostView", 0) as { readonly text: string }).text.includes("OnH1M"),
  };
}

test("a publication delivered first starts no instance when sent again once only a Message start is left", async () => {
  const { deploy, start, command, forget, instances } = hosted();
  await deploy(await waits("message"));
  await deploy(await startedBy("message", "M"));
  await start("One");
  const first = await command("publish", publication("m1", "M", "any"));
  assert.equal(targetOf(first), "One");
  await forget("m1");
  assert.deepEqual(resolutionOf(await command("publish", publication("m1", "M", "any"))), resolutionOf(first));
  assert.equal(instances(), 1);
});

test("a broadcast sent again after a new wait opened reaches nobody", async () => {
  const { deploy, start, command, forget, reached } = hosted();
  await deploy(await waits("signal"));
  await start("One");
  const broadcast = { commandId: "b1", address: { name: "M" }, variables: [] };
  const first = await command("broadcast", broadcast);
  assert.ok(reached("One"));
  await start("Two");
  await forget("b1");
  assert.deepEqual(resolutionOf(await command("broadcast", broadcast)), resolutionOf(first));
  assert.ok(!reached("Two"));
});

test("a publication that started an instance starts none from a later deployment when sent again", async () => {
  const { deploy, command, forget, instances } = hosted();
  const program = await startedBy("message", "M");
  await deploy(program);
  const first = await command("publish", publication("m1", "M", "any"));
  assert.equal(instances(), 1);
  assert.equal((await deploy(program)).deploymentId, 2);
  await forget("m1");
  assert.deepEqual(resolutionOf(await command("publish", publication("m1", "M", "any"))), resolutionOf(first));
  assert.equal(instances(), 1);
});

test("a Timer firing whose answer was lost is told of the instance it started, not that its occurrence is consumed", async () => {
  const { temporal, deploy, forget, instances, command } = hosted();
  const { deployedAtMs } = await deploy(await startedBy("timer", "T"));
  temporal.now = deployedAtMs + 1_000;
  const occurrence = { deploymentId: 1, startEvent: "Start", dueMs: deployedAtMs + 1_000 };
  const first = await command("timerStart", { commandId: "firing", ...occurrence });
  assert.equal(instances(), 1);
  await forget("firing");
  const firing = temporal.begin("runTimerStartFiring", { workflowId: "firing", args: [{ population: "P", config, ...occurrence }] }, null);
  await temporal.settle(() => firing.status !== "RUNNING");
  const { value } = firing.closed as { readonly value: CommandAnswer };
  assert.deepEqual(value.resolution, resolutionOf(first));
  assert.equal(instances(), 1);
});

test("a command that matched nothing matches nothing when sent again, and its identifier with other content is refused", async () => {
  const { deploy, start, command, forget, reached } = hosted();
  await deploy(await waits("message"));
  assert.deepEqual(resolutionOf(await command("publish", publication("m1"))), { kind: "noMatch" });
  await start("One");
  await forget("m1");
  assert.deepEqual(resolutionOf(await command("publish", publication("m1", "M", "any"))), mismatch);
  assert.deepEqual(resolutionOf(await command("publish", publication("m1"))), { kind: "noMatch" });
  assert.ok(!reached("One"));
});

/**
 * What goes wrong while a command is under way: the answer that is lost, once, or the answer after which the next
 * Workflow Task tells the ingress's Run to end, `""` for the task that takes the command; `name` is the Message's.
 */
const faults: readonly (Readonly<{ what: string; name: string } & ({ loses: string } | { endsAfter: string })>)[] = [
  { what: "the look's answer is lost", name: "M", loses: "readCommandRecord of Ingress" },
  { what: "the write's answer is lost", name: "M", loses: "writeCommandRecord of Ingress" },
  { what: "the answer to the start of the record's Workflow is lost", name: "M", loses: "start CommandRecord" },
  { what: "the Run ends before the look", name: "M", endsAfter: "" },
  { what: "the Run ends after the look", name: "M", endsAfter: "readCommandRecord of Ingress" },
  { what: "the Run ends between the delivery and the write", name: "M", endsAfter: "deliverInOrder of Ingress" },
  { what: "the Run ends with the answer still to be written", name: "nobody", endsAfter: "askReceivers of Ingress" },
  { what: "the Run ends after the write", name: "M", endsAfter: "writeCommandRecord of Ingress" },
];

for (const fault of faults) {
  test(`a publication has one effect and one answer though ${fault.what}`, async () => {
    let since: number | null = null;
    let struck = 0;
    const strikes = (label: string | null): boolean => {
      if (since === null || struck > 0) return false;
      const wanted = `answer of ${"loses" in fault ? fault.loses : fault.endsAfter}`;
      const strike = label === null ? wanted === "answer of " || temporal.history.slice(since).some((past) => past.startsWith(wanted)) : label.startsWith(wanted);
      if (strike) struck += 1;
      return strike;
    };
    const { temporal, run, deploy, start, command, forget, reached } = hosted({
      loses: ({ label }) => "loses" in fault && strikes(label),
      suggests: ({ label }) => "endsAfter" in fault && label.startsWith("task Ingress") && strikes(null),
    });
    await deploy(await waits("message"));
    await start("One");
    since = temporal.history.length;
    const first = await command("publish", publication("m1", fault.name));
    assert.deepEqual([struck, run().ordinal], [1, "endsAfter" in fault ? 2 : 1]);
    assert.equal(targetOf(first), fault.name === "M" ? "One" : undefined);
    assert.equal(reached("One"), fault.name === "M");
    await start("Two");
    await forget("m1");
    assert.deepEqual(resolutionOf(await command("publish", publication("m1", fault.name))), resolutionOf(first));
    assert.ok(!reached("Two"));
  });
}

/**
 * An ingress was terminated while its write of the first answer to `m1` was on its way, a second one looked before that
 * write arrived and ran the command again, and then both writes arrived, the older first.
 */
async function writtenTwice(second: Command) {
  let holding = true;
  const host = hosted({ pick: (open) => {
    const free = open.findIndex(({ timer, label }) => !timer && !(holding && label === "start CommandRecord"));
    return free >= 0 ? free : Math.max(0, open.findIndex(({ timer }) => timer));
  } });
  const { temporal, population } = host;
  const looks = () => temporal.history.filter((past) => past.startsWith("answer of readCommandRecord of Ingress")).length;
  await host.deploy(await waits("message"));
  await host.start("One");
  void temporal.as("the first caller", () => population.command("publish", publication("m1"))).catch(() => undefined);
  assert.ok(await temporal.settle(() => temporal.history.some((past) => past.startsWith("writeCommandRecord of Ingress begins")), { patient: false }));
  assert.ok(host.reached("One"));
  temporal.terminate(ingressId);
  // An operator deletes the ended ingress and creates the population again.
  temporal.executions.delete(ingressId);
  createdIngress(temporal, config, { continuationBytes: smallLedger });
  const looked = looks();
  let answer: CommandAnswer | PopulationRefusal | undefined;
  void temporal.as("the second caller", () => population.command("publish", second)).then((given) => { answer = given; });
  // The older write arrives after the look and before the write that follows it.
  await temporal.settle(() => looks() > looked, { patient: false });
  holding = false;
  assert.ok(await temporal.settle(() => answer !== undefined));
  return { ...host, answer: answer! };
}

test("a write that finds the record of an ingress ended meanwhile settles with that one, so its command has one answer", async () => {
  const { command, answer, forget, population, answered } = await writtenTwice(publication("m1"));
  assert.equal(targetOf(answer), "One", "the first ingress delivered it");
  const result = await answered(() => population.result("m1"));
  assert.ok(result.kind === "settled");
  assert.deepEqual(result.answer.resolution, resolutionOf(answer));
  await forget("m1");
  assert.deepEqual(resolutionOf(await command("publish", publication("m1"))), resolutionOf(answer));
});

test("a write that finds the record of other content refuses its own", async () => {
  const { command, answer, forget } = await writtenTwice(publication("m1", "nobody"));
  assert.deepEqual(resolutionOf(answer), mismatch);
  await forget("m1");
  assert.deepEqual(resolutionOf(await command("publish", publication("m1", "nobody"))), mismatch);
  assert.equal(targetOf(await command("publish", publication("m1"))), "One");
});

test("a second write of a record leaves the first standing and answers it", async () => {
  const { temporal, answered } = hosted();
  const { writeCommandRecord } = createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 });
  const record = (digest: string) => ({ digest, answer: { commandId: "m1", ordinal: 1, atMs: 0, resolution: { kind: digest }, chain: null } });
  const write = (digest: string) => answered(() => new MockActivityEnvironment({ taskQueue: "q" }, { client: temporal.client() })
    .run(writeCommandRecord, { population: "P", record: record(digest) }));
  assert.deepEqual(await write("first"), record("first"));
  assert.deepEqual(await write("second"), record("first"));
  assert.equal(temporal.executions.get(commandRecordWorkflowId("P", "m1"))?.length, 1);
});

test("a command's result stays its first answer while a repeat waits, and once the ingress is ended for good", async () => {
  const { temporal, deploy, start, command, forget, population, answered } = hosted();
  await deploy(await waits("message"));
  await start("One");
  const first = settledAs(await command("publish", publication("m1")));
  await forget("m1");
  const result = () => answered(() => population.result("m1"));
  assert.deepEqual(await result(), { kind: "settled", answer: first });
  const named = (name: string) => answered(() => population.result("m1", populationCommandDigest("publish", publication("m1", name))));
  assert.deepEqual([await named("M"), await named("other")], [{ kind: "settled", answer: first }, { kind: "otherContent" }]);
  let read: CommandReading | undefined;
  const looks = temporal.history.length;
  void temporal.as("a caller", () => population.command("publish", publication("m1"))).catch(() => undefined);
  assert.ok(await temporal.settle(() => temporal.history.slice(looks).some((past) => past.startsWith("readCommandRecord of Ingress")), { patient: false }));
  const held = () => (temporal.peek(ingressId, "populationResult", "m1", null) as { readonly kind: string }).kind;
  assert.equal(held(), "pending");
  void temporal.as("a reader", () => population.result("m1")).then((given) => { read = given; });
  temporal.terminate(ingressId);
  await temporal.settle(() => read !== undefined);
  assert.deepEqual(read, { kind: "settled", answer: first });
  assert.equal(held(), "pending", "a closed ingress says so for ever");
  assert.deepEqual(await result(), { kind: "settled", answer: first });
});

test("the memory population answers a command's result from its first answer after a repeat", async () => {
  const { publish, start, others, population } = await memory();
  await start("One");
  const first = await publish("m1");
  await others(900);
  assert.deepEqual(resolutionOf(await publish("m1")), resolutionOf(first));
  assert.deepEqual(await population.result("m1"), { kind: "settled", answer: first });
});

/** One population of a host: a command sent to it under the settings it runs with, and under `other` ones, which it refuses. */
interface RefusingHost {
  readonly name: string;
  readonly command: (content: Command) => Promise<CommandAnswer | PopulationRefusal>;
  readonly underOther: (content: Command) => Promise<CommandAnswer | PopulationRefusal>;
  /** Lets a next Run of the ingress take what follows: in the Run that took a command, Temporal joins its repeat to it before any validator. */
  readonly nextRun: () => Promise<void>;
}
const other: HostConfig = { ...config, historyEventBudget: 5 };

async function refusingHosts(): Promise<readonly RefusingHost[]> {
  const { deploy, command, answered, temporal, run } = hosted({}, null);
  await deploy(await waits("message"));
  const second = new PopulationClient(temporal.client(), "P", other);
  const nextRun = async (): Promise<void> => {
    const { ordinal } = run();
    run().info.continueAsNewSuggested = true;
    await command("publish", publication(`ends Run ${String(ordinal)}`, "nobody"));
    assert.equal(run().ordinal, ordinal + 1);
  };
  const inMemory = createMemoryProcessHost({ taskQueue: "q", now: () => 0 });
  const [first, conflicting] = [inMemory.createPopulation("P", config), inMemory.population("P", other)];
  assert.ok("deploymentId" in await first.registerDeployment({ deploymentRequestId: "r", label: null, digest: "d", program: await waits("message") }));
  return [
    { name: "Temporal", command: (content) => command("publish", content), underOther: (content) => answered(() => second.command("publish", content)), nextRun },
    { name: "memory", command: (content) => first.command("publish", content), underOther: (content) => conflicting.command("publish", content),
      nextRun: async () => undefined },
  ];
}

// Each content is a sending of its own: what is known of one is no news of the other, though they share the identifier.
test("both hosts tell a command refused under other settings what became of its own earlier sending, a refusal of its content included", async () => {
  const refused = "host.population.configurationConflict";
  for (const { name, command, underOther, nextRun } of await refusingHosts()) {
    assert.deepEqual(await underOther(publication("m1")), { refused }, `${name}: nothing was sent before`);
    const first = settledAs(await command(publication("m1")));
    assert.deepEqual(first.resolution, { kind: "noMatch" }, name);
    await nextRun();
    assert.deepEqual(await underOther(publication("m1")), { refused, earlier: { kind: "settled", answer: first } }, name);
    assert.deepEqual(await underOther(publication("m1", "another")), { refused }, `${name}: the other content was never sent`);
    const second = settledAs(await command(publication("m1", "another")));
    assert.deepEqual(second.resolution, mismatch, name);
    await nextRun();
    assert.deepEqual(await underOther(publication("m1", "another")), { refused, earlier: { kind: "settled", answer: second } }, name);
    assert.deepEqual(await underOther(publication("m1")), { refused, earlier: { kind: "settled", answer: first } }, name);
  }
});

test("a caller whose ingress is ended after the command's record was written gets the answer, and an error without a record", async () => {
  for (const written of [true, false]) {
    const { temporal, deploy, start, population } = hosted();
    await deploy(await waits("message"));
    await start("One");
    let told: unknown;
    void temporal.as("a caller", () => population.command("publish", publication("m1"))).then((answer) => { told = targetOf(answer); }, (error: unknown) => { told = error; });
    const reached = written ? "answer of start CommandRecord" : "answer of deliverInOrder of Ingress";
    assert.ok(await temporal.settle(() => temporal.history.some((past) => past.startsWith(reached)), { patient: false }));
    temporal.terminate(ingressId);
    await temporal.settle(() => told !== undefined);
    if (written) assert.equal(told, "One");
    else assert.ok(told instanceof WorkflowUpdateFailedError, String(told));
  }
});

test("other content stays refused while the ingress holds the first answer, though its record is gone", async () => {
  const population = new MemoryPopulation(populationPort, kernelPort.hostView, populationCapacity.receivers, heldChains(new Map()), {
    population: "P", config, rolloverEvents: null, continuationBytes: chainCapacity.continuationBytes, historyBytes: historyBudget.bytes, queryBytes: chainCapacity.queryBytes });
  const send = (name: string): JsonValue => {
    const answered = population.command("m1", "publish", { kind: "publish", ...publication("m1", name) as object } as JsonValue, name, 0);
    return "refused" in answered ? assert.fail(answered.refused) : (answered.answer as { readonly resolution: JsonValue }).resolution;
  };
  assert.deepEqual(send("M"), { kind: "noMatch" });
  assert.deepEqual([...population.records.keys()], ["m1"]);
  population.records.clear();
  assert.deepEqual(send("other"), mismatch);
  assert.deepEqual(send("M"), { kind: "noMatch" });
  assert.equal(population.records.size, 0, "neither is a first answer");
});

test("the widest answer waits for its record beside all the ingress admits, and settles within the continuation bound", () => {
  const frame = { population: "P", config, rolloverEvents: null, continuationBytes: chainCapacity.continuationBytes, historyBytes: historyBudget.bytes, queryBytes: chainCapacity.queryBytes };
  const digest = "d".repeat(64);
  const answer = (pad: number) => ({ commandId: "c", ordinal: 1, atMs: 1, resolution: { kind: "unsupported", code: "x".repeat(pad) }, chain: null });
  const widest = answer(chainCapacity.queryBytes - canonicalBytes({ kind: "settled", answer: answer(0) }));
  const port = { decodeCommand: () => ({ view: { kind: "publish", commandId: "c", definition: null }, command: "publish" }), publicationRefusal: () => widest.resolution,
    renderResolution: (parts: JsonValue) => parts, emptyRegistry: null } as unknown as PopulationPort<never, never, never>;
  type State = import("../src/population.ts").IngressState<never>;
  const queued = (state: State, commandId: string, pad: number) => driver.enqueueCommand(frame, state, commandId, "publish", { pad: "p".repeat(pad) }, digest, []);
  // The counts of its 256 registry shards and what it remembers of thrown Signals at their widest, as the at-rest measure holds room for them.
  const widestCount = { count: registryCapacity.registrations, keys: Number.MAX_SAFE_INTEGER, version: Number.MAX_SAFE_INTEGER };
  let state: State = { ...emptyIngress, registered: Array.from({ length: 256 }, () => widestCount), notices: widestNotices as unknown as State["notices"] };
  for (let pad = 60_000, index = 0; pad >= 1;) {
    const next = queued(state, index === 0 ? "c" : `q${String(index)}`, pad);
    if ("state" in next) [state, index] = [next.state, index + 1];
    else pad = Math.floor(pad / 2);
  }
  const [looking, look] = driver.advance(port, frame, state, 1);
  assert.deepEqual(look, { kind: "readRecord", commandId: "c" });
  const [writing, write] = driver.advance(port, frame, driver.answer(port, frame, looking, { kind: "record", record: null }, 1), 1);
  assert.deepEqual(write, { kind: "writeRecord", record: { digest, answer: widest } });
  assert.equal(restingIngressBytes(frame, writing), restingIngressBytes(frame, looking), "what an admission measures is the same in either step");
  const over = ingressContinuationBytes(port, frame, writing) - frame.continuationBytes;
  assert.ok(over > 0 && over < 256, `the whole passes the bound by ${String(over)} bytes, so its rollover waits for the write`);
  assert.equal(fittedIngress(port, frame, writing), null);
  const settled = driver.answer(port, frame, writing, { kind: "recorded", record: write.record }, 1);
  assert.deepEqual(settled.ledger, [{ kind: "command", commandId: "c", digest, answer: widest }]);
  assert.ok(ingressContinuationBytes(port, frame, settled) <= frame.continuationBytes);
  assert.ok("state" in queued({ ...settled, queue: [] }, "largest", chainCapacity.stimulusBytes - canonicalBytes({ pad: "" })), "the largest command is admitted");
});

/** Only `population-record.ts` makes a first ledger entry or lets a command begin: these do not compile. */
export const unmade = {
  // @ts-expect-error A ledger entry is made from an answer whose record was written.
  settled: { kind: "command", commandId: "c", digest: "d", answer: { commandId: "c", ordinal: 1, atMs: 0, resolution: null, chain: null } } satisfies SettledCommand,
  // @ts-expect-error A command begins once the look found no record.
  unrecorded: {} satisfies Unrecorded,
};
