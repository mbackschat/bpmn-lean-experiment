/**
 * An ingress one of whose Activities fails for good stands and makes the same call again, which Temporal then repeats
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)): the compiled Workflows, Activities
 * and clients run on the stand-in for Temporal, and a test decides which Activity fails, before or after it did its work.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ApplicationFailure } from "@temporalio/activity";

import type { HostConfig } from "../src/host-contract.ts";
import type { PopulationActivities } from "../src/population-contract.ts";
import type { JsonValue } from "../src/port.ts";
import { TemporalStandIn, inOrder } from "./temporal-stand-in.ts";
import { boundarySequence, startedBy, wireProgram } from "./fixtures/boundary-sequence.ts";
import { createdIngress } from "./fixtures/created-ingress.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { PopulationClient, ProcessClient } = await load("client") as typeof import("../src/client.ts");
const { PopulationStandsError } = await load("population-gone") as typeof import("../src/population-gone.ts");
const { NotTakenError } = await load("not-taken") as typeof import("../src/not-taken.ts");
const { deploymentWorkflowId, populationIngressWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");
const { registryCapacity } = await load("population-registry") as typeof import("../src/population-registry.ts");
// A scan reads every registry shard, one after another; one is enough for one instance.
Object.assign(registryCapacity, { shards: 1 });

const code = "host.population.actionFailed";
const config: HostConfig = { scheduling: "external" as HostConfig["scheduling"], effectStartToCloseMs: 60_000, historyEventBudget: null };
const ingressId = populationIngressWorkflowId("P");
/** Takes the Message `M` at its task `H1` any number of times, and opens a task `OnH1M` for each. */
const program = await boundarySequence("message", false, ["H1", ["M"]]);

type Name = keyof PopulationActivities;

/** What an Activity makes of a request the service refuses as invalid (`failingForGood`, `temporal-identifiers.test.ts`). */
const invalid = () => ApplicationFailure.create({ message: "broken", type: "TemporalInvalidArgument" });

/** The host on the stand-in, whose Activity `name` fails for good from `breaks(name)` until `mends()`, `late` once it did its work. */
async function hosted() {
  let broken: { readonly name: Name; readonly late: boolean } | null = null;
  let failures = 0;
  const real = createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 });
  const breakable = Object.fromEntries(Object.entries(real).map(([name, activity]) => [name, async (...given: unknown[]) => {
    const answered = broken?.name === name && !broken.late ? undefined : await (activity as (...args: unknown[]) => Promise<unknown>)(...given);
    if (broken?.name !== name) return answered;
    failures += 1;
    throw invalid();
  }]));
  const temporal = new TemporalStandIn({ workflows, scheduler: inOrder, activities: breakable as ConstructorParameters<typeof TemporalStandIn>[0]["activities"] });
  const [processes, population] = [new ProcessClient(temporal.client(), "q"), new PopulationClient(temporal.client(), "P", config)];
  createdIngress(temporal, config);
  const calling = <T>(call: () => Promise<T>) => {
    const told: { answer?: T; error?: unknown; settled: boolean } = { settled: false };
    void temporal.as("a client", call).then((answer) => { Object.assign(told, { answer, settled: true }); },
      (error: unknown) => { Object.assign(told, { error, settled: true }); });
    return told;
  };
  /** What a call is told while no time passes but what `patient` lets pass. */
  const settled = async <T>(told: ReturnType<typeof calling<T>>, patient = false): Promise<T> => {
    assert.ok(await temporal.settle(() => told.settled, { patient, limit: 5_000 }), `no answer: ${temporal.history.slice(-3).join("; ")}`);
    if (told.error !== undefined) throw told.error;
    return told.answer as T;
  };
  const deploying = (request: string, deployed = program) => calling(() => population.registerDeployment({ deploymentRequestId: request, digest: request, program: deployed }));
  const publishing = (commandId: string, name = "M") => calling(() => population.command("publish", { commandId, address: { name }, criteria: [], variables: [], mode: "any" }));
  const starting = (workflowId = "One", started = program) => calling(() => processes.start({ workflowId, program: started, config, population: { population: "P", deploymentId: 1 },
    start: { kind: "start", commandId: "start", instanceId: workflowId, variables: [] } }));
  return {
    temporal, population, settled, calling, deploying, publishing, starting, failures: () => failures,
    breaks: (name: Name, late = false) => { broken = { name, late }; },
    mends: () => { broken = null; },
    /** Lets time pass until the Activity has failed `count` times in all, and everything that needs no time after it. */
    failed: async (count: number) => {
      assert.ok(await temporal.settle(() => failures >= count, { limit: 5_000 }));
      await temporal.settle(() => false, { patient: false });
    },
    run: () => temporal.run(ingressId)!,
    /** How many Messages the instance took. */
    took: () => (JSON.parse((temporal.peek("One", "hostView", 0) as { readonly text: string }).text) as
      { readonly view: { readonly openWaits: readonly { readonly id: { readonly elementId: string } }[] } }).view.openWaits.filter(({ id }) => id.elementId === "OnH1M").length,
  };
}

/** The host with one instance, which waits at `H1`. */
async function withInstance() {
  const host = await hosted();
  assert.ok("deploymentId" in await host.settled(host.deploying("first"), true));
  assert.equal((await host.settled(host.starting(), true)).outcome, "committed");
  return host;
}

const notTaken = (error: unknown): boolean => error instanceof NotTakenError && error.code === code;
const stands = (error: unknown): boolean => error instanceof PopulationStandsError && error.code === code;
const kindOf = (answer: unknown): unknown => (answer as { readonly resolution?: { readonly kind: string } }).resolution?.kind;

for (const name of ["readCommandRecord", "scanPopulation", "deliverPopulation", "writeCommandRecord"] as const) {
  test(`an ingress whose ${name} fails for good takes nothing new, tells its callers and settles what it took once it works`, async () => {
    const { temporal, settled, publishing, deploying, population, calling, breaks, mends, failed, failures, run, took } = await withInstance();
    breaks(name);
    const first = publishing("m1");
    await failed(1);
    await assert.rejects(settled(first), stands);
    await assert.rejects(settled(publishing("m2")), notTaken);
    await assert.rejects(settled(deploying("second")), notTaken);
    const result = () => settled(calling(() => population.result("m1")));
    assert.deepEqual(await result(), { kind: "pending", standing: code });
    await assert.rejects(settled(publishing("m1")), stands, "a repeat of the command taken");
    await failed(3);
    assert.equal(run().status, "RUNNING");
    mends();
    await temporal.settle();
    assert.equal(failures(), 3);
    const known = await result();
    assert.equal(known.kind === "settled" && kindOf(known.answer), "committed");
    assert.equal(took(), 1);
    assert.equal(kindOf(await settled(publishing("m2"), true)), "committed");
    assert.equal(took(), 2);
  });
}

test("a delivery whose Activity failed for good after the instance took it is not made twice", async () => {
  const { temporal, settled, publishing, breaks, mends, failed, took } = await withInstance();
  breaks("deliverPopulation", true);
  const first = publishing("m1");
  await failed(2);
  await assert.rejects(settled(first), stands);
  mends();
  await temporal.settle();
  assert.equal(took(), 1);
});

test("an instance whose start failed for good after it was made is started once, and the waits it opened are registered", async () => {
  const { temporal, settled, deploying, publishing, breaks, mends, failed } = await hosted();
  assert.ok("deploymentId" in await settled(deploying("started", await startedBy("message", "N", "M")), true));
  breaks("startPopulation", true);
  const first = publishing("m1", "N");
  await failed(2);
  await assert.rejects(settled(first), stands);
  mends();
  await temporal.settle();
  assert.equal([...temporal.executions.values()].filter(([run]) => run!.type === "runProcess").length, 1);
  assert.equal(kindOf(await settled(publishing("m2"), true)), "committed", "the Message reaches the instance");
});

/** What makes an ingress stand with how many calls side by side, each as many as the places for Updates allow. */
const standingWith: readonly (readonly [string, number, (host: Awaited<ReturnType<typeof withInstance>>) => Promise<unknown>])[] = [
  ["the scan of a command", 1, async ({ breaks, publishing }) => { breaks("scanPopulation"); return publishing("m1"); }],
  ["the registration of one instance", 1, async ({ breaks, starting }) => { breaks("registerInShard"); return starting("W1"); }],
  ["the registrations of twelve instances", 10, async ({ breaks, starting }) => {
    breaks("registerInShard");
    return Array.from({ length: 12 }, (_, index) => starting(`W${String(index)}`));
  }],
  ["the records of a deployment", 2, async ({ breaks, deploying }) => {
    breaks("writeKeyShard");
    return deploying("second", await startedBy("message", "N", "M"));
  }],
];
for (const [what, calls, begin] of standingWith) {
  test(`${what}: a standing ingress writes nothing to its history, and continues as new once its calls succeed`, async () => {
    const host = await withInstance();
    const { temporal, run, failures, mends } = host;
    await begin(host);
    const passes = async (minutes: number) => {
      const until = temporal.now + minutes * 60_000;
      await temporal.settle(() => temporal.now >= until, { limit: 50_000 });
    };
    await passes(5);
    assert.equal(run().pending.size, calls);
    run().info.continueAsNewSuggested = true;
    const [events, bytes, failed] = [run().info.historyLength, run().info.historySize, failures()];
    await passes(60);
    assert.deepEqual([run().ordinal, run().info.historyLength - events, run().info.historySize - bytes], [1, 0, 0]);
    assert.ok(failures() - failed >= 55 * calls, "each call is made again each minute");
    mends();
    await temporal.settle();
    assert.deepEqual([run().ordinal, run().status], [2, "RUNNING"]);
  });
}

test("a repeated call an operator failed is made again a minute later, or by the next Run at once, and the ingress goes on", async () => {
  const { temporal, settled, publishing, breaks, mends, failed, failures, run, population, calling } = await withInstance();
  breaks("scanPopulation");
  const first = publishing("m1");
  await failed(3);
  await assert.rejects(settled(first), stands);
  temporal.failActivity(ingressId, "scanPopulation");
  await temporal.settle(() => false, { patient: false });
  assert.deepEqual([failures(), run().ordinal], [3, 1]);
  await failed(4);
  await assert.rejects(settled(publishing("m2")), notTaken);
  run().info.continueAsNewSuggested = true;
  temporal.failActivity(ingressId, "scanPopulation");
  await failed(5);
  assert.equal(run().ordinal, 2);
  await assert.rejects(settled(publishing("m2")), notTaken);
  mends();
  await temporal.settle();
  const result = await settled(calling(() => population.result("m1")));
  assert.equal(result.kind === "settled" && kindOf(result.answer), "committed");
});

/** Throws the Signal `S` as it starts and then waits for the Message `Q`: its chain offers the ingress both. */
const throwing = await wireProgram("message", ["Q"], `<bpmn:intermediateThrowEvent id="Throw"><bpmn:signalEventDefinition id="ThrowD" signalRef="S"/></bpmn:intermediateThrowEvent>
  <bpmn:intermediateCatchEvent id="Wait"><bpmn:messageEventDefinition id="WaitD" messageRef="Q"/></bpmn:intermediateCatchEvent>
  <bpmn:sequenceFlow id="F0" sourceRef="Start" targetRef="Throw"/><bpmn:sequenceFlow id="F1" sourceRef="Throw" targetRef="Wait"/><bpmn:sequenceFlow id="F2" sourceRef="Wait" targetRef="End"/>`, "S");
for (const name of ["registerPopulation", "emitPopulation", "fireTimerStart", "readTimerStart"] as const) {
  test(`an instance or a firing whose ${name} the service refuses as invalid ends, as nothing would cure the call`, async () => {
    const { temporal, breaks, failures, deploying, settled, starting } = await hosted();
    assert.ok("deploymentId" in await settled(deploying("first", throwing), true));
    const instance = name === "registerPopulation" || name === "emitPopulation";
    breaks(name);
    // Nobody answers for the deployment, and the ingress lets four commands wait, so the fifth firing has an answer to read.
    if (name === "readTimerStart") temporal.breaks(deploymentWorkflowId("P", 1));
    const others = name === "readTimerStart" ? 4 : 0;
    const run = instance ? (starting("One", throwing), () => temporal.run("One")!) : (() => {
      const firing = (dueMs: number) => temporal.begin("runTimerStartFiring", { workflowId: `firing at ${String(dueMs)}`, taskQueue: "q", args: [{ population: "P", config, deploymentId: 1, startEvent: "Start", dueMs }] }, null);
      const firings = Array.from({ length: others + 1 }, (_, dueMs) => firing(dueMs));
      return () => firings.at(-1)!;
    })();
    const until = temporal.now + 10 * 60_000;
    await temporal.settle(() => temporal.now >= until || run()?.status === "FAILED", { limit: 5_000 });
    assert.deepEqual([failures(), run().status], [1, "FAILED"]);
  });
}

test("a deployment whose records cannot be written is finished once they can, and one behind it is not taken", async () => {
  const { settled, deploying, breaks, mends, failed, population, calling, publishing } = await hosted();
  breaks("writeKeyShard");
  const [first, second] = [deploying("first"), deploying("second")];
  await failed(1);
  await assert.rejects(settled(second), notTaken);
  assert.ok(!first.settled);
  await assert.rejects(settled(publishing("m1")), notTaken);
  mends();
  const answer = await settled(first, true);
  assert.equal("deploymentId" in answer && answer.deploymentId, 1);
  assert.equal((await settled(calling(() => population.deployments()), true)).length, 1);
  assert.deepEqual((await settled(calling(() => population.deployment("first")), true))?.answer, answer);
});

test("an instance whose registration cannot be written is registered once it can", async () => {
  const { settled, deploying, starting, breaks, mends, failed, publishing } = await hosted();
  assert.ok("deploymentId" in await settled(deploying("first"), true));
  breaks("registerInShard");
  const started = starting();
  await failed(2);
  await assert.rejects(settled(publishing("m1")), notTaken);
  mends();
  assert.equal((await settled(started, true)).outcome, "committed");
  assert.equal(kindOf(await settled(publishing("m2"), true)), "committed");
});

test("an operator's cancellation ends a standing ingress", async () => {
  const { temporal, settled, publishing, breaks, failed, run } = await withInstance();
  breaks("scanPopulation");
  const first = publishing("m1");
  await failed(1);
  await assert.rejects(settled(first), stands);
  temporal.cancel(ingressId);
  await temporal.settle(() => run().status !== "RUNNING", { patient: false });
  assert.notEqual(run().status, "RUNNING");
  await assert.rejects(settled(publishing("m2")), { name: "PopulationGoneError", code: "host.population.ended" });
});
