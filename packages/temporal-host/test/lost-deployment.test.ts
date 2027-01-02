/**
 * A registered deployment whose Workflow answers nobody any more: an operator deleted it, its retention ended after it
 * was terminated, or it closed where no Query of it can be answered. The ingress takes one item at a time, so a scan that
 * waits for such a deployment would stop every later command of the population, those of other Processes too. The compiled
 * Workflows, Activities and clients run on the stand-in for Temporal (`temporal-stand-in.ts`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { startedInstanceId } from "@bpmn-lean/kernel";
import { QueryNotRegisteredError, ServiceError, WorkflowNotFoundError, type Client } from "@temporalio/client";

import type { HostConfig } from "../src/host-contract.ts";
import type { CommandAnswer, PopulationRefusal } from "../src/population-contract.ts";
import type { JsonValue } from "../src/port.ts";
import { startedBy, wireProgram } from "./fixtures/boundary-sequence.ts";
import { listener, receiver } from "./fixtures/closed-receiver.ts";
import { describes } from "./fixtures/described-chain.ts";
import { TemporalStandIn, inOrder, type Move } from "./temporal-stand-in.ts";
import { createdIngress } from "./fixtures/created-ingress.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { ProcessClient, PopulationClient } = await load("client") as typeof import("../src/client.ts");
const { deploymentWorkflowId, processInstanceWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");

const { PopulationStandsError } = await load("population-gone") as typeof import("../src/population-gone.ts");
const { bothLost, mostLost } = await load("population-lost") as typeof import("../src/population-lost.ts");
const { joinScanAnswers } = await load("population-scan") as typeof import("../src/population-scan.ts");
const { askDeployment } = await load("deployment-read") as typeof import("../src/deployment-read.ts");

const lostCode = "host.population.deploymentLost";
const config: HostConfig = { scheduling: "external" as HostConfig["scheduling"], historyEventBudget: null };

/** The Message `M` starts the one, a Timer the other; `signalled` starts by the Signal `S`, which `receiver` throws. */
const byMessage = await startedBy("message", "M");
const byTimer = await startedBy("timer", "T");
const signalled = await wireProgram("message", [], `<bpmn:userTask id="Started"/><bpmn:sequenceFlow id="F0" sourceRef="Start" targetRef="Started"/>
  <bpmn:sequenceFlow id="F1" sourceRef="Started" targetRef="End"/>`, "S",
{ key: "Signalled", starting: `<bpmn:signalEventDefinition id="StartD" signalRef="S"/>` });

/** The deployment each test loses is the first; `receiver` is the second and `listener` the third, each with an instance. */
const first = deploymentWorkflowId("P", 1);
const chainOf = (instanceId: string): string => processInstanceWorkflowId("P", instanceId);
type Activities = ReturnType<typeof createHostActivities>;

/**
 * A population whose first deployment is `losing`, with the instance `R` of `receiver` and `L` of `listener`. `loses`
 * drops answers as `Scheduler.loses` does, and `changed` stands for other Activities than the built ones.
 */
async function hosted(losing: JsonValue = byMessage, { loses = () => false, changed = (real) => real, holds = () => false }: {
  readonly loses?: (move: Move) => boolean; readonly changed?: (real: Activities) => Activities; readonly holds?: (move: Move) => boolean;
} = {}) {
  const pick = (open: readonly Move[]): number => {
    const free = open.findIndex((move) => !move.timer && !holds(move));
    return free >= 0 ? free : Math.max(0, open.findIndex(({ timer }) => timer));
  };
  const temporal = new TemporalStandIn({ workflows, scheduler: { ...inOrder, pick, loses },
    activities: { ...changed(createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 })) } });
  const processes = new ProcessClient(temporal.client(), "q");
  const population = new PopulationClient(temporal.client(), "P", config);
  createdIngress(temporal, config);
  const calling = <T>(call: () => Promise<T>) => {
    const told: { answer?: T; error?: unknown } = {};
    void temporal.as("a client", call).then((answer) => { told.answer = answer; }, (error: unknown) => { told.error = error; });
    return told;
  };
  /** Whether `told` got an answer within the moves an ordinary command makes, far fewer than an Activity repeated without end. */
  const settles = async (told: ReturnType<typeof calling<unknown>>): Promise<boolean> => {
    try {
      return await temporal.settle(() => told.answer !== undefined || told.error !== undefined, { limit: 2_000 });
    } catch {
      return false;
    }
  };
  /** Whether the caller of `told` heard that the population stands with its command. */
  const stands = async (told: ReturnType<typeof calling<unknown>>): Promise<boolean> => await settles(told) && told.error instanceof PopulationStandsError;
  const answer = async <T>(told: ReturnType<typeof calling<T>>): Promise<T> => {
    assert.ok(await settles(told), "no answer");
    if (told.error !== undefined) throw told.error;
    return told.answer!;
  };
  const deploy = async (request: string, program: JsonValue): Promise<number> => {
    const deployed = await answer(calling(() => population.registerDeployment({ deploymentRequestId: request, label: { of: request }, digest: request, program })));
    return "deploymentId" in deployed ? deployed.deploymentId : assert.fail(JSON.stringify(deployed));
  };
  await deploy("first", losing);
  for (const [instanceId, program] of [["R", receiver], ["L", listener]] as const) {
    const deploymentId = await deploy(instanceId, program);
    const start = { kind: "start", commandId: "start", instanceId, at: 1, variables: [] };
    assert.equal((await answer(calling(() => processes.start({ workflowId: chainOf(instanceId), program, config,
      population: { population: "P", deploymentId }, start })))).outcome, "committed");
  }
  const command = (kind: string, content: { readonly commandId: string } & Readonly<Record<string, JsonValue>>) => calling(() => population.command(kind, content));
  const publish = (commandId: string, name: string, definition?: JsonValue) => command("publish",
    { commandId, address: definition === undefined ? { name } : { name, definition }, criteria: [], variables: [], mode: "any" });
  return { temporal, processes, population, calling, stands, answer, deploy, command, publish };
}
type World = Awaited<ReturnType<typeof hosted>>;

/** As an operator deletes the deployment's Workflow, and as the server does when its retention ends. */
function deleted({ temporal }: World, deployment = first): void {
  temporal.terminate(deployment);
  temporal.executions.delete(deployment);
}

const settledAnswer = (answer: CommandAnswer | PopulationRefusal): CommandAnswer => "refused" in answer ? assert.fail(answer.refused) : answer;
const resolutionOf = (answer: CommandAnswer | PopulationRefusal): JsonValue => settledAnswer(answer).resolution;
const refusal = { kind: "rejected", code: lostCode };
const deliveredToL = { kind: "delivered", target: { processInstanceId: "L", elementId: "Heard", activation: 1 } };

/** That the population goes on: the instance `L` takes the Message `Z` that it waits for after the Signal `S`, or nobody does. */
async function goesOn({ answer, publish }: World, resolution: { readonly kind: string }): Promise<void> {
  const { kind } = resolutionOf(await answer(publish("next", "Z", { processKey: "Listener" }))) as { readonly kind: string };
  assert.equal(kind, resolution.kind);
}

test("a Message no instance waits for is refused while a deployment that may start by it is lost, also under its identifier again", async () => {
  const world = await hosted();
  const { answer, deploy, publish } = world;
  deleted(world);
  assert.deepEqual(resolutionOf(await answer(publish("one", "M"))), refusal);
  assert.deepEqual(resolutionOf(await answer(publish("two", "Unknown"))), refusal);
  await goesOn(world, { kind: "noMatch" });
  assert.equal(await deploy("again", byMessage), 4);
  assert.deepEqual(resolutionOf(await answer(publish("one", "M"))), refusal, "the refusal is the identifier's recorded answer");
  const entries = (resolutionOf(await answer(publish("three", "M"))) as { readonly entries: readonly { readonly kind: string; readonly deploymentId: number }[] }).entries;
  assert.deepEqual(entries.map(({ kind, deploymentId }) => [kind, deploymentId]), [["started", 4]]);
});

test("a Signal and a Conditional evaluation are refused before they reach anybody while a deployment is lost", async () => {
  const world = await hosted();
  const { answer, command } = world;
  deleted(world);
  assert.deepEqual(resolutionOf(await answer(command("broadcast", { commandId: "b", address: { name: "S" }, variables: [] }))), refusal);
  assert.deepEqual(resolutionOf(await answer(command("evaluateConditions", { commandId: "e", variables: [] }))), refusal);
  await goesOn(world, { kind: "noMatch" });
});

test("a command that does not need the lost deployment is decided without it", async () => {
  const world = await hosted();
  const { answer, command, publish } = world;
  deleted(world);
  assert.deepEqual(resolutionOf(await answer(publish("key", "M", { processKey: "Listener" }))), { kind: "noMatch" });
  assert.deepEqual(resolutionOf(await answer(publish("ordinal", "M", { deploymentId: 2 }))), { kind: "noMatch" });
  assert.deepEqual(resolutionOf(await answer(command("evaluateConditions", { commandId: "e", definition: { processKey: "Listener" }, variables: [] }))),
    { kind: "rejected", code: "no-conditional-start" });
  assert.deepEqual(resolutionOf(await answer(publish("lost", "M", { deploymentId: 1 }))), refusal);
});

test("a Signal thrown while a command is answered reaches every other receiver, and the answer names the lost deployment", async () => {
  const world = await hosted();
  const { answer, deploy, publish } = world;
  assert.equal(await deploy("signalled", signalled), 4);
  deleted(world);
  const told = settledAnswer(await answer(publish("one", "N")));
  const { kind, cascade } = told.resolution as { readonly kind: string; readonly cascade: readonly { readonly kind: string }[] };
  assert.equal(kind, "committed");
  assert.deepEqual(cascade[0], deliveredToL);
  assert.deepEqual(cascade.map((entry) => entry.kind), ["delivered", "started"]);
  assert.deepEqual(told.lostDeployments, { count: 1, first: 1 });
  await goesOn(world, { kind: "committed" });
});

test("an answer counts the lost deployments and names the lowest, whatever number the scan met first", async () => {
  const world = await hosted();
  const { answer, deploy, publish } = world;
  assert.equal(await deploy("signalled", signalled), 4);
  deleted(world, deploymentWorkflowId("P", 4));
  deleted(world);
  const told = settledAnswer(await answer(publish("one", "N")));
  assert.deepEqual((told.resolution as { readonly cascade: readonly JsonValue[] }).cascade, [deliveredToL]);
  assert.deepEqual(told.lostDeployments, { count: 2, first: 1 });
});

test("the pages of one scan add up their lost deployments, and of several Signals the one that lacked the most is told", () => {
  const page = (lost?: { readonly count: number; readonly first: number }) =>
    ({ kind: "messageStarts", starts: [], ...(lost === undefined ? {} : { lost }) }) as const;
  assert.deepEqual(joinScanAnswers([page(), page({ count: 2, first: 5 }), page(), page({ count: 1, first: 300 })]), page({ count: 3, first: 5 }));
  assert.deepEqual(joinScanAnswers([page(), page()]), page());
  assert.deepEqual(bothLost({ lost: { count: 1, first: 9 } }, { lost: { count: 1, first: 2 } }), { lost: { count: 2, first: 2 } });
  assert.deepEqual(mostLost(null, {}), null);
  assert.deepEqual(mostLost({ count: 1, first: 9 }, { lost: { count: 2, first: 3 } }), { count: 2, first: 3 });
  assert.deepEqual(mostLost({ count: 2, first: 3 }, { lost: { count: 1, first: 1 } }), { count: 2, first: 3 });
  assert.deepEqual(mostLost({ count: 2, first: 3 }, {}), { count: 2, first: 3 });
});

test("an answer whose Signal could ask every deployment names none", async () => {
  const world = await hosted();
  const told = settledAnswer(await world.answer(world.publish("one", "N")));
  assert.deepEqual((told.resolution as { readonly cascade: readonly JsonValue[] }).cascade, [deliveredToL]);
  assert.equal("lostDeployments" in told, false);
});

test("a Signal an instance throws in a step of its own reaches the others while a deployment is lost", async () => {
  const world = await hosted();
  const { answer, calling, processes } = world;
  deleted(world);
  const stimulus = { kind: "deliver", commandId: "own", at: 2_000_000, occurrence: { processInstanceId: "R", elementId: "First", activation: 1 },
    trigger: { kind: "message", channel: { kind: "directMessage", messageId: "N" } } };
  assert.equal((await answer(calling(() => processes.deliver(chainOf("R"), stimulus)))).outcome, "committed");
  await goesOn(world, { kind: "committed" });
});

test("a Timer firing of a lost deployment is refused by what it is: lost while current, superseded once it is not", async () => {
  const world = await hosted(byTimer);
  const { answer, command, deploy } = world;
  const fire = (commandId: string) => answer(command("timerStart", { commandId, deploymentId: 1, startEvent: "Start", dueMs: 1 }));
  deleted(world);
  assert.deepEqual(resolutionOf(await fire("one")), refusal);
  await deploy("again", byTimer);
  assert.deepEqual(resolutionOf(await fire("two")), { kind: "rejected", code: "timer-start-superseded" });
});

test("a client reads the deployments that Temporal still holds, and of a lost one that it is lost", async () => {
  const world = await hosted();
  const { answer, calling, population, deploy } = world;
  deleted(world);
  await deploy("again", byMessage);
  assert.deepEqual((await answer(calling(() => population.deployments()))).map(({ deploymentId }) => deploymentId), [2, 3, 4]);
  assert.deepEqual(await answer(calling(() => population.registered(2))), { deploymentId: 2, program: receiver });
  assert.equal(await answer(calling(() => population.registered(1))), null);
  assert.deepEqual(await answer(calling(() => population.deploymentIds())), [1, 2, 3, 4], "the ordinals tell the lost one too");
  const labelled = async (deploymentId: number) => (await answer(calling(() => population.labelled(deploymentId))))!;
  const last = await labelled(4);
  assert.deepEqual(last, { deploymentId: 4, runId: last.runId, label: { of: "again" } });
  assert.deepEqual([(await labelled(4)).runId === last.runId, (await labelled(3)).runId === last.runId], [true, false], "each has a Run of its own");
  assert.equal(await answer(calling(() => population.labelled(1))), null);
});

/** The instance the Message `M` starts under the command `one`, and the attempts of its start that the deployment is lost before. */
const startedInstance = startedInstanceId("one", 1, "Start");
const entryOf = (answer: CommandAnswer | PopulationRefusal): unknown => {
  const { entries } = resolutionOf(answer) as { readonly entries: readonly { readonly kind: string; readonly code?: string; readonly instanceId?: string }[] };
  return entries.map(({ kind, code, instanceId }) => [kind, code ?? instanceId]);
};

test("a start whose deployment is lost after the scan found it fails with the code and starts nothing", async () => {
  let world: World | null = null;
  const lose = (real: Activities): Activities => ({ ...real, startPopulation: (request) => {
    if (world?.temporal.run(first) !== undefined) deleted(world);
    return real.startPopulation(request);
  } });
  world = await hosted(byMessage, { changed: lose });
  assert.deepEqual(entryOf(await world.answer(world.publish("one", "M"))), [["failed", lostCode]]);
  assert.equal(world.temporal.run(chainOf(startedInstance)), undefined);
  await goesOn(world, { kind: "noMatch" });
});

for (const [how, closes] of [["runs", false], ["closed since", true]] as const) {
  test(`a start whose first answer was lost before its deployment was is told as started by a chain that ${how}`, async () => {
    let world: World | null = null;
    let losses = 0;
    world = await hosted(byMessage, { loses: ({ label }) => {
      if (label !== `answer of populationStart ${chainOf(startedInstance)}` || (losses += 1) !== 1) return false;
      deleted(world!);
      if (closes) world!.temporal.terminate(chainOf(startedInstance));
      return true;
    } });
    assert.deepEqual(entryOf(await world.answer(world.publish("one", "M"))), [["started", startedInstance]]);
    assert.equal(losses, 1);
  });
}

/** How a deployment's Workflow, retained still, comes to answer no Query for good. */
const unanswerable: readonly (readonly [string, (world: World) => Promise<void>])[] = [
  ["closed before its first Workflow Task", async ({ temporal }) => {
    temporal.terminate(first);
    temporal.run(first)!.tasked = false;
  }],
  ["closed while its Workflow Task kept failing", async ({ temporal }) => {
    temporal.run(first)!.taskFailure = new Error("the Worker cannot run it");
    temporal.terminate(first);
  }],
];

for (const [how, close] of unanswerable) {
  test(`a deployment ${how} is lost, although Temporal retains it`, async () => {
    const world = await hosted();
    const { answer, calling, population, publish } = world;
    await close(world);
    assert.deepEqual(resolutionOf(await answer(publish("one", "M"))), refusal);
    assert.deepEqual(settledAnswer(await answer(publish("two", "N"))).lostDeployments, { count: 1, first: 1 });
    assert.equal(await answer(calling(() => population.registered(1))), null);
  });
}

test("a terminated deployment that Temporal retains still starts its instances", async () => {
  const { temporal, answer, publish } = await hosted();
  temporal.terminate(first);
  assert.deepEqual(entryOf(await answer(publish("one", "M"))), [["started", startedInstance]]);
});

/** What may pass, however long it lasts: the deployment is asked again and never told as lost. */
const passing: readonly (readonly [string, (world: World) => void, (world: World) => void])[] = [
  ["runs while its Workflow Task fails", ({ temporal }) => { temporal.run(first)!.taskFailure = new Error("the Worker cannot run it"); },
    ({ temporal }) => { temporal.run(first)!.taskFailure = null; }],
  ["closed and that this Worker cannot replay", ({ temporal }) => { temporal.breaks(first); temporal.terminate(first); }, ({ temporal }) => { temporal.mends(first); }],
];

for (const [how, begins, ends] of passing) {
  test(`a deployment that ${how} is asked until it answers`, async () => {
    const world = await hosted();
    begins(world);
    const sent = world.publish("one", "M");
    assert.ok(await world.stands(sent));
    ends(world);
    assert.deepEqual(entryOf(await world.answer(world.publish("one", "M"))), [["started", startedInstance]]);
  });
}

/** A failure of the service as the SDK's client raises it. */
const failed = (code: number, details: string): Error =>
  new ServiceError("Failed to query Workflow", { cause: Object.assign(new Error(details), { code, details, metadata: {} }) });
const neverAnswers = ["Workflow execution closed before WorkflowTaskStarted event", "Unable to query workflow due to Workflow Task in failed state."]
  .map((details) => failed(9, details));
const status = { RUNNING: 1, COMPLETED: 2, FAILED: 3, CANCELED: 4, TERMINATED: 5, CONTINUED_AS_NEW: 6, TIMED_OUT: 7, PAUSED: 8 } as const;
const closed: readonly (keyof typeof status)[] = ["COMPLETED", "FAILED", "CANCELED", "TERMINATED", "TIMED_OUT"];

/** What a deployment of status `as` is told as whose Queries bring `outcomes` one after another, the last for ever. */
function asked(as: keyof typeof status, ...outcomes: readonly unknown[]) {
  const left = [...outcomes];
  const handle = {
    query: async () => {
      const outcome = left.length > 1 ? left.shift() : left[0];
      if (outcome instanceof Error) throw outcome;
      return outcome;
    },
    describe: async () => ({ status: { name: as, code: status[as] } }),
  };
  return askDeployment({ ...describes(() => null), workflow: { getHandle: () => handle } } as unknown as Client, "P", 1, async (deployment) => deployment.query("summary"));
}

test("only a deployment that is gone, or closed where the server never puts it a Query, is told as lost", async () => {
  assert.equal(await asked("TERMINATED", new WorkflowNotFoundError("workflow not found", first, undefined)), null);
  for (const error of neverAnswers) {
    for (const as of Object.keys(status) as (keyof typeof status)[]) {
      if (closed.includes(as)) assert.equal(await asked(as, error), null, `${as}: ${String(error.cause)}`);
      else await assert.rejects(asked(as, error), error, as);
    }
  }
  const repeated = [failed(4, "deadline exceeded"), failed(14, "unavailable"), failed(9, "Namespace: default is active in cluster: other"),
    failed(9, "Workflow state is not ready to handle the request."), new QueryNotRegisteredError("the replay failed", 3)];
  for (const error of repeated) await assert.rejects(asked("TERMINATED", error), error);
});

test("a deployment that closed after its Query failed is asked once more, since its last Workflow Task may have succeeded", async () => {
  assert.deepEqual(await asked("TERMINATED", neverAnswers[1], { held: true }), { answer: { held: true } });
});

test("the Run that was described as closed is the one asked once more, whatever Run the Workflow has by then", async () => {
  const runs: (string | undefined)[] = [];
  /** Asked by the Workflow's ID alone, the server puts the Query to a Run that fails its Workflow Task; the closed one answers. */
  const handleOf = (_workflowId: string, runId?: string) => ({
    query: async () => {
      runs.push(runId);
      if (runId === undefined) throw neverAnswers[1];
      return { held: true };
    },
    describe: async () => ({ runId: "closed", status: { name: "TERMINATED", code: status.TERMINATED } }),
  });
  assert.deepEqual(await askDeployment({ workflow: { getHandle: handleOf } } as unknown as Client, "P", 1, async (deployment) => deployment.query("summary")),
    { answer: { held: true } });
  assert.deepEqual(runs, [undefined, "closed"]);
});

test("another failed precondition is thrown to be asked again, also when the closed Run is asked once more", async () => {
  for (const error of [failed(9, "Namespace: default is active in cluster: other"), failed(9, "Workflow state is not ready to handle the request.")]) {
    await assert.rejects(asked("TERMINATED", error), error);
    await assert.rejects(asked("TERMINATED", neverAnswers[1], error), error);
  }
});

test("a request that waits for a lost deployment becomes free once its Activity can tell", async () => {
  let old = true;
  /** The scan as it was before it could tell a lost deployment: it only failed, and was asked again. */
  const world: World = await hosted(byMessage, { changed: (real) => ({ ...real,
    askReceivers: (request) => old && request.action.kind === "scanMessageStarts" && request.action.deployments.includes(1)
      ? Promise.reject(new WorkflowNotFoundError("workflow not found", first, undefined)) : real.askReceivers(request) }) });
  const { answer, deploy, publish, stands } = world;
  deleted(world);
  const stuck = publish("one", "M");
  assert.ok(await stands(stuck));
  assert.equal(await deploy("again", byMessage), 4, "a new version is registered meanwhile");
  assert.ok(await stands(publish("one", "M")), "and frees nothing by itself");
  old = false;
  assert.deepEqual(resolutionOf(await answer(publish("one", "M"))), refusal);
  await goesOn(world, { kind: "noMatch" });
});
