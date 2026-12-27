/**
 * What a call between a population's Workflows must not do when it lands after the one that sent it gave it up, and what
 * a hand-off keeps when the ingress continues as new between two of them. The compiled Workflows, Activities and clients
 * run on the stand-in for Temporal (`temporal-stand-in.ts`), and each test says what a caller or an instance sees, so it
 * holds whatever a call carries to prevent it.
 *
 * A late copy is the call an Activity attempt sent before it was abandoned, sent once more as it stood (`Host.late`). One
 * whose Update the host names keeps that name, which Temporal remembers within the Run that took it; any other has the
 * name of its own attempt, as the SDK gives every attempt another.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { Client } from "@temporalio/client";

import type { HostConfig, HostSnapshot } from "../src/host-contract.ts";
import type { CommandAnswer, PopulationRefusal, PopulationResult } from "../src/population-contract.ts";
import type { JsonValue } from "../src/port.ts";
import { boundarySequence, wireProgram } from "./fixtures/boundary-sequence.ts";
import { TemporalStandIn, inOrder } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { ProcessClient, PopulationClient } = await load("client") as typeof import("../src/client.ts");
const { commandRecordWorkflowId, keyedLookup, populationIngressWorkflowId } =
  await load("population-address") as typeof import("../src/population-address.ts");
const { answerReserve, restingIngressBytes } = await load("population-carry") as typeof import("../src/population-carry.ts");
const { emptyIngress, populationCapacity } = await load("population") as typeof import("../src/population.ts");
const { registryCapacity } = await load("population-registry") as typeof import("../src/population-registry.ts");
const { chainCapacity } = await load("capacity") as typeof import("../src/capacity.ts");
// One shard holds every chain, so a test names the shard that a chain's registration meets.
Object.assign(registryCapacity, { shards: 1 });

const config: HostConfig = { scheduling: "external" as HostConfig["scheduling"], effectStartToCloseMs: 60_000, historyEventBudget: null };
const ingressId = populationIngressWorkflowId("P");
/** An ingress this small holds a few short commands, and its ledger yields to them. */
const smallIngress = restingIngressBytes({ population: "P", config, rolloverEvents: null, continuationBytes: 0, historyBytes: 0,
  queryBytes: chainCapacity.queryBytes }, emptyIngress) + answerReserve({ queryBytes: chainCapacity.queryBytes } as never) + 2_000;
/** Longer than three of the commands that fill the ingress, so a hand-off naming it finds no room while two of them wait. */
const longCommandId = "long".repeat(400);

/** An Update as it was sent: `send` sends it as it stood. */
interface Sent {
  readonly to: string;
  readonly name: string;
  readonly args: string;
  readonly send: () => Promise<unknown>;
}
/** Thrown by the scheduler when only held moves, or time, are left. */
const idle = new Error("nothing moves");
type Published = CommandAnswer | PopulationRefusal;

function hosted(continuationBytes: number | null = null) {
  /** The beginnings of the labels whose moves wait until released, and the one of which a single move goes on meanwhile. */
  let held: readonly string[] = [];
  let passing: string | null = null;
  let timed = false;
  let losing: string | null = null;
  const holds = (label: string): boolean => held.some((beginning) => label.startsWith(beginning));
  const temporal = new TemporalStandIn({
    workflows, activities: { ...createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 }) },
    nameOf: (type) => type === "runPopulationIngress" ? "Ingress" : null,
    scheduler: { ...inOrder,
      pick: (open) => {
        const free = open.findIndex(({ timer, label }) => !timer && !holds(label));
        if (free >= 0) return free;
        const next = passing === null ? -1 : open.findIndex(({ label }) => label.startsWith(passing!));
        if (next >= 0) {
          passing = null;
          return next;
        }
        const timer = timed ? open.findIndex((move) => move.timer) : -1;
        if (timer < 0) throw idle;
        return timer;
      },
      loses: ({ label }) => {
        if (losing === null || !label.startsWith(losing)) return false;
        losing = null;
        return true;
      } },
  });

  const sent: Sent[] = [];
  const plain = temporal.client();
  type Update = Readonly<{ args?: readonly unknown[]; updateId?: string }>;
  type Starting = Update & { readonly startWorkflowOperation: { readonly options: { readonly workflowId: string } } };
  const { getHandle, executeUpdateWithStart } = plain.workflow as unknown as {
    getHandle: (workflowId: string) => { executeUpdate: (definition: { readonly name: string }, options: Update) => Promise<unknown> };
    executeUpdateWithStart: (definition: { readonly name: string }, options: Starting) => Promise<unknown>;
  };
  const noted = (to: string, name: string, { args = [] }: Update, send: () => Promise<unknown>): Promise<unknown> => {
    sent.push({ to, name, args: JSON.stringify(args), send });
    return send();
  };
  const client = { ...plain, workflow: { ...plain.workflow,
    getHandle: (workflowId: string) => {
      const handle = getHandle(workflowId);
      return { ...handle, executeUpdate: (definition: { readonly name: string }, options: Update) =>
        noted(workflowId, definition.name, options, () => handle.executeUpdate(definition, options)) };
    },
    executeUpdateWithStart: (definition: { readonly name: string }, options: Starting) =>
      noted(options.startWorkflowOperation.options.workflowId, definition.name, options, () => executeUpdateWithStart(definition, options)),
  } } as unknown as Client;
  temporal.client = () => client;

  const moved = async (withTime: boolean): Promise<void> => {
    timed = withTime;
    await temporal.settle(undefined, { patient: withTime }).catch((error: unknown) => { if (error !== idle) throw error; });
  };
  /** Makes every move that is not held, no time passing. */
  const quiet = (): Promise<void> => moved(false);
  /** Lets everything go on until nothing is left to happen. */
  const over = async (): Promise<void> => {
    held = [];
    await moved(true);
  };
  const processes = new ProcessClient(client, "q");
  const population = new PopulationClient(client, "q", "P", config, null, continuationBytes);
  let calls = 0;
  /** Begins `call` as a client of its own: its answer, which it must have when asked, and the error it failed with, if it did. */
  const begin = <T>(call: () => Promise<T>): { readonly answer: () => T; readonly failure: () => unknown } => {
    let settled: { readonly value: T } | { readonly error: unknown } | undefined;
    calls += 1;
    void temporal.as(`client ${String(calls)}`, call).then((value) => { settled = { value }; }, (error: unknown) => { settled = { error }; });
    return { failure: () => settled !== undefined && "error" in settled ? settled.error : null, answer: () => {
      if (settled === undefined) return assert.fail(`no answer: ${temporal.history.slice(-3).join("; ")}`);
      if ("error" in settled) throw settled.error;
      return settled.value;
    } };
  };
  const answered = async <T>(call: () => Promise<T>): Promise<T> => {
    const begun = begin(call);
    await moved(true);
    return begun.answer();
  };
  const run = (workflowId: string) => temporal.run(workflowId) ?? assert.fail(`no Run of ${workflowId}`);
  const suggest = (workflowId: string): void => { run(workflowId).info.continueAsNewSuggested = true; };
  const command = (kind: string, content: JsonValue & { readonly commandId: string }): Promise<Published> => answered(() => population.command(kind, content));
  const publish = (commandId: string, name: string) => command("publish", publication(commandId, name));
  const programs: JsonValue[] = [];
  let others = 0;
  const other = () => publication(`other ${String(others += 1)}`, "nobody");
  const waitsOf = (instanceId: string): readonly string[] => {
    const { text } = temporal.peek(instanceId, "hostView", 0) as { readonly text: string };
    return (JSON.parse(text) as HostSnapshot).view?.openWaits.map(({ id }) => id.elementId) ?? [];
  };
  return {
    temporal, population, begin, quiet, over, command, publish, run, suggest, waitsOf,
    /** Holds every move whose label begins so, beside those held already. */
    hold: (...beginnings: readonly string[]) => { held = [...held, ...beginnings]; },
    /** Holds nothing that begins so any more. */
    release: (...beginnings: readonly string[]) => { held = held.filter((beginning) => !beginnings.includes(beginning)); },
    /** Tells the ingress's Run to end and lets its command under way go on, so the Run ends once it settled that one. */
    rollOver: async () => {
      suggest(ingressId);
      passing = firstStep;
      await quiet();
      assert.equal(passing, null, "a command is under way");
    },
    /** Loses the next answer whose label begins so: its Activity calls again. */
    lose: (beginning: string) => { losing = beginning; },
    sentTo: (to: string, name: string, args = "") => sent.filter((call) => call.to === to && call.name === name && call.args.includes(args)),
    /** Lands `call` once more, as it stood; whatever its receiver answers, nobody waits for it. */
    late: async (call: Sent | undefined) => {
      if (call === undefined) assert.fail("no such call was sent");
      void temporal.as("an abandoned attempt", call.send).catch(() => undefined);
      await quiet();
    },
    start: async (instanceId: string, program: JsonValue) => {
      if (!programs.includes(program)) {
        programs.push(program);
        const id = String(programs.length);
        const deployed = await answered(() => population.registerDeployment({ deploymentRequestId: id, digest: id, program }));
        assert.ok("deploymentId" in deployed, JSON.stringify(deployed));
      }
      const { outcome } = await answered(() => processes.start({ workflowId: instanceId, program, config,
        population: { population: "P", deploymentId: programs.indexOf(program) + 1 }, start: { kind: "start", commandId: "start", instanceId, variables: [] } }));
      assert.equal(outcome, "committed");
    },
    /** Completes a User Task; `answer` tells that it committed. */
    complete: (instanceId: string, elementId: string, commandId = `complete ${elementId}`) => begin(async () => {
      const occurrence = { processInstanceId: instanceId, elementId, activation: 1 };
      const { outcome } = await processes.command(instanceId, { kind: "command", commandId, occurrence, action: { kind: "completeUserTask", values: [] } });
      assert.equal(outcome, "committed");
    }),
    /** Commands of no effect until the ingress has room for none more; the first is under way, held at its first step. */
    fill: async () => {
      held = [...held, firstStep];
      for (let taken = 0; ; taken += 1) {
        assert.ok(taken < 50, "the ingress never fills");
        const filler = begin(() => population.submit("publish", other()));
        await quiet();
        // The first few wait for their answers.
        const refusal = filler.failure() as { readonly code?: unknown } | null;
        if (refusal === null) continue;
        assert.equal(refusal.code, "host.capacity.continuation");
        assert.ok(taken >= 3, `the ingress holds ${String(taken)} commands`);
        return;
      }
    },
    /** Lets the ingress forget everything up to `commandId`: its ledger yields to other commands, and it continues as new. */
    forget: async (commandId: string) => {
      const known = () => (temporal.peek(ingressId, "populationResult", commandId, null) as PopulationResult).kind !== "unknown";
      for (let round = 0; known(); round += 1) {
        assert.ok(round < 10, `the ingress still holds ${commandId}`);
        for (let index = 0; index < 8; index += 1) await command("publish", other());
        // An answer read by a Query alone is carried on while it is young.
        temporal.now += populationCapacity.answerUnreadMs;
        const { ordinal } = run(ingressId);
        suggest(ingressId);
        await command("publish", other());
        assert.ok(run(ingressId).ordinal > ordinal);
      }
    },
  };
}

/** The label the ingress's first step for a command begins with. */
const firstStep = "readCommandRecord of Ingress";
const publication = (commandId: string, name: string) => ({ commandId, address: { name }, criteria: [], variables: [], mode: "executionsOnly" });

const flow = (source: string, target: string): string => `<bpmn:sequenceFlow id="${source}To${target}" sourceRef="${source}" targetRef="${target}"/>`;
const flows = (nodes: readonly string[]): string => nodes.slice(1).map((target, index) => flow(nodes[index]!, target)).join("");
/** A Process that throws each Signal of `names` after a User Task `T<name>` of its own. */
const thrower = (...names: readonly string[]): Promise<JsonValue> => wireProgram("signal", names,
  `${names.map((name) => `<bpmn:userTask id="T${name}"/><bpmn:intermediateThrowEvent id="Z${name}"><bpmn:signalEventDefinition id="D${name}" signalRef="${name}"/></bpmn:intermediateThrowEvent>`).join("")}${
    flows(["Start", ...names.flatMap((name) => [`T${name}`, `Z${name}`]), "End"])}`);
/** A Process whose task `W` the first Signal of `names` that reaches it interrupts, leading to `OnW<name>`. */
const taker = (...names: readonly string[]): Promise<JsonValue> => boundarySequence("signal", true, ["W", names]);

test("two Signals of one instance keep their order when the ingress continues as new between them", async () => {
  const host = hosted(smallIngress);
  await host.start("Taker", await taker("X", "Y"));
  await host.start("Thrower", await thrower("X", "Y"));
  await host.fill();
  const first = host.complete("Thrower", "TX", longCommandId);
  await host.quiet();
  first.answer();
  assert.deepEqual(host.waitsOf("Taker").filter((id) => id.startsWith("On")), [], "the first Signal waits for room");
  // The Run begins to end and has not told the instance yet, whose second Signal it refuses: the offer is made again later.
  host.hold("emitWake Thrower");
  await host.rollOver();
  host.complete("Thrower", "TY");
  await host.quiet();
  await host.over();
  assert.ok(host.run(ingressId).ordinal > 1);
  assert.deepEqual(host.waitsOf("Taker"), ["OnWX"], "the Signal thrown first interrupts the task that waits for both");
});

test("an instance that waits again as before a registration whose answer was lost is found by what it waits for now", async () => {
  const host = hosted();
  await host.start("Chain", await boundarySequence("message", true, ["H1", ["M"]], ["H2", ["N"]], ["H3", ["M"]]));
  const [shard] = [...host.temporal.executions.keys()].filter((id) => host.run(id).type === "runRegistryShard");
  host.lose("answer of registerPopulation of Chain");
  const away = host.complete("Chain", "H1");
  await host.quiet();
  const registered = host.sentTo(shard!, "registryRegister", "\"Chain\"");
  assert.equal(registered.length, 2, "the second registration reached the shard");
  const back = host.complete("Chain", "H2");
  await host.over();
  away.answer();
  back.answer();
  host.suggest(shard!);
  await host.start("Another", await boundarySequence("message", true, ["H", ["Q"]]));
  await host.late(registered[1]);
  assert.ok(host.run(shard!).ordinal > 1);
  assert.deepEqual([await host.publish("n", "N"), await host.publish("m", "M")].map((answer) => "refused" in answer ? answer.refused
    : (answer.resolution as { readonly kind: string }).kind), ["noMatch", "committed"], "the instance waits for M and no longer for N");
});

test("a Signal the ingress handed back twice is offered again though the first hand-back lands late", async () => {
  const host = hosted(smallIngress);
  await host.start("Taker", await taker("X"));
  await host.start("Thrower", await thrower("X"));
  await host.fill();
  host.complete("Thrower", "TX", longCommandId);
  await host.quiet();
  host.hold("emitPopulation of Thrower");
  await host.rollOver();
  // The second Run defers it too, and ends while that answer is on its way.
  host.release("emitPopulation of Thrower");
  host.hold("answer of emitPopulation of Thrower");
  await host.quiet();
  await host.rollOver();
  assert.equal(host.run(ingressId).ordinal, 3);
  const wakes = host.sentTo("Thrower", "emitWake");
  assert.equal(wakes.length, 2);
  await host.late(wakes[0]);
  await host.over();
  assert.deepEqual(host.waitsOf("Taker"), ["OnWX"], "the Signal reaches the task that waits for it");
});

test("a delivery that lands late changes nothing once its instance continued as new and took 1,024 more", async () => {
  const host = hosted();
  const waits = Array.from({ length: 32 }, (_, index) => String(index));
  await host.start("Chain", await wireProgram("signal", ["S"], `<bpmn:parallelGateway id="Fork"/><bpmn:parallelGateway id="Join"/>${
    flow("Start", "Fork")}${flow("Join", "End")}${waits.map((id) => `<bpmn:userTask id="W${id}"/><bpmn:boundaryEvent id="B${id}" attachedToRef="W${id}"
      cancelActivity="false"><bpmn:signalEventDefinition id="D${id}" signalRef="S"/></bpmn:boundaryEvent><bpmn:endEvent id="E${id}"/>${
      flow("Fork", `W${id}`)}${flow(`W${id}`, "Join")}${flow(`B${id}`, `E${id}`)}`).join("")}`));
  const broadcast = (index: number) => host.command("broadcast", { commandId: `b${String(index)}`, address: { name: "S" }, variables: [] });
  const revision = () => (JSON.parse((host.temporal.peek("Chain", "hostView", 0) as { readonly text: string }).text) as HostSnapshot).revision;
  await broadcast(0);
  const [first] = host.sentTo("Chain", "populationDeliver");
  host.suggest("Chain");
  for (let index = 1; index <= 32; index += 1) await broadcast(index);
  assert.equal(host.sentTo("Chain", "populationDeliver").length, 33 * 32);
  assert.ok(host.run("Chain").ordinal > 1);
  const before = revision();
  await host.late(first);
  assert.equal(revision(), before, "the instance takes a Signal once");
});

/** An instance that threw `Z` to the instance `One` and ended, whose Workflow ID another takes after the retention period. */
async function livedBefore() {
  const host = hosted(smallIngress);
  const [throws, takes] = [await thrower("Z"), await taker("Z")];
  await host.start("One", takes);
  await host.start("Thrower", throws);
  const threw = host.complete("Thrower", "TZ");
  await host.over();
  threw.answer();
  assert.deepEqual([host.waitsOf("One"), host.run("Thrower").status], [["OnWZ"], "COMPLETED"]);
  await host.start("Two", takes);
  return { ...host, again: async () => {
    host.temporal.executions.delete("Thrower");
    await host.start("Thrower", throws);
    return host.complete("Thrower", "TZ");
  } };
}

test("a settlement of an earlier instance that lands late does not take the Signal of the one that has its Workflow ID now", async () => {
  const host = await livedBefore();
  const [settlement] = host.sentTo("Thrower", "emitSettled");
  await host.publish("after", "nobody");
  await host.forget("after");
  // The ingress took the second instance's Signal and has not read it, and the instance does not know yet.
  host.hold("readPopulationIntents of Ingress", "answer of emitPopulation of Thrower");
  await host.again();
  await host.quiet();
  await host.late(settlement);
  await host.over();
  assert.deepEqual(host.waitsOf("Two"), ["OnWZ"], "the Signal of the second instance reaches the task that waits for it");
});

test("the Signal of an instance is handed on though the ingress remembers one of an earlier instance of its Workflow ID", async () => {
  const host = await livedBefore();
  await host.again();
  await host.over();
  assert.deepEqual(host.waitsOf("Two"), ["OnWZ"], "the Signal of the second instance reaches the task that waits for it");
});

test("a command that has the identifier of one whose record expired is delivered and not answered with the old delivery", async () => {
  const host = hosted(smallIngress);
  await host.start("Chain", await boundarySequence("message", false, ["H", ["M"]]));
  await host.publish("m1", "M");
  await host.forget("m1");
  host.temporal.executions.delete(commandRecordWorkflowId("P", "m1"));
  const answer = await host.publish("m1", "M");
  assert.ok("resolution" in answer);
  assert.equal((answer.resolution as { readonly kind: string }).kind, "committed");
  assert.equal(host.waitsOf("Chain").filter((id) => id === "OnHM").length, 2, "each of the two Messages answered as delivered opened a task");
});

test("the registry holds no more instances than its bound when the registration of a withdrawn one lands late", async (context) => {
  const { registrations } = populationCapacity;
  context.after(() => { Object.assign(populationCapacity, { registrations }); });
  Object.assign(populationCapacity, { registrations: 2 });
  const host = hosted();
  const program = await boundarySequence("message", true, ["H1", ["M"]], ["H2", []]);
  await host.start("Stays", program);
  await host.start("Leaves", program);
  const [shard] = [...host.temporal.executions.keys()].filter((id) => host.run(id).type === "runRegistryShard");
  const [registration] = host.sentTo(shard!, "registryRegister", "\"Leaves\"");
  const left = host.complete("Leaves", "H1");
  await host.over();
  left.answer();
  host.suggest(shard!);
  await host.start("Follows", program);
  assert.ok(host.run(shard!).ordinal > 1);
  await host.late(registration);
  const { chains } = host.temporal.peek(shard!, "registryLookup", keyedLookup({ kind: "message", name: "M", channel: null, deployments: null }), null) as
    { readonly chains: readonly string[] };
  assert.deepEqual(chains, ["Follows", "Stays"], "the registry holds the two instances that wait and no third past its bound of two");
});

test("the Signals of two instances and a command keep their order when the ingress continues as new before it takes them", async () => {
  const host = hosted(smallIngress);
  for (const names of ["XY", "XZ", "YZ"]) await host.start(names, await taker(...names));
  await host.start("ThrowsX", await thrower("X"));
  await host.start("ThrowsY", await thrower("Y"));
  await host.fill();
  for (const name of ["X", "Y"]) {
    const threw = host.complete(`Throws${name}`, `T${name}`, longCommandId);
    await host.quiet();
    threw.answer();
  }
  host.hold("emitPopulation of ThrowsX", "emitPopulation of ThrowsY");
  await host.rollOver();
  assert.equal(host.run(ingressId).ordinal, 2);
  host.release(firstStep);
  // A caller whose command is refused while hand-offs wait makes it again.
  const last = host.begin(async () => {
    for (let attempt = 0; attempt < 100; attempt += 1) {
      const outcome = await host.population.submit("broadcast", { commandId: "last", address: { name: "Z" }, variables: [] });
      if (!("refused" in outcome)) return;
      await new Promise((resolve) => setTimeout(resolve, 1_000));
    }
    assert.fail("the command was never taken");
  });
  await host.quiet();
  host.release("emitPopulation of ThrowsY");
  await host.quiet();
  await host.over();
  last.answer();
  assert.deepEqual(["XY", "XZ", "YZ"].map((names) => host.waitsOf(names)), [["OnWX"], ["OnWX"], ["OnWY"]],
    "X, Y and then the command's Z reach the tasks that wait for two of them");
});
