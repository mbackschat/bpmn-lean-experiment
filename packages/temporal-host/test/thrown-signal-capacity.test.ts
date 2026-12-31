/**
 * A step whose thrown Signal no receiver could be handed is refused before it commits (`chain-candidate.ts`,
 * `judgeCommitted`): once it committed, only the ingress would learn that the Signal is too large, and whoever acted is never told.
 * So the largest Signal a step may throw reaches the receivers whose identities take the most room.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { EffectResult, JsonValue, Wire } from "../src/port.ts";
import { inMemory, overTemporal, type Hosts } from "./fixtures/both-hosts.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { completeTask, continuationKnob, str } from "./fixtures/capacity-journey.ts";
import { firesAt } from "./fixtures/host-views.ts";
import { flows, service, timer, user } from "./fixtures/service-tasks.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { processInstanceWorkflowId } = await load("client") as typeof import("../src/client.ts");
const { chainCapacity } = await load("capacity") as typeof import("../src/capacity.ts");
const { InputOrigin, derivedRefusal } = await load("chain-candidate") as typeof import("../src/chain-candidate.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { ChainState } = await load("process-port") as typeof import("../src/process-port.ts");
const { EffectResultKind } = await load("port") as typeof import("../src/port.ts");
const { Scheduling } = await load("protocol") as typeof import("../src/protocol.ts");

const external = { scheduling: Scheduling.External, historyEventBudget: null };
const durable = { scheduling: Scheduling.Durable, historyEventBudget: null };
const refusal = "host.capacity.handOff";
const minute = 60_000;

const thrown = `<bpmn:intermediateThrowEvent id="Throw"><bpmn:signalEventDefinition id="ThrowD" signalRef="Z"><bpmn:extensionElements>
  <camunda:in variables="all"/></bpmn:extensionElements></bpmn:signalEventDefinition></bpmn:intermediateThrowEvent>`;
const inLine = (...ids: readonly string[]): string => flows(...ids.slice(1).map((id, index) => [ids[index]!, id] as const));
/** Two User Tasks, the steps `before`, and a throw of the Signal `Z` with every variable. */
const thrower = (...before: readonly (readonly [id: string, element: string])[]): Promise<JsonValue> => {
  const ids = before.map(([id]) => id);
  return wireProgram("signal", [], user("T1") + user("T2") + before.map(([, element]) => element).join("") + thrown + user("Last") +
    inLine("Start", "T1", "T2", ...ids, "Throw", "Last", "End"), "Z", { key: "Thrower" });
};
const catching = (id: string): Promise<JsonValue> => wireProgram("signal", ["Z"],
  `<bpmn:intermediateCatchEvent id="${id}"><bpmn:signalEventDefinition id="CatchD" signalRef="Z"/></bpmn:intermediateCatchEvent>${user("After")}${inLine("Start", id, "After", "End")}`,
  null, { key: "Catcher" });

const text = (name: string, length: number): JsonValue => ({ name, value: str(name.padEnd(length, "x")) });
/** `count` variables of `task`, each a text as long as the kernel stores one. */
const texts = (task: string, count: number): readonly JsonValue[] => Array.from({ length: count }, (_, index) => text(`${task}v${String(index)}`, 8_192));

/** The instance `instanceId` of `program`, which a caller starts as the deployment `deploymentId`, in the Workflow of that name. */
async function instance({ processes, population, ask, settled }: Hosts, config: typeof external, deploymentId: number, program: JsonValue, instanceId: string) {
  const registered = await ask(() => population.registerDeployment({ deploymentRequestId: `D${String(deploymentId)}`, label: null, digest: `digest${String(deploymentId)}`, program }));
  assert.ok("deploymentId" in registered && registered.deploymentId === deploymentId);
  const workflowId = processInstanceWorkflowId("P", instanceId);
  assert.equal((await ask(() => processes.start({ workflowId, program, config, population: { population: "P", deploymentId },
    start: { kind: "start", commandId: `start${String(deploymentId)}`, instanceId, variables: [] } }))).outcome, "committed");
  const command = async (stimulus: JsonValue): Promise<string> => {
    const { outcome, code } = await ask(() => processes.command(workflowId, stimulus));
    return code ?? outcome;
  };
  const snapshot = () => ask(() => processes.hostView(workflowId));
  return {
    workflowId, command, snapshot,
    complete: (elementId: string, values: readonly JsonValue[], commandId = elementId) => command(
      { ...completeTask(commandId, elementId, 1, values) as Record<string, JsonValue>, occurrence: { processInstanceId: instanceId, elementId, activation: 1 } }),
    /** The elements whose waits are open once the population reached every receiver. */
    waits: async (): Promise<readonly string[]> => {
      await settled();
      return ((await snapshot()).view?.openWaits ?? []).map(({ id }) => id.elementId);
    },
  };
}

/** A Process that the Signal `Z` starts at the Event `start`. */
const startedBySignal = async (start: string): Promise<JsonValue> => JSON.parse(JSON.stringify(await wireProgram("signal", ["Z"],
  user("Begun") + inLine("Start", "Begun", "End"), null, { key: "Beginner", starting: `<bpmn:signalEventDefinition id="StartD" signalRef="Z"/>` }))
  .replaceAll('"Start"', JSON.stringify(start))) as JsonValue;

for (const [host, hosts] of [["in memory", inMemory], ["over Temporal", overTemporal]] as const) {
  test(`eight texts that a completion leads into a Signal are refused with it, and seven reach the receiver, ${host}`, async () => {
    const both = hosts(external);
    const receiver = await instance(both, external, 1, await catching("Catch"), "R");
    const sender = await instance(both, external, 2, await thrower(), "S");
    assert.equal(await sender.complete("T1", texts("T1", 4)), "committed");
    assert.equal(await sender.complete("T2", texts("T2", 4), "eight"), refusal);
    assert.deepEqual([await sender.waits(), await receiver.waits()], [["T2"], ["Catch"]], "nothing happened");
    assert.equal(await sender.complete("T2", texts("T2", 3), "seven"), "committed");
    assert.deepEqual([await sender.waits(), await receiver.waits()], [["Last"], ["After"]]);
  });

  test(`a receiver that would pass on too much is not reached, which the broadcaster's answer tells, ${host}`, async () => {
    const both = hosts(external);
    const relay = await instance(both, external, 1, await wireProgram("signal", ["Y"], user("T1") +
      `<bpmn:intermediateCatchEvent id="Catch"><bpmn:signalEventDefinition id="CatchD" signalRef="Y"/></bpmn:intermediateCatchEvent>${thrown}${user("Last")}` +
      inLine("Start", "T1", "Catch", "Throw", "Last", "End"), "Z", { key: "Relay" }), "R");
    assert.equal(await relay.complete("T1", texts("T1", 4)), "committed");
    const broadcast = (commandId: string, count: number) => both.ask(() => both.population.command("broadcast",
      { commandId, address: { name: "Y" }, variables: texts("Y", count) }));
    assert.match(JSON.stringify(await broadcast("eight", 4)), /"kind":"failed".*"code":"host\.capacity\.handOff"/u);
    assert.deepEqual(await relay.waits(), ["Catch"]);
    assert.doesNotMatch(JSON.stringify(await broadcast("seven", 3)), /"code"/u);
    assert.deepEqual(await relay.waits(), ["Last"]);
  });

  test(`the largest Signal a step may throw reaches a waiting instance of the longest identity and a start of the longest Event, ${host}`, async () => {
    const event = "e".repeat(chainCapacity.elementIdentifierBytes);
    // A control character takes the most room in JSON for a byte of an identity.
    const longest = "\u0001".repeat(1_024);
    const [catcher, beginner, program] = [await catching(event), await startedBySignal(event), await thrower()];
    /** The three instances' ends when the last completion brings a text of `length`. */
    const run = async (of: typeof hosts, length: number) => {
      const both = of(external);
      const receiver = await instance(both, external, 1, catcher, longest);
      assert.ok("deploymentId" in await both.ask(() => both.population.registerDeployment({ deploymentRequestId: "B", label: null, digest: "b", program: beginner })));
      const sender = await instance(both, external, 3, program, "S");
      const origin = { processInstanceId: "S", element: "Throw", activation: 1 };
      const started = populationPort.emissionStartedId({ origin } as unknown as Wire, "last", 2, event);
      assert.equal(await sender.complete("T1", texts("T1", 4)), "committed");
      const outcome = await sender.complete("T2", [...texts("T2", 3), text("T2v3", length)], "last");
      return { outcome, thrower: await sender.waits(), receiver: await receiver.waits(),
        started: (await both.ask(() => both.processes.describe(processInstanceWorkflowId("P", started))))?.chain ?? null };
    };
    const knob = await continuationKnob(async (length) => (await run(inMemory, 10 + length)).outcome === "committed", 8_000);
    assert.deepEqual(await run(hosts, 10 + knob), { outcome: "committed", thrower: ["Last"], receiver: ["After"], started: ChainState.Running });
    assert.deepEqual(await run(hosts, 11 + knob), { outcome: refusal, thrower: ["T2"], receiver: [event], started: null });
  });
}

test("a chain without a population hands its Signals to nobody, so none is too large there", async () => {
  const { processes, ask } = inMemory(external);
  const program = await thrower();
  const start = { kind: "start", commandId: "start", instanceId: "S", variables: [] };
  assert.equal((await ask(() => processes.start({ workflowId: "alone", program, config: external, start }))).outcome, "committed");
  for (const id of ["T1", "T2"]) {
    const { outcome, code } = await ask(() => processes.command("alone",
      { ...completeTask(id, id, 1, texts(id, 4)) as Record<string, JsonValue>, occurrence: { processInstanceId: "S", elementId: id, activation: 1 } }));
    assert.deepEqual([outcome, code], ["committed", null]);
  }
});

test("what a throw is judged by is what its widest receiver is handed, to the byte, and no other receiver is handed more", async () => {
  const program = kernelPort.decodeProgram(await catching("Catch"));
  const frame = { port: kernelPort, populationPort, program, programBytes: 1, config: external, population: null };
  const { stimulusBytes, startBytes, elementIdentifierBytes } = chainCapacity;
  const intent = (length: number, businessKey: string | null): Wire => ({ address: { tag: "named", name: "Z" }, variables: [text("v", length)], businessKey,
    origin: { processInstanceId: "S", element: "Throw", activation: 1 }, issuer: { userId: "someone", groupIds: ["group"] } }) as unknown as Wire;
  const element = "e".repeat(elementIdentifierBytes);
  const target = (processInstanceId: string): Wire =>
    ({ processInstanceId, element, activation: Number.MAX_SAFE_INTEGER, role: "multiInstanceBody" }) as unknown as Wire;
  const delivered = (length: number, instanceId: string) =>
    derivedRefusal(frame, { kind: InputOrigin.Delivery, deliveryId: "d" }, populationPort.signalDelivery(intent(length, null), target(instanceId)) as JsonValue);
  const begun = (length: number, instanceId: string) =>
    derivedRefusal(frame, { kind: InputOrigin.PopulationStart }, populationPort.signalStart(intent(length, "key"), instanceId, element) as JsonValue);
  /** The length whose input is as large as `bound`, which one character raises by one byte. */
  const filling = (bound: number, bytes: (length: number) => number): number => 1_000 + bound - bytes(1_000);
  const longestDelivery = filling(stimulusBytes, (length) => populationPort.derivedBytes(intent(length, null)).delivery);
  const longestStart = filling(startBytes, (length) => populationPort.derivedBytes(intent(length, "key")).start);
  assert.equal(populationPort.derivedBytes(intent(longestDelivery, null)).delivery, stimulusBytes);
  assert.equal(populationPort.derivedBytes(intent(longestStart, "key")).start, startBytes);
  const widest = "\u0001".repeat(1_024);
  assert.deepEqual([delivered(longestDelivery, widest), begun(longestStart, widest)], [null, null]);
  assert.deepEqual([delivered(longestDelivery + 1, widest)?.kind, begun(longestStart + 1, widest)?.kind], ["failed", "failed"]);
  for (const other of ["\"".repeat(1_024), "é".repeat(512), "\ud800".repeat(341), "😀".repeat(256)]) {
    assert.deepEqual([delivered(longestDelivery, other), begun(longestStart, other)], [null, null]);
  }
});

const sent: EffectResult = { kind: EffectResultKind.Success, outputs: [] };
const arrivals = [
  { step: "Wait", element: `<bpmn:intermediateCatchEvent id="Wait">${timer("PT1M")}</bpmn:intermediateCatchEvent>`, received: "none" },
  { step: "Call", element: service("Call"), received: "answer" },
] as const;

for (const { step, element, received } of arrivals) {
  for (const host of ["in memory", "over Temporal"] as const) {
    test(`eight texts that the ${step === "Wait" ? "Timer" : "Service Task"} of a step nobody submits leads into a Signal hold the step, and go once an operator shortened one, ${host}`, async () => {
      const memory = host === "in memory" ? inMemory(durable) : null;
      const temporal = memory === null ? overTemporal(durable, () => sent) : null;
      const both = memory ?? temporal!;
      const receiver = await instance(both, durable, 1, await catching("Catch"), "R");
      const sender = await instance(both, durable, 2, await thrower([step, element]), "S");
      /** The host's own work of the step ends, as time or its handler lets it. */
      const arrives = async (): Promise<void> => {
        await temporal?.pass(minute);
        const wait = (await sender.snapshot()).view!.openWaits.find(({ id }) => id.elementId === step)!;
        await memory?.processes.arrive(sender.workflowId, { commandId: "the host's", occurrence: wait.id as unknown as JsonValue,
          ...(step === "Wait" ? { kind: "timerFire", logicalTimeMs: firesAt(wait)! } : { kind: "effectResult", outcome: sent as unknown as JsonValue }) });
      };
      const release = async (number: number): Promise<void> => {
        const { firstRunId: life, holds: [hold] } = await sender.snapshot();
        const occurrence = hold!.occurrence;
        const answer = await both.ask(() => both.processes.release(sender.workflowId, { life, number, occurrence, commandId: `release ${String(number)}` }, Infinity));
        assert.equal(answer.kind, "released");
        // The memory host fires a released Timer within the release.
        if (memory === null || step === "Call") await arrives();
      };
      const held = async () => {
        const { holds, halt } = await sender.snapshot();
        assert.equal(halt, null, "the instance goes on");
        return holds.map(({ number, reason, received: brought, occurrence }) => [number, reason, brought, occurrence.elementId]);
      };
      assert.equal(await sender.complete("T1", texts("T1", 4)), "committed");
      assert.equal(await sender.complete("T2", texts("T2", 4)), "committed");
      await arrives();
      assert.deepEqual(await held(), [[1, "limitReached", received, step]]);
      await release(1);
      assert.deepEqual(await held(), [[2, "limitReached", received, step]], "another attempt alone meets the limit again");
      assert.deepEqual(await receiver.waits(), ["Catch"]);
      const { id } = (await sender.snapshot()).view!.openWaits[0]!;
      assert.equal(await sender.command({ kind: "command", commandId: "shorter", occurrence: id as unknown as JsonValue,
        action: { kind: "setVariables", values: [text("T2v3", 100)] } }), "committed");
      await release(2);
      assert.deepEqual([await held(), await sender.waits(), await receiver.waits()], [[], ["Last"], ["After"]]);
    });
  }
}
