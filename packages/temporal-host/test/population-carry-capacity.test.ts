/**
 * What an instance that a population reaches is judged by. Its chain keeps what each population input was answered, the
 * Signals it threw among them, for a repeat (`chain-candidate.ts`, `carryAfter`): the start's answer for as long as the
 * chain lasts and the newest 1,024 deliveries' in its ledger. So every admission counts them and never counts those
 * Signals as hand-offs as well. The memory host judges alike: the largest input it takes is the largest the Workflow
 * takes, over the stand-in for Temporal (`temporal-stand-in.ts`), on the real kernel.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { JsonValue } from "../src/port.ts";
import type { PopulationHost, ProcessHost } from "../src/process-port.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { completeTask, continuationKnob, pad, padLengths, sizingVariables } from "./fixtures/capacity-journey.ts";
import { flows, user } from "./fixtures/service-tasks.ts";
import { TemporalStandIn } from "./temporal-stand-in.ts";
import { createdIngress } from "./fixtures/created-ingress.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { PopulationClient, ProcessClient, processInstanceWorkflowId } = await load("client") as typeof import("../src/client.ts");
const { createMemoryProcessHost } = await load("memory-host") as typeof import("../src/memory-host.ts");
const { canonicalBytes, chainCapacity } = await load("capacity") as typeof import("../src/capacity.ts");
const { InputOrigin, derivedRefusal } = await load("chain-candidate") as typeof import("../src/chain-candidate.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { ChainState } = await load("process-port") as typeof import("../src/process-port.ts");
const { EffectResultKind } = await load("port") as typeof import("../src/port.ts");
const { Scheduling } = await load("protocol") as typeof import("../src/protocol.ts");

const config = { scheduling: Scheduling.External, effectStartToCloseMs: 10_000, historyEventBudget: null };

interface Hosts {
  readonly processes: ProcessHost;
  readonly population: PopulationHost;
  readonly ask: <T>(call: () => Promise<T>) => Promise<T>;
}
/** The state holds the time of each input, so both hosts are read at times of one width: the stand-in's clock begins here. */
const now = new TemporalStandIn({ workflows, activities: {} }).now;
function inMemory(): Hosts {
  const processes = createMemoryProcessHost({ taskQueue: "q", now: () => now });
  return { processes, population: processes.createPopulation("P", config), ask: (call) => call() };
}
function overTemporal(): Hosts {
  const temporal = new TemporalStandIn({ workflows, activities: createHostActivities({
    effects: async () => ({ kind: EffectResultKind.TechnicalFailure }), scriptTimeoutMs: 1_000,
  }) as unknown as ConstructorParameters<typeof TemporalStandIn>[0]["activities"] });
  createdIngress(temporal, config);
  return { processes: new ProcessClient(temporal.client(), "q"), population: new PopulationClient(temporal.client(), "P", config),
    ask: async (call) => {
      const answered = temporal.as("a client", call);
      let done = false;
      void answered.then(() => { done = true; }, () => { done = true; });
      assert.ok(await temporal.settle(() => done, { limit: 3_000 }), "the call has an answer");
      return answered;
    } };
}

/** The process the Message `M` starts, which throws the Signal `Z` and goes on with `body`, its program at its own bound. */
async function startedByMessage(body: string, ...steps: readonly string[]): Promise<JsonValue> {
  const chain = ["Start", "Throw", ...steps, "Script", "End"];
  const modelOf = (padding: number): Promise<JsonValue> => wireProgram("message", ["M"], [
    `<bpmn:intermediateThrowEvent id="Throw"><bpmn:signalEventDefinition id="ThrowD" signalRef="Z"/></bpmn:intermediateThrowEvent>`, body,
    `<bpmn:scriptTask id="Script" scriptFormat="javascript"><bpmn:script>${"p".repeat(1 + padding)}</bpmn:script></bpmn:scriptTask>`,
    flows(...chain.slice(1).map((id, index) => [chain[index]!, id] as const))].join(""), "Z",
  { starting: `<bpmn:messageEventDefinition id="StartD" messageRef="M"/>` });
  const program = await modelOf(chainCapacity.programBytes - canonicalBytes(await modelOf(0)));
  assert.equal(canonicalBytes(program), chainCapacity.programBytes);
  return program;
}

/** Deploys `program` on `hosts` and starts it by a Message with `variables`: the instance's identity, or the code it was refused with. */
async function started({ population, ask }: Hosts, program: JsonValue, variables: readonly JsonValue[]): Promise<string> {
  assert.ok("deploymentId" in await ask(() => population.registerDeployment({ deploymentRequestId: "D", digest: "digest", program })));
  const answer = JSON.stringify(await ask(() => population.command("publish",
    { commandId: "m", address: { name: "M" }, criteria: [], variables: [...variables], mode: "any" })));
  const code = /"code":"([^"]+)"/u.exec(answer)?.[1];
  const instanceId = /"instanceId":"([^"]+)"/u.exec(answer)?.[1];
  return code ?? instanceId ?? assert.fail(answer);
}
const refusal = "host.capacity.continuation";

test("a population start commits at the exact boundary with its own answer counted, over Temporal as in memory", async () => {
  // Each of the parallel instances copies `big`, whose short texts the state writes each time (`wire-codec.ts`).
  const program = await startedByMessage(`<bpmn:userTask id="Each"><bpmn:extensionElements><camunda:inputOutput>
    <camunda:inputParameter name="copied">\${big}</camunda:inputParameter></camunda:inputOutput></bpmn:extensionElements>
    <bpmn:multiInstanceLoopCharacteristics camunda:collection="items" camunda:elementVariable="item"/></bpmn:userTask>`, "Each");
  const texts = (lists: number): JsonValue => ({ kind: "list", value: Array.from({ length: lists }, () =>
    ({ kind: "list", value: Array.from({ length: 30 }, (_, index) => ({ kind: "string", value: `t${String(index)}` })) })) });
  const variables = (knob: number): readonly JsonValue[] => [
    { name: "big", value: texts(4) }, { name: "items", value: { kind: "list", value: Array.from({ length: 28 }, (_, index) => ({ kind: "integer", value: index })) } },
    { name: "last", value: pad(padLengths(knob), "last") }];
  const knob = await continuationKnob(async (characters) => await started(inMemory(), program, variables(characters)) !== refusal, 10_000);
  assert.notEqual(await started(overTemporal(), program, variables(knob)), refusal);
  assert.equal(await started(overTemporal(), program, variables(knob + 1)), refusal);
});

test("a later input of an instance the population started counts the start's answer too, over Temporal as in memory", async () => {
  const fills = ["Fill0", "Fill1", "Fill2", "Fill3", "Fill4"];
  const program = await startedByMessage([...fills, "Held"].map(user).join(""), ...fills, "Held");
  /** What the last of the inputs is answered, `knob` characters in it. */
  const answered = async (hosts: Hosts, knob: number): Promise<string> => {
    const instanceId = await started(hosts, program, []);
    const complete = (elementId: string, values: readonly JsonValue[]) => hosts.ask(() => hosts.processes.command(processInstanceWorkflowId("P", instanceId),
      { ...completeTask(elementId, elementId, 1, values) as Record<string, JsonValue>, occurrence: { processInstanceId: instanceId, elementId, activation: 1 } }));
    for (const id of fills.slice(0, 4)) {
      assert.equal((await complete(id, [...sizingVariables([`a${id}`, `b${id}`, `c${id}`], 15_000), ...sizingVariables([`d${id}`], 12_000)])).outcome, "committed");
    }
    const { outcome, code } = await complete("Fill4", [{ name: "last", value: pad(padLengths(knob), "last") }]);
    return code ?? outcome;
  };
  const knob = await continuationKnob(async (characters) => await answered(inMemory(), characters) === "committed");
  assert.equal(await answered(overTemporal(), knob), "committed");
  assert.equal(await answered(overTemporal(), knob + 1), refusal);
});

const throwing = `<bpmn:intermediateThrowEvent id="Throw"><bpmn:signalEventDefinition id="ThrowD" signalRef="Z"/></bpmn:intermediateThrowEvent>`;
const catching = `<bpmn:intermediateCatchEvent id="Catch"><bpmn:messageEventDefinition id="CatchD" messageRef="M"/></bpmn:intermediateCatchEvent>`;

/** The program of `body` and `sequences`, a Script Task `Script` that never runs sizing it to its own bound. */
async function sized(body: string, ...sequences: readonly (readonly [string, string])[]): Promise<JsonValue> {
  const modelOf = (padding: number): Promise<JsonValue> => wireProgram("message", ["M"], `${body}
    <bpmn:scriptTask id="Script" scriptFormat="javascript"><bpmn:script>${"p".repeat(1 + padding)}</bpmn:script></bpmn:scriptTask>${flows(...sequences)}`, "Z");
  const program = await modelOf(chainCapacity.programBytes - canonicalBytes(await modelOf(0)));
  assert.equal(canonicalBytes(program), chainCapacity.programBytes);
  return program;
}

/** The instance `I` of `program` in the Workflow `W`, which its caller started in the population. */
async function own({ processes, population, ask }: Hosts, program: JsonValue) {
  assert.ok("deploymentId" in await ask(() => population.registerDeployment({ deploymentRequestId: "D", digest: "digest", program })));
  const start = { kind: "start", commandId: "start", instanceId: "I", variables: [] };
  assert.equal((await ask(() => processes.start({ workflowId: "W", program, config, population: { population: "P", deploymentId: 1 }, start }))).outcome, "committed");
  return {
    complete: async (elementId: string, values: readonly JsonValue[]): Promise<string> => {
      const { outcome, code } = await ask(() => processes.command("W",
        { ...completeTask(elementId, elementId, 1, values) as Record<string, JsonValue>, occurrence: { processInstanceId: "I", elementId, activation: 1 } }));
      return code ?? outcome;
    },
    /** Publishes `M` under the name `commandId`: what its delivery came to, or the code it was refused with. */
    publish: async (commandId: string, values: readonly JsonValue[]): Promise<string> => {
      const answer = await ask(() => population.command("publish",
        { commandId, address: { name: "M" }, criteria: [], variables: [...values], mode: "any" }));
      const { kind } = (answer as unknown as { readonly resolution: { readonly kind: string } }).resolution;
      return /"code":"([^"]+)"/u.exec(JSON.stringify(answer))?.[1] ?? kind;
    },
  };
}
type Own = Awaited<ReturnType<typeof own>>;
const fills = ["Fill0", "Fill1", "Fill2", "Fill3"];
/** Brings the state near the bound: about 57,000 bytes with each of the first four tasks. */
async function filled(instance: Own): Promise<void> {
  for (const id of fills) {
    assert.equal(await instance.complete(id, [...sizingVariables([`a${id}`, `b${id}`, `c${id}`], 15_000), ...sizingVariables([`d${id}`], 12_000)]), "committed");
  }
}
const lastOf = (knob: number): readonly JsonValue[] => [{ name: "last", value: pad(padLengths(knob), "last") }];
const inLine = (ids: readonly string[]): (readonly [string, string])[] => ids.slice(1).map((id, index) => [ids[index]!, id] as const);

for (const [what, thrown] of [["throws nothing", []], ["throws a Signal", ["Throw"]]] as const) {
  const programOf = () => sized([...fills, "Held", "After"].map(user).join("") + catching + (thrown.length === 0 ? "" : throwing),
    ...inLine(["Start", ...fills, "Catch", ...thrown, "Held", "After", "Script", "End"]));

  test(`a population delivery that ${what} commits at the exact boundary with its answer counted, over Temporal as in memory`, async () => {
    const program = await programOf();
    const answered = async (hosts: Hosts, knob: number): Promise<string> => {
      const instance = await own(hosts, program);
      await filled(instance);
      return await instance.publish("m", lastOf(knob));
    };
    const knob = await continuationKnob(async (characters) => await answered(inMemory(), characters) === "committed");
    assert.equal(await answered(inMemory(), knob + 1), refusal);
    assert.equal(await answered(overTemporal(), knob), "committed");
    assert.equal(await answered(overTemporal(), knob + 1), refusal);
  });

  test(`an input after a population delivery that ${what} counts the delivery's answer too, over Temporal as in memory`, async () => {
    const program = await programOf();
    const answered = async (hosts: Hosts, knob: number): Promise<string> => {
      const instance = await own(hosts, program);
      await filled(instance);
      assert.equal(await instance.publish("m", []), "committed");
      return await instance.complete("Held", lastOf(knob));
    };
    const knob = await continuationKnob(async (characters) => await answered(inMemory(), characters) === "committed");
    assert.equal(await answered(inMemory(), knob + 1), refusal);
    assert.equal(await answered(overTemporal(), knob), "committed");
    assert.equal(await answered(overTemporal(), knob + 1), refusal);
  });
}

/** Four variables of 15,000 characters and one of `knob`: a command near its own bound, whose derived input is longer. */
const wide = (knob: number): readonly JsonValue[] => [...sizingVariables(["a", "b", "c", "d"], 15_000), ...lastOf(knob)];
/** The longest last variable with which the Message `m` of `wide` is within the bound of a population command. */
const widest = (() => {
  const command = (knob: number) => ({ commandId: "m", address: { name: "M" }, criteria: [], variables: wide(knob), mode: "any" });
  return 1_000 + chainCapacity.stimulusBytes - canonicalBytes(command(1_000));
})();

test("a delivery the population derived past its own bound is refused at the same byte, over Temporal as in memory", async () => {
  const program = await wireProgram("message", ["M"], user("Held") + catching + flows(["Start", "Catch"], ["Catch", "Held"], ["Held", "End"]));
  const answered = async (hosts: Hosts, knob: number): Promise<string> => await (await own(hosts, program)).publish("m", wide(knob));
  assert.equal(await answered(overTemporal(), widest), "host.capacity.stimulus", "a command within its bound may derive one past it");
  const knob = await continuationKnob(async (characters) => await answered(inMemory(), characters) === "committed", widest);
  for (const host of [inMemory, overTemporal]) {
    assert.equal(await answered(host(), knob), "committed");
    assert.equal(await answered(host(), knob + 1), "host.capacity.stimulus");
  }
});

test("a start the population derived past its own bound is refused at the same byte, over Temporal as in memory", async () => {
  // The start Event's name is in the start twice, on its own and in the instance's identity, and not in the command.
  const program = JSON.parse(JSON.stringify(await wireProgram("message", ["M"], user("Held") + flows(["Start", "Held"], ["Held", "End"]), null,
    { starting: `<bpmn:messageEventDefinition id="StartD" messageRef="M"/>` })).replaceAll('"Start"', `"Start${"t".repeat(200)}"`)) as JsonValue;
  const over = "host.capacity.start";
  assert.equal(await started(overTemporal(), program, wide(widest)), over, "a command within its bound may derive one past it");
  const knob = await continuationKnob(async (characters) => await started(inMemory(), program, wide(characters)) !== over, widest);
  for (const host of [inMemory, overTemporal]) {
    assert.match(await started(host(), program, wide(knob)), /^start:/u);
    const hosts = host();
    assert.equal(await started(hosts, program, wide(knob + 1)), over);
    const workflowId = processInstanceWorkflowId("P", populationPort.startedInstanceId("m", 1, `Start${"t".repeat(200)}`));
    const again = await hosts.ask(() => hosts.processes.start({ workflowId, program, config, start: { kind: "start", commandId: "s", instanceId: "I", variables: [] } }));
    assert.deepEqual(again, { outcome: "rejected", code: "workflow-already-started", revision: null }, "a start that committed nothing used its Workflow ID");
    assert.equal((await hosts.ask(() => hosts.processes.describe(workflowId)))?.chain, ChainState.Ended);
  }
});

test("a population start is refused at each bound of its own, by the function both hosts ask", async () => {
  const program = await wireProgram("message", [], user("Held") + flows(["Start", "Held"], ["Held", "End"]));
  const named = (bytes: number) => JSON.parse(JSON.stringify(program).replaceAll('"Held"', `"${"H".repeat(bytes)}"`)) as JsonValue;
  const request = (bytes: number): JsonValue => ({ padded: "x".repeat(bytes - canonicalBytes({ padded: "" })) });
  const refused = (wire: JsonValue, programBytes: number, input: JsonValue): string | null => {
    const outcome = derivedRefusal({ port: kernelPort, populationPort, program: kernelPort.decodeProgram(wire), programBytes, config, population: null },
      { kind: InputOrigin.PopulationStart }, input);
    return outcome === null ? null : outcome.kind === "failed" ? populationPort.failureCode(outcome.failure) : assert.fail(outcome.kind);
  };
  const { programBytes, elementIdentifierBytes, startBytes } = chainCapacity;
  assert.equal(refused(named(elementIdentifierBytes), programBytes, request(startBytes)), null);
  assert.equal(refused(program, programBytes + 1, request(startBytes + 1)), "host.capacity.program");
  assert.equal(refused(named(elementIdentifierBytes + 1), programBytes, request(startBytes + 1)), "host.capacity.elementIdentifier");
  assert.equal(refused(program, programBytes, request(startBytes + 1)), "host.capacity.start");

  // No deployment holds such a program, so the Workflow is started as the ingress would start it.
  const temporal = new TemporalStandIn({ workflows, activities: {} });
  temporal.begin("runProcess", { workflowId: "W", args: [{ kind: "populationStart", program: named(elementIdentifierBytes + 1), config,
    population: { population: "P", deploymentId: 1 }, request: populationPort.timerStartRequest("I", "Start") }] }, null);
  await temporal.settle(undefined, { patient: false });
  const code = "host.capacity.elementIdentifier";
  assert.deepEqual(temporal.run("W")!.closed, { value: { kind: "notStarted", outcome: "failed", code,
    populationStart: { kind: "failed", failure: populationPort.capacityFailure(code) } } });
});

// In memory alone: the ledger's bound is one function of both hosts (`withDelivery`), and the Workflow takes 18 seconds
// over the stand-in to fill it (2026-12-27, when both agreed on the exact byte).
test("a full delivery ledger counts its newest 1,024 answers, a refused delivery's place included, and no older one", async () => {
  const program = await sized([...fills, "Last", "After"].map(user).join("") + catching + `<bpmn:parallelGateway id="Split"/><bpmn:exclusiveGateway id="Merge"/>`,
    ...inLine(["Start", "Split", ...fills, "Last", "After", "Script", "End"]), ["Split", "Merge"], ["Merge", "Catch"], ["Catch", "Merge"]);
  /** An instance with 1,027 deliveries that committed, the first `named` by a long name, and then three that were refused. */
  const full = async (named: (sent: number) => string): Promise<Own> => {
    const instance = await own(inMemory(), program);
    for (let sent = 0; sent < 1_027; sent += 1) assert.equal(await instance.publish(sent < 6 ? named(sent) : `m${String(sent)}`, []), "committed");
    for (const id of fills.slice(0, 2)) {
      assert.equal(await instance.complete(id, [...sizingVariables([`a${id}`, `b${id}`, `c${id}`], 15_000), ...sizingVariables([`d${id}`], 12_000)]), "committed");
    }
    assert.equal(await instance.complete("Fill2", sizingVariables(["a"], 12_000)), "committed");
    for (const id of ["r0", "r1", "r2"]) assert.equal(await instance.publish(id, sizingVariables(["r", "s", "t"], 15_000)), refusal);
    return instance;
  };
  const long = await full((sent) => `long${"x".repeat(1_000)}${String(sent)}`);
  const short = await full((sent) => `m${String(sent)}`);
  // A refused input leaves the instance as it was, so each serves every knob down to the first that commits.
  let knob = 15_500;
  for (; await short.complete("Fill3", lastOf(knob)) === refusal; knob -= 250) {
    assert.ok(knob > 250);
    assert.equal(await long.complete("Fill3", lastOf(knob)), refusal);
  }
  assert.ok(knob < 15_500, "a ledger of 1,024 answers takes room");
  assert.equal(await long.complete("Fill3", lastOf(knob)), "committed", "the six long names went with their entries");
});
