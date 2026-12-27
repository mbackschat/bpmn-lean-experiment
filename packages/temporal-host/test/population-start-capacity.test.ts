/**
 * What an instance the population starts is judged by. Its chain keeps the start's own answer, the Signals the start threw
 * among them, for a repeat of the start (`workflow-host.ts`, `reached`), so every admission counts it, the start's own and
 * each later one, and never counts those Signals as hand-offs as well. The memory host judges alike: the largest input it
 * takes is the largest the Workflow takes, over the stand-in for Temporal (`temporal-stand-in.ts`), on the real kernel.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { JsonValue } from "../src/port.ts";
import type { PopulationHost, ProcessHost } from "../src/process-port.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { completeTask, continuationKnob, pad, padLengths, sizingVariables } from "./fixtures/capacity-journey.ts";
import { flows, user } from "./fixtures/service-tasks.ts";
import { TemporalStandIn } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { PopulationClient, ProcessClient, processInstanceWorkflowId } = await load("client") as typeof import("../src/client.ts");
const { createMemoryProcessHost } = await load("memory-host") as typeof import("../src/memory-host.ts");
const { canonicalBytes, chainCapacity } = await load("capacity") as typeof import("../src/capacity.ts");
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
  return { processes, population: processes.population("P", config), ask: (call) => call() };
}
function overTemporal(): Hosts {
  const temporal = new TemporalStandIn({ workflows, activities: createHostActivities({
    effects: async () => ({ kind: EffectResultKind.TechnicalFailure }), scriptTimeoutMs: 1_000,
  }) as unknown as ConstructorParameters<typeof TemporalStandIn>[0]["activities"] });
  return { processes: new ProcessClient(temporal.client(), "q"), population: new PopulationClient(temporal.client(), "q", "P", config),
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
