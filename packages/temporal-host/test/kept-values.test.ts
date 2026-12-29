/**
 * A completion's kept value (`host-machine.ts`, `withKeptValues`) in both hosts: the compiled Workflow on the stand-in for
 * Temporal (`temporal-stand-in.ts`) and the memory host read it in the step that applies it, and one sent again writes
 * nothing, neither after another task changed the item nor in a later Run.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { HostConfig } from "../src/host-contract.ts";
import type { JsonValue } from "../src/port.ts";
import type { ProcessHost } from "../src/process-port.ts";
import type { RunProcessArgs } from "../src/protocol.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { flows } from "./fixtures/service-tasks.ts";
import { TemporalStandIn, inOrder } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createRunProcess } = await load("workflow-host") as typeof import("../src/workflow-host.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { inputUpdateId } = await load("population-address") as typeof import("../src/population-address.ts");
const { ProcessClient } = await load("client") as typeof import("../src/client.ts");
const { createMemoryProcessHost } = await load("memory-host") as typeof import("../src/memory-host.ts");

/** A User Task whose one Data Output `<id>Out` is copied to the item that all three tasks write. */
const writer = (id: string): string => `<bpmn:userTask id="${id}"><bpmn:ioSpecification><bpmn:dataOutput id="${id}Out"/><bpmn:inputSet/>
  <bpmn:outputSet><bpmn:dataOutputRefs>${id}Out</bpmn:dataOutputRefs></bpmn:outputSet></bpmn:ioSpecification>
  <bpmn:dataOutputAssociation id="${id}Copy"><bpmn:sourceRef>${id}Out</bpmn:sourceRef><bpmn:targetRef>ItemRef</bpmn:targetRef></bpmn:dataOutputAssociation></bpmn:userTask>`;
const program = await wireProgram("message", [], [`<bpmn:dataObject id="Item"/><bpmn:dataObjectReference id="ItemRef" dataObjectRef="Item"/>`,
  `<bpmn:parallelGateway id="Split"/><bpmn:parallelGateway id="Join"/>`, writer("Keeps"), writer("Changes"), writer("Later"), `<bpmn:userTask id="Last"/>`,
  flows(["Start", "Split"], ["Split", "Keeps"], ["Split", "Changes"], ["Keeps", "Join"], ["Changes", "Join"], ["Join", "Later"], ["Later", "Last"], ["Last", "End"])].join(""),
null, { profile: "bpmn-2.0.2" });
const start = { kind: "start", commandId: "start", instanceId: "I", variables: [] };
const config: HostConfig = { scheduling: "durable" as HostConfig["scheduling"], historyEventBudget: null };
const text = (value: string): JsonValue => ({ kind: "string", value });
const kept: JsonValue = { kind: "kept" };
const completes = (elementId: string, value: JsonValue): JsonValue => ({ kind: "command", commandId: `complete-${elementId}`,
  occurrence: { processInstanceId: "I", elementId, activation: 1 }, action: { kind: "completeUserTask", values: [{ name: `${elementId}Out`, value }] } });

type Chain = Readonly<{ host: Pick<ProcessHost, "command" | "observation">; run: <T>(call: () => Promise<T>) => Promise<T>; runs: () => number }>;

async function memory(): Promise<Chain> {
  const host = createMemoryProcessHost({ taskQueue: "q", now: () => 0 });
  assert.equal((await host.start({ workflowId: "W", program, config, start })).outcome, "committed");
  return { host, run: (call) => call(), runs: () => 1 };
}

/** Every Workflow Task tells its Run to continue as new, so each completion is applied in a Run of its own. */
async function workflow(): Promise<Chain> {
  const temporal = new TemporalStandIn({ workflows: { runProcess: createRunProcess(kernelPort, populationPort) }, activities: {},
    scheduler: { ...inOrder, suggests: () => true } });
  temporal.begin("runProcess", { workflowId: "W", args: [{ kind: "start", program, config, population: null, start } as unknown as RunProcessArgs] }, null);
  await temporal.settle();
  const run = async <T>(call: () => Promise<T>): Promise<T> => {
    const answer = temporal.as("a client", call);
    await temporal.settle();
    return answer;
  };
  return { host: new ProcessClient(temporal.client(), "q"), run, runs: () => temporal.run("W")!.ordinal };
}

for (const [name, open] of [["the memory host", memory], ["the Workflow", workflow]] as const) {
  test(`${name} keeps the value of the moment of completion, and a completion sent again writes nothing`, async () => {
    const { host, run, runs } = await open();
    const send = async (stimulus: JsonValue) => run(() => host.command("W", stimulus, inputUpdateId("command", stimulus)));
    const item = async () => (await run(() => host.observation("W")) as { readonly variables: readonly { readonly name: string; readonly value: JsonValue }[] })
      .variables.find((variable) => variable.name === "Item")?.value;

    assert.match((await send(completes("Keeps", { kind: "kept", value: 5 }))).code ?? "", /^malformed-stimulus: /u, "a value beside `kept` is never ignored");
    assert.equal((await send(completes("Changes", text("changed")))).outcome, "committed");
    const first = await send(completes("Keeps", kept));
    assert.equal(first.outcome, "committed", JSON.stringify(first));
    assert.deepEqual(await item(), text("changed"));
    assert.equal((await send(completes("Later", text("later")))).outcome, "committed");
    const before = runs();
    assert.deepEqual(await send(completes("Keeps", kept)), first);
    assert.deepEqual(await item(), text("later"));
    assert.ok(name === "the memory host" || before > 1, "the completion is sent again to a later Run");
  });
}
