/**
 * Where the compiled Workflow sends its effects, on the stand-in for Temporal (`temporal-stand-in.ts`): each to its
 * handler's Task Queue, the same one for a later run of the effect and in a later Run of the chain, and everything else to
 * the engine's. An effect whose queue nobody polls waits and holds back nothing beside it.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { scriptProtocol } from "@bpmn-lean/kernel";

import type { HostConfig, HostSnapshot } from "../src/host-contract.ts";
import type { ScriptRequest } from "../src/host-machine.ts";
import type { EffectResult, JsonValue } from "../src/port.ts";
import { flows, model, retried, service, user } from "./fixtures/service-tasks.ts";
import { TemporalStandIn, inOrder } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createRunProcess } = await load("workflow-host") as typeof import("../src/workflow-host.ts");
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { ProcessClient } = await load("client") as typeof import("../src/client.ts");
const { handlerQueue, scriptQueue } = await load("handler-queue") as typeof import("../src/handler-queue.ts");
const { evaluateScript } = await load("script-handler") as typeof import("../src/script-handler.ts");

const minute = 60_000;
/** The engine's Task Queue. */
const engine = "engine";
const probe = handlerQueue(engine, { protocol: "urn:bpmn-lean:effect-protocol:activity-v1", operation: "urn:bpmn-lean:effect-operation:probe-v1" });
/** A topic with characters that part names elsewhere. */
const topic = 'ship/order:1 "ü"';
const topicQueue = handlerQueue(engine, { protocol: "urn:bpmn-lean:effect-protocol:camunda-external-task-v1", operation: topic });
const external = (id: string): string => `<bpmn:serviceTask id="${id}" camunda:type="external" camunda:topic="${topic.replaceAll('"', "&quot;")}"/>`;

const success = { kind: "success", outputs: [] } as unknown as EffectResult;
const technicalFailure = { kind: "technicalFailure" } as unknown as EffectResult;

/** One instance `W` of `program`; no Worker polls `unserved`, and every Workflow Task says to continue as new while `rolls`. */
async function instance(program: JsonValue, unserved: readonly string[] = [], handle: () => EffectResult = () => success) {
  const held = { rolls: false };
  const began: string[] = [];
  const temporal = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, populationPort) },
    activities: { ...createHostActivities({ scriptTimeoutMs: 1_000, handlerTimeoutMs: 24 * 60 * minute, effects: async (request) => {
      began.push(request.occurrence.elementId);
      return handle();
    } }),
      // Without its process, whose answer comes in real time and not in the stand-in's.
      evaluateScript: async (request: ScriptRequest) => evaluateScript(request, { timeoutMs: 1_000 }) },
    scheduler: { ...inOrder, suggests: () => held.rolls },
  });
  for (const queue of unserved) temporal.stopPolling(queue);
  const client = new ProcessClient(temporal.client(), engine);
  const quiet = (): Promise<boolean> => temporal.settle(undefined, { patient: false });
  const config: HostConfig = { scheduling: "durable" as HostConfig["scheduling"], historyEventBudget: null };
  void temporal.as("a client", () => client.start({ workflowId: "W", program, config, start: { kind: "start", commandId: "start", instanceId: "W", variables: [] } }));
  await quiet();
  return {
    temporal, held, began, quiet,
    /** Every Activity of every Run, with its Task Queue. */
    sent: () => (temporal.executions.get("W") ?? []).flatMap(({ ordinal, scheduled }) => scheduled.map(([name, , queue]) => [ordinal, name, queue] as const)),
    waits: (): readonly string[] => {
      const page = temporal.peek("W", "hostView", 0) as { readonly text: string };
      return ((JSON.parse(page.text) as HostSnapshot).view?.openWaits ?? []).map(({ id }) => id.elementId).sort();
    },
    complete: (elementId: string) => void temporal.as("a client", () => client.command("W", { kind: "command", commandId: `complete ${elementId}`,
      occurrence: { processInstanceId: "W", elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] } })),
  };
}

test("each effect goes to its handler's queue, and one nobody serves waits while the others go on, until its Worker starts", async () => {
  const run = await instance(await model(`<bpmn:parallelGateway id="Split"/><bpmn:parallelGateway id="Join"/>`, service("A"), user("U"), external("B"), user("V"),
    flows(["Start", "Split"], ["Split", "A"], ["A", "U"], ["U", "Join"], ["Split", "B"], ["B", "V"], ["V", "Join"], ["Join", "End"])), [topicQueue]);
  assert.deepEqual([...run.sent()].sort(), [[1, "executeEffect", probe], [1, "executeEffect", topicQueue]].sort());
  assert.deepEqual([run.began, run.waits()], [["A"], ["B", "U"]]);
  let over = false;
  run.temporal.after(3 * 60 * minute, "the test", "three hours", () => { over = true; });
  assert.ok(await run.temporal.settle(() => over));
  assert.deepEqual([run.began, run.waits()], [["A"], ["B", "U"]], "no time ends the wait, and no attempt is made");
  assert.ok(run.sent().every(([, , queue]) => queue === probe || queue === topicQueue), "a slot lent anew goes to the same queue");
  run.temporal.startPolling(topicQueue);
  await run.quiet();
  assert.deepEqual([run.began, run.waits()], [["A", "B"], ["U", "V"]]);
});

test("a later run of an effect goes to the same queue, in the next Run of the chain too, where nothing states the queue", async () => {
  let runs = 0;
  const run = await instance(await model(`<bpmn:parallelGateway id="Split"/><bpmn:parallelGateway id="Join"/>`, retried("Slow", "PT1H"), user("U"),
    flows(["Start", "Split"], ["Split", "Slow"], ["Slow", "Join"], ["Split", "U"], ["U", "Join"], ["Join", "End"])), [],
  () => (runs += 1) === 1 ? technicalFailure : success);
  assert.deepEqual(run.waits(), ["Slow", "U"]);
  run.held.rolls = true;
  run.complete("U");
  await run.temporal.settle(() => run.temporal.run("W")!.ordinal === 2, { patient: false });
  run.held.rolls = false;
  await run.temporal.settle();
  assert.deepEqual(run.sent(), [[1, "executeEffect", probe], [2, "executeEffect", probe]]);
  assert.equal(run.temporal.run("W")!.status, "COMPLETED");
});

test("a Script goes to the Scripts' queue, waits there while nobody serves it, and is evaluated once somebody does", async () => {
  const scripts = scriptQueue(engine);
  const run = await instance(await model(`<bpmn:scriptTask id="S" scriptFormat="javascript"><bpmn:script>1</bpmn:script></bpmn:scriptTask>`, flows(["Start", "S"], ["S", "End"])), [scripts]);
  assert.deepEqual([run.sent(), run.waits()], [[[1, "evaluateScript", scripts]], ["S"]]);
  run.temporal.startPolling(scripts);
  await run.quiet();
  assert.equal(run.temporal.run("W")!.status, "COMPLETED");
});

test("a Service Task whose binding names the protocol of Scripts goes to its handler as any other, and a Script beside it is evaluated", async () => {
  const text = JSON.stringify(await model(service("Bound"), `<bpmn:scriptTask id="S" scriptFormat="javascript"><bpmn:script>1</bpmn:script></bpmn:scriptTask>`,
    flows(["Start", "S"], ["S", "Bound"], ["Bound", "End"])));
  const bound = text.replaceAll("urn:bpmn-lean:effect-protocol:activity-v1", scriptProtocol);
  assert.notEqual(bound, text, "the model's Service Task has the protocol that is replaced");
  const run = await instance(JSON.parse(bound) as JsonValue);
  assert.deepEqual(run.sent(), [[1, "evaluateScript", scriptQueue(engine)],
    [1, "executeEffect", handlerQueue(engine, { protocol: scriptProtocol, operation: "urn:bpmn-lean:effect-operation:probe-v1" })]]);
  assert.equal(run.temporal.run("W")!.status, "COMPLETED");
});
