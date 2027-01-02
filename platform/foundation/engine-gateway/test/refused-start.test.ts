/** Why the engine refuses a start that it took, each reason met by a model, in the words of a refused completion. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { BpmnEngineGateway, DefinitionStartStatus } from "@bpmn-lean/platform-engine-gateway";

import { limits, register, sha256, testHost } from "./support.ts";

const flow = (from: string, to: string) => `<bpmn:sequenceFlow id="${from}_${to}" sourceRef="${from}" targetRef="${to}"/>`;

const endless = `<bpmn:parallelGateway id="Fork"/><bpmn:exclusiveGateway id="Join"/><bpmn:manualTask id="Step"/><bpmn:endEvent id="End"/>${flow("Start", "Fork")}
  ${flow("Fork", "End")}${flow("Fork", "Join")}${flow("Join", "Step")}${flow("Step", "Join")}`;

/** How a start of the process with `body` ends, and how the engine describes it afterwards. */
async function start(body: string, initialVariables: readonly unknown[] = []) {
  const bytes = new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" id="Definitions" targetNamespace="urn:refused">
  <bpmn:process id="Refused" isExecutable="true"><bpmn:startEvent id="Start"/>${body}</bpmn:process></bpmn:definitions>`);
  const host = testHost();
  const gateway = new BpmnEngineGateway({ ...limits, host, profileRelations: () => [] });
  const request = {
    bytes, resources: [], sourceId: "refused", expectedSha256: await sha256(bytes), semanticProfile: "standard", expectedProcessId: "Refused", version: 1,
    processInstanceId: "I", initialVariables,
  } as Parameters<typeof gateway.startDefinitionVersion>[0];
  await register(gateway, request);
  const prepared = await gateway.prepareDefinitionVersion(request);
  assert.ok(prepared.status === DefinitionStartStatus.Admitted);
  const send = () => gateway.startDefinitionVersion(request);
  const described = (from = gateway) => from.describeDefinitionVersionStart({ processInstanceId: "I", expectedIntent: prepared.intent });
  return { gateway, host, send, described };
}

test("each reason, told by the answer, by a second sending and by the description alike", async () => {
  const timers = Array.from({ length: 65 }, (_, index) => `<bpmn:intermediateCatchEvent id="Wait${String(index)}"><bpmn:timerEventDefinition>
    <bpmn:timeDuration xsi:type="bpmn:tFormalExpression">PT1H</bpmn:timeDuration></bpmn:timerEventDefinition></bpmn:intermediateCatchEvent>
    <bpmn:endEvent id="End${String(index)}"/>${flow("Fork", `Wait${String(index)}`)}${flow(`Wait${String(index)}`, `End${String(index)}`)}`);
  const models = [
    [`<bpmn:parallelGateway id="Fork"/>${flow("Start", "Fork")}${timers.join("")}`, "tooManyTimers"],
    [endless, "tooManySteps"],
  ] as const;
  for (const [body, reason] of models) {
    const { send, described } = await start(body);
    const { refusal } = await send() as Readonly<{ refusal?: unknown }>;
    assert.equal((refusal as Readonly<{ reason?: string }>).reason, reason);
    assert.deepEqual(((await send()) as Readonly<{ refusal?: unknown }>).refusal, refusal);
    assert.deepEqual(await described(), { status: "notCommitted", refusal });
  }
});

test("an engine that does not tell the verdict, and a start that it never took", async () => {
  const { host, send, described } = await start(endless);
  assert.deepEqual(await described(), { status: "missing" }, "there is no refusal before the start");
  await send();
  for (const startVerdict of [async () => null, () => Promise.reject(new Error("connection refused"))]) {
    const processes = new Proxy(host.processes, { get: (target, name) => {
      if (name === "startVerdict") return startVerdict;
      const value: unknown = Reflect.get(target, name);
      return typeof value === "function" ? value.bind(target) : value;
    } });
    const other = new BpmnEngineGateway({ ...limits, host: { ...host, processes }, profileRelations: () => [] });
    assert.deepEqual(await described(other), { status: "notCommitted", refusal: null });
  }
  const long = Array.from({ length: 9 }, (_, index) => ({ name: `v${String(index)}`, value: { kind: "string", value: "a".repeat(8_192) } }));
  const unsent = await start(`<bpmn:userTask id="Task"/><bpmn:endEvent id="End"/>${flow("Start", "Task")}${flow("Task", "End")}`, long).then(({ send: sendLong }) => sendLong(), () => null);
  assert.ok(unsent === null || !("refusal" in unsent));
});
