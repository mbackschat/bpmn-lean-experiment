/** The one place that ends a question to the engine for the person who waits for it. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { EngineHost } from "@bpmn-lean/engine-api";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { InPersonsTime } from "@bpmn-lean/platform-contracts";
import { ProcessIncidentObservationStatus, createBpmnEngineGatewayRuntime } from "@bpmn-lean/platform-engine-gateway";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";

import { limits, profileRelations } from "./support.ts";

const { askedForPerson } = await import(new URL("../dist/asked-for-a-person.js", import.meta.url).href) as typeof import("../src/asked-for-a-person.ts");

/** The time of a person whose request is over as soon as the engine was asked. */
const over: InPersonsTime = async (work, late) => {
  void work();
  return late();
};
const silence = <Part extends object>(part: Part): Part => new Proxy(part, { get: (of, name) => typeof Reflect.get(of, name) === "function" ? () => new Promise<never>(() => undefined) : Reflect.get(of, name) as unknown });
const memory = createMemoryEngineHostRuntime({ taskQueue: "gateway-test" });
const silent: EngineHost = { ...memory.host, processes: silence(memory.host.processes), population: silence(memory.host.population), timers: silence(memory.host.timers), schedules: silence(memory.host.schedules) };
const isEnded = (error: unknown): boolean => error instanceof DiagnosedFailure && error.diagnosis === FailureDiagnosis.EngineQuestionUnanswered;

test("whoever waits is told that a question got no answer, and nothing that was sent is given up", async () => {
  const host = askedForPerson(silent, over);
  const ended: Record<string, string[]> = {};
  for (const part of ["processes", "population", "timers", "schedules"] as const) {
    for (const [name, call] of Object.entries(host[part]).filter(([, value]) => typeof value === "function")) {
      const answer = await Promise.race([(call as () => Promise<unknown>)().catch(isEnded), new Promise((resolve) => { setImmediate(resolve, "goes on"); })]);
      if (answer === true) (ended[part] ??= []).push(name);
    }
  }
  assert.deepEqual(ended, {
    processes: ["observation", "taskObservation", "hostView", "publication", "describe", "startVerdict", "failing", "instancesSince", "endedSince", "retentionMs"],
    population: ["standing", "sighting"],
  });
});

test("the gateways that read an instance ask for the person, and wait as long as it takes where there is none", async () => {
  const opened = (inPersonsTime?: InPersonsTime) => createBpmnEngineGatewayRuntime({
    ...limits, profileRelations, reportFailure: () => undefined, reportRefusedCompletion: () => undefined, servedRequirements: memory.host.served,
    temporalAddress: "unused", temporalTls: null, temporalNamespace: "unused", temporalTaskQueue: "gateway-test", temporalConnectTimeoutMs: 1,
    engineHostRuntime: { ...memory, host: silent }, ...(inPersonsTime === undefined ? {} : { inPersonsTime }),
  });
  const instance = (of: ReturnType<typeof opened>) => ({ locator: of.processWork.canonicalLocator("instance"), hostingProcessInstanceId: "instance" });
  const hurried = opened(over);
  assert.equal((await hurried.processOperations.observeIncidents(instance(hurried))).status, ProcessIncidentObservationStatus.Unavailable);
  const taskId = { processInstanceId: "instance", elementId: "Task", activation: 1 };
  assert.equal((await hurried.processWork.readWorkDetail({ ...instance(hurried), taskId, inputVariableNames: [] })).status, "unavailable");
  const unhurried = opened();
  assert.equal(await Promise.race([unhurried.processOperations.observeIncidents(instance(unhurried)), new Promise((resolve) => { setTimeout(resolve, 20, "waits"); })]), "waits");
});
