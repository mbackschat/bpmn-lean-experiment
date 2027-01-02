/** The one place that ends a question to the engine for the person who waits for it. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { EngineHost } from "@bpmn-lean/engine-api";
import { DiagnosedFailure, FailureDiagnosis, withoutPerson } from "@bpmn-lean/platform-contracts";
import type { InPersonsTime } from "@bpmn-lean/platform-contracts";
import { ProcessIncidentObservationStatus, createBpmnEngineGatewayRuntime } from "@bpmn-lean/platform-engine-gateway";
import { createMemoryEngineHostRuntime, sendLimitEpochMs, sendingBefore } from "@bpmn-lean/platform-engine-gateway/testing";

import { limits, profileRelations } from "./support.ts";

const { askedForPerson } = await import(new URL("../dist/asked-for-a-person.js", import.meta.url).href) as typeof import("../src/asked-for-a-person.ts");

/** The time of a person whose request is over as soon as the engine was asked. */
const over: InPersonsTime = async (work, late) => {
  void work(Date.now());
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

test("a question that was given up sends nothing any more, and one that nobody waits for keeps the time of the work it belongs to", async () => {
  const limits: number[] = [];
  const noting: EngineHost = { ...memory.host, processes: { ...memory.host.processes, retentionMs: async () => {
    limits.push(sendLimitEpochMs());
    return null;
  } } };
  const until = Date.now() + 60_000;
  const waiting: InPersonsTime = async (work) => await work(until);
  const ask = async (inPersonsTime: InPersonsTime) => { await askedForPerson(noting, inPersonsTime).processes.retentionMs(); };
  await ask(waiting);
  await sendingBefore(until - 30_000, async () => { await ask(waiting); });
  await sendingBefore(until - 30_000, async () => { await ask(withoutPerson); });
  await ask(withoutPerson);
  // A second later than the person is told, so that the person's words come first and not those of a request that ran out of time.
  assert.deepEqual(limits, [until + 1_000, until - 30_000, until - 30_000, Infinity]);
});

test("the failing instances that Temporal does not tell are told as unanswered, and a fault of the program is told as it is", async () => {
  const told = async (thrown: Error): Promise<unknown> => {
    const processes: EngineHost["processes"] = { ...memory.host.processes, failing: async () => { throw thrown; } };
    const gateway = createBpmnEngineGatewayRuntime({
      ...limits, profileRelations, reportFailure: () => undefined, reportRefusedCompletion: () => undefined, servedRequirements: memory.host.served,
      temporalAddress: "unused", temporalTls: null, temporalNamespace: "unused", temporalTaskQueue: "gateway-test", temporalConnectTimeoutMs: 1,
      engineHostRuntime: { ...memory, host: { ...memory.host, processes } },
    });
    return await gateway.processOperations.failingInstances().then(() => assert.fail("they were told"), (error: unknown) => error);
  };
  const [away, fault] = [Object.assign(new Error("away"), { code: 14, details: "", metadata: {} }), new TypeError("a fault")];
  const unanswered = await told(away);
  assert.ok(isEnded(unanswered));
  assert.equal((unanswered as Error).cause, away);
  assert.equal(await told(fault), fault);
});
