/** Product 2's terms for a definition's timer: its schedule, and the engine's state, dates and refusals without a locator. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { BpmnEngineGateway, BpmnTimerStartGateway, DefinitionCompilationStatus, DefinitionRegistrationStatus, DefinitionStartReadinessStatus, DefinitionStartStatus } from "@bpmn-lean/platform-engine-gateway";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";

import { limits, profileRelations, sha256, standardProfile } from "./support.ts";

const beganMs = Date.parse("2027-01-01T00:00:00.000Z");
const timed = (timer: string): Uint8Array => new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t"><process id="Timed" isExecutable="true">
<startEvent id="S">${timer === "" ? "" : `<timerEventDefinition id="T">${timer}</timerEventDefinition>`}</startEvent>
<sequenceFlow id="F" sourceRef="S" targetRef="E"/><endEvent id="E"/></process></definitions>`);

function engine() {
  const clock = { nowMs: beganMs };
  const { host } = createMemoryEngineHostRuntime({ taskQueue: "timers", now: () => clock.nowMs });
  return { clock, host, gateway: new BpmnEngineGateway({ ...limits, host, profileRelations }), timers: new BpmnTimerStartGateway(host) };
}

test("a compilation tells the schedule of the Timer start in each of its forms", async () => {
  const { gateway } = engine();
  for (const [timer, schedule] of [
    ["", null],
    ["<timeDate>2027-03-01T12:00:00Z</timeDate>", { kind: "date", at: "2027-03-01T12:00:00.000Z" }],
    ["<timeDuration>PT2H</timeDuration>", { kind: "duration", ms: 7_200_000 }],
    ["<timeCycle>R3/PT1H</timeCycle>", { kind: "cycle", periodMs: 3_600_000, repetitions: 3 }],
    ["<timeCycle>R/PT1H</timeCycle>", { kind: "cycle", periodMs: 3_600_000, repetitions: null }],
    ["<timeCycle>0 0 6 * * ?</timeCycle>", { kind: "cron", expression: "0 0 6 * * ?" }],
  ] as const) {
    const result = await gateway.compileDefinition({ bytes: timed(timer), resources: [], sourceId: "s", semanticProfile: standardProfile, expectedSha256: undefined });
    assert.ok(result.status === DefinitionCompilationStatus.Accepted, `${timer} ${JSON.stringify(result.diagnostics)}`);
    assert.deepEqual(result.timerStartSchedule, schedule);
  }
});

test("a timer is ordered on its revision and told with its dates and its last start, without a private name", async () => {
  const { clock, host, gateway, timers } = engine();
  const bytes = timed("<timeCycle>R/PT1H</timeCycle>");
  const identity = { ref: { definitionKey: "Timed", version: 1, sha256: await sha256(bytes) }, profile: standardProfile, sourceOverlay: null };
  assert.equal((await timers.read(identity, "S")).kind, "rejected");
  const registered = await gateway.registerDefinitionVersion({
    bytes, resources: [], sourceId: "s", semanticProfile: standardProfile, expectedSha256: identity.ref.sha256, expectedProcessId: "Timed", version: 1,
  });
  assert.equal(registered.status, DefinitionRegistrationStatus.Registered);
  assert.deepEqual(await timers.read(identity, "S"), { kind: "missing" });
  assert.equal((await timers.order(identity, "S", { state: "active", revision: 0 })).kind, "known");
  await host.timers.run();
  clock.nowMs += 3_600_000;
  await host.timers.run();
  const read = await timers.read(identity, "S");
  assert.ok(read.kind === "known");
  const { processInstanceId } = read.timer.lastStart!;
  assert.deepEqual(read.timer, {
    state: "active", revision: 1, nextDueAt: "2027-01-01T02:00:00.000Z", startingDueAt: null, notMade: [], stoppedBy: null,
    lastStart: { dueAt: "2027-01-01T01:00:00.000Z", processInstanceId },
  });
  const conflict = await timers.order(identity, "S", { state: "held", revision: 7 });
  assert.deepEqual([conflict.kind, conflict.kind === "conflict" && conflict.timer.state], ["conflict", "active"]);
  const replaced = await timers.order(identity, "S", { state: "replaced", revision: 1 });
  assert.equal(replaced.kind === "known" && replaced.timer.state, "replaced");
});

test("a start by hand of a version that only a timer starts names that start, and is sent as it was prepared", async () => {
  const { gateway } = engine();
  const bytes = timed("<timeCycle>R/PT1H</timeCycle>");
  const stored = { bytes, resources: [], sourceId: "s", semanticProfile: standardProfile, expectedSha256: await sha256(bytes), expectedProcessId: "Timed", version: 1 };
  assert.equal((await gateway.registerDefinitionVersion(stored)).status, DefinitionRegistrationStatus.Registered);
  const start = { ...stored, processInstanceId: "by-hand", initialVariables: [] };
  const unnamed = await gateway.prepareDefinitionVersion(start);
  assert.equal(unnamed.status === DefinitionStartStatus.Rejected && unnamed.failure.code, "no-start-event");
  const named = await gateway.prepareDefinitionVersion({ ...start, startEventId: "S" });
  assert.ok(named.status === DefinitionStartStatus.Admitted);
  const ready = await gateway.readyDefinitionVersionStart({ ...start, startEventId: "S", expectedIntent: named.intent, deployment: null });
  assert.ok(ready.status === DefinitionStartReadinessStatus.Ready);
  assert.equal((await ready.send()).status, DefinitionStartStatus.Started);
});
