/**
 * What the driver of a Timer start makes of a population that ended, and of one that is only silent, over the whole engine on the
 * stand-in for Temporal: the first ends the driver, the second never does.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { hosted } from "./fixtures/hosted-population.ts";

const load = async (name: string): Promise<unknown> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as unknown;
const { TimerClient } = await load("timer-client") as typeof import("../src/timer-client.ts");
const { TimerDriverState } = await load("timer-driver") as typeof import("../src/timer-driver.ts");
const { timerDriverWorkflowId, populationIngressWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");
const { Scheduling } = await load("protocol") as typeof import("../src/protocol.ts");

const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
const ingress = populationIngressWorkflowId("P");
const minuteMs = 60_000;

/** An active driver of a deployment that starts every minute, once it started its first instance. */
async function driving() {
  const { temporal, deployStarted } = await hosted(undefined, { config });
  await deployStarted(await wireProgram("message", [], `<bpmn:userTask id="Wait"/><bpmn:sequenceFlow id="F0" sourceRef="Start" targetRef="Wait"/><bpmn:sequenceFlow id="F1" sourceRef="Wait" targetRef="End"/>`,
    null, { key: "Timed", starting: `<bpmn:timerEventDefinition id="StartD"><bpmn:timeCycle>R/PT1M</bpmn:timeCycle></bpmn:timerEventDefinition>` }));
  const id = timerDriverWorkflowId("P", 3, "Start");
  void temporal.as("a caller", () => new TimerClient(temporal.client(), "q", config)
    .order({ population: "P", deploymentId: 3, startEvent: "Start" }, { state: TimerDriverState.Active, revision: 0 }));
  const view = () => temporal.peek(id, "timerView") as import("../src/timer-driver.ts").TimerDriverView;
  assert.ok(await temporal.settle(() => temporal.run(id)?.tasked === true && view().lastStart !== null && view().nextDueMs !== null, { limit: 5_000 }));
  return { temporal, id, view, first: view().lastStart!.dueMs };
}

test("a driver whose population ended stops and says so, and does not claim that the date began no instance", async () => {
  const { temporal, id, view, first } = await driving();
  temporal.terminate(ingress);
  assert.ok(await temporal.settle(() => temporal.run(id)!.status === "COMPLETED", { limit: 5_000 }));
  const { state, stoppedBy, notMade } = view();
  assert.deepEqual([state, stoppedBy], [TimerDriverState.Stopped, "host.population.ended"]);
  assert.deepEqual(notMade.map(({ reason, refusal, count, firstDueMs }) => [reason, refusal, count, firstDueMs - first]), [["answerLost", null, 1, minuteMs]]);
});

test("a driver whose population is silent for hours goes on with the same date once it answers", async () => {
  const { temporal, id, view, first } = await driving();
  temporal.breaks(ingress);
  const until = temporal.now + 180 * minuteMs;
  await temporal.settle(() => temporal.now >= until, { limit: 20_000 });
  assert.deepEqual([temporal.run(id)!.status, view().state, view().underWayDueMs], ["RUNNING", TimerDriverState.Active, first + minuteMs]);
  temporal.mends(ingress);
  assert.ok(await temporal.settle(() => view().lastStart!.dueMs > first, { limit: 5_000 }));
  assert.deepEqual([view().lastStart!.dueMs, view().state], [first + minuteMs, TimerDriverState.Active]);
});
