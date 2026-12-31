/**
 * A thrown Signal whose receiver fails tells its thrower nothing (CIB-INT-0033), so the population remembers it: which step
 * of which Process, why, how often and when, and the newest instances on either side.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { inMemory, overTemporal } from "./fixtures/both-hosts.ts";
import { signalThrowerTwice, wireProgram } from "./fixtures/boundary-sequence.ts";
import { completeTask } from "./fixtures/capacity-journey.ts";
import { flows, user } from "./fixtures/service-tasks.ts";
import type { JsonValue } from "../src/port.ts";
import type { FailedSignal } from "../src/signal-notices.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { processInstanceWorkflowId } = await load("client") as typeof import("../src/client.ts");
const { Scheduling } = await load("protocol") as typeof import("../src/protocol.ts");

const config = { scheduling: Scheduling.External, historyEventBudget: null };
/** A choice that no instance here can make: it reads a variable that none has. */
const unmade = `<bpmn:exclusiveGateway id="Choice"/>${[1, 2].map((value) => `<bpmn:sequenceFlow id="Taken${String(value)}" sourceRef="Choice" targetRef="End">
  <bpmn:conditionExpression>\${missing == ${String(value)}}</bpmn:conditionExpression></bpmn:sequenceFlow>`).join("")}`;
const caught = `<bpmn:intermediateCatchEvent id="Catch"><bpmn:signalEventDefinition id="CatchD" signalRef="Z"/></bpmn:intermediateCatchEvent>`;
const failsAfterCatch = (): Promise<JsonValue> => wireProgram("signal", ["Z"], caught + unmade + flows(["Start", "Catch"], ["Catch", "Choice"]), null, { key: "Waiting" });
const goesOn = (): Promise<JsonValue> => wireProgram("signal", ["Z"], caught + user("After") + flows(["Start", "Catch"], ["Catch", "After"], ["After", "End"]), null, { key: "Healthy" });
const failsAtStart = (): Promise<JsonValue> => wireProgram("signal", ["Z"], unmade + flows(["Start", "Choice"]), null,
  { key: "Begun", starting: `<bpmn:signalEventDefinition id="StartD" signalRef="Z"/>` });

for (const [host, hosts] of [["in memory", inMemory], ["over Temporal", overTemporal]] as const) {
  test(`a receiver that fails and a start that is refused are each one line, counted again with the next Signal, ${host}`, async () => {
    const { processes, population, ask, settled } = hosts(config);
    const deploy = async (label: string, program: JsonValue): Promise<number> => {
      const answer = await ask(() => population.registerDeployment({ deploymentRequestId: label, label: null, digest: label, program }));
      return "deploymentId" in answer ? answer.deploymentId : assert.fail(JSON.stringify(answer));
    };
    const start = async (deploymentId: number, program: JsonValue, instanceId: string): Promise<void> => {
      const { outcome } = await ask(() => processes.start({ workflowId: processInstanceWorkflowId("P", instanceId), program, config,
        population: { population: "P", deploymentId }, start: { kind: "start", commandId: `start ${instanceId}`, instanceId, variables: [] } }));
      assert.equal(outcome, "committed");
    };
    const complete = async (elementId: string): Promise<void> => {
      const command = completeTask(elementId, elementId, 1) as Record<string, JsonValue>;
      const { outcome } = await ask(() => processes.command(processInstanceWorkflowId("P", "S"),
        { ...command, occurrence: { processInstanceId: "S", elementId, activation: 1 } }));
      assert.equal(outcome, "committed", "the step that throws commits whatever its receivers do");
      await settled();
    };
    const waits = async (instanceId: string) =>
      ((await ask(() => processes.hostView(processInstanceWorkflowId("P", instanceId)))).view?.openWaits ?? []).map(({ id }) => id.elementId);
    const told = async (): Promise<readonly FailedSignal[]> => (await ask(() => population.standing())).notices.failed;

    const [thrower, waiting, healthy] = [await signalThrowerTwice("Z"), await failsAfterCatch(), await goesOn()];
    const [sends, fails, , begins] = [await deploy("sends", thrower), await deploy("fails", waiting), await deploy("healthy", healthy), await deploy("begins", await failsAtStart())];
    await start(sends, thrower, "S");
    await start(fails, waiting, "R");
    await start(3, healthy, "H");
    await ask(() => population.command("broadcast", { commandId: "from outside", address: { name: "Z" }, variables: [] }));
    assert.deepEqual(await told(), [], "whoever broadcasts from outside reads each failure in the answer");
    assert.deepEqual([await waits("R"), await waits("H")], [["Catch"], ["After"]]);

    await complete("T1");
    const first = await told();
    assert.deepEqual(first.map(({ code: _code, firstMs: _first, lastMs: _last, ...line }) => line).sort((left, right) => left.deploymentId! - right.deploymentId!), [
      { deploymentId: fails, elementId: "Catch", count: 1, receiver: { kind: "waits", processInstanceId: "R" }, senderId: "S" },
      { deploymentId: begins, elementId: "Start", count: 1, receiver: { kind: "start", processId: "Begun" }, senderId: "S" },
    ]);
    assert.ok(first.every(({ code, firstMs, lastMs }) => code === "unknown-variable" && firstMs === lastMs && firstMs > 0), JSON.stringify(first));
    await complete("T2");
    const second = await told();
    assert.deepEqual(second.map(({ count, firstMs }) => [count, firstMs]), first.map(({ firstMs }) => [2, firstMs]));
    assert.ok(second.every(({ firstMs, lastMs }) => lastMs >= firstMs));
    assert.deepEqual(await waits("R"), ["Catch"], "the receiver waits on");
  });
}

/** Begins with the Signal `from` and does `body` between its start and its end. */
const begunBy = (key: string, from: string, body: string, ...signals: readonly string[]): Promise<JsonValue> =>
  wireProgram("signal", [from, ...signals], body, null, { key, starting: `<bpmn:signalEventDefinition id="StartD" signalRef="${from}"/>` });
const throwing = (signal: string): string => `<bpmn:intermediateThrowEvent id="Throw"><bpmn:signalEventDefinition id="ThrowD" signalRef="${signal}"/></bpmn:intermediateThrowEvent>` +
  flows(["Start", "Throw"], ["Throw", "End"]);

for (const [host, hosts] of [["in memory", inMemory], ["over Temporal", overTemporal]] as const) {
  test(`where Signals start a chain of instances named by digests, the line names receiver and sender so that both are found, ${host}`, async () => {
    const { processes, population, ask, settled } = hosts(config);
    const deploy = async (label: string, program: JsonValue): Promise<number> => {
      const answer = await ask(() => population.registerDeployment({ deploymentRequestId: label, label: null, digest: label, program }));
      return "deploymentId" in answer ? answer.deploymentId : assert.fail(JSON.stringify(answer));
    };
    const thrower = await signalThrowerTwice("Z");
    const first = await deploy("thrower", thrower);
    await deploy("relay", await begunBy("Relay", "Z", throwing("Y"), "Y"));
    // The earlier deployment starts first, so its instance waits when the other one throws.
    const waits = await deploy("waits", await begunBy("Waits", "Y", caught.replace('signalRef="Z"', 'signalRef="X"') + unmade + flows(["Start", "Catch"], ["Catch", "Choice"]), "X"));
    const sends = await deploy("sends", await begunBy("Sends", "Y", throwing("X"), "X"));
    await ask(() => processes.start({ workflowId: processInstanceWorkflowId("P", "S"), program: thrower, config,
      population: { population: "P", deploymentId: first }, start: { kind: "start", commandId: "start S", instanceId: "S", variables: [] } }));
    const { outcome } = await ask(() => processes.command(processInstanceWorkflowId("P", "S"), { ...completeTask("c".repeat(250), "T1", 1) as Record<string, JsonValue>,
      occurrence: { processInstanceId: "S", elementId: "T1", activation: 1 } }));
    assert.equal(outcome, "committed");
    await settled();

    const [line, ...others] = (await ask(() => population.standing())).notices.failed;
    assert.ok(line !== undefined && others.length === 0 && line.receiver.kind === "waits", JSON.stringify([line, others]));
    assert.deepEqual([line.deploymentId, line.elementId, line.code, line.count], [waits, "Catch", "unknown-variable", 1]);
    const [receiver, sender] = [line.receiver.processInstanceId ?? assert.fail(), line.senderId ?? assert.fail()];
    assert.match(receiver, new RegExp(`^start:sha256:[0-9a-f]{64}:1:${String(waits)}$`, "u"));
    assert.match(sender, new RegExp(`^start:sha256:[0-9a-f]{64}:1:${String(sends)}$`, "u"));
    const { view } = await ask(() => processes.hostView(processInstanceWorkflowId("P", receiver)));
    assert.deepEqual(view?.openWaits.map(({ id }) => [id.processInstanceId, id.elementId]), [[receiver, "Catch"]]);
  });
}

for (const [host, hosts] of [["in memory", inMemory], ["over Temporal", overTemporal]] as const) {
  test(`a receiver that waits in a called Process is named as the instance that was started, ${host}`, async () => {
    const { processes, population, ask, settled } = hosts(config);
    const ends = [1, 2].map((value) => `<bpmn:endEvent id="ChildEnd${String(value)}"/><bpmn:sequenceFlow id="ChildTaken${String(value)}" sourceRef="Way" targetRef="ChildEnd${String(value)}">
      <bpmn:conditionExpression>\${missing == ${String(value)}}</bpmn:conditionExpression></bpmn:sequenceFlow>`).join("");
    const child = `<bpmn:process id="Child" isExecutable="true" camunda:historyTimeToLive="P1D"><bpmn:startEvent id="Begin"/>${caught}<bpmn:exclusiveGateway id="Way"/>
      <bpmn:sequenceFlow id="ToCatch" sourceRef="Begin" targetRef="Catch"/><bpmn:sequenceFlow id="ToWay" sourceRef="Catch" targetRef="Way"/>${ends}</bpmn:process>`;
    const caller = await wireProgram("signal", ["Z"], `<bpmn:callActivity id="Call" calledElement="Child"/>${flows(["Start", "Call"], ["Call", "End"])}`, null, { key: "Caller", beside: child });
    for (const [deploymentId, program, instanceId] of [[1, await signalThrowerTwice("Z"), "S"], [2, caller, "Root"]] as const) {
      await ask(() => population.registerDeployment({ deploymentRequestId: instanceId, label: null, digest: instanceId, program }));
      const { outcome } = await ask(() => processes.start({ workflowId: processInstanceWorkflowId("P", instanceId), program, config,
        population: { population: "P", deploymentId }, start: { kind: "start", commandId: `start ${instanceId}`, instanceId, variables: [] } }));
      assert.equal(outcome, "committed");
    }
    const waits = (await ask(() => processes.hostView(processInstanceWorkflowId("P", "Root")))).view?.openWaits ?? [];
    assert.ok(waits.some(({ id }) => id.elementId === "Catch" && id.processInstanceId !== "Root"), "the wait is one of the called instance");
    const { outcome } = await ask(() => processes.command(processInstanceWorkflowId("P", "S"), { ...completeTask("T1", "T1", 1) as Record<string, JsonValue>,
      occurrence: { processInstanceId: "S", elementId: "T1", activation: 1 } }));
    assert.equal(outcome, "committed");
    await settled();
    const { failed } = (await ask(() => population.standing())).notices;
    assert.deepEqual(failed.map(({ deploymentId, elementId, receiver, senderId }) => [deploymentId, elementId, receiver, senderId]),
      [[2, "Catch", { kind: "waits", processInstanceId: "Root" }, "S"]]);
  });
}
