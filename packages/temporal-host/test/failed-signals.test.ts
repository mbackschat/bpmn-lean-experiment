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
