/**
 * A Process that starts its successor by Signal goes on for ever: no instance's identity grows with the number of those
 * before it (`derivedInstanceId`). The host names its own arrivals after their wait, so an instance's identity is in its
 * successor's twice where a Timer or a service result leads to the throw, in the command and in the emitter.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { JsonValue } from "../src/port.ts";
import { inMemory } from "./fixtures/both-hosts.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { completeTask } from "./fixtures/capacity-journey.ts";
import { firesAt } from "./fixtures/host-views.ts";
import { flows, timer, user } from "./fixtures/service-tasks.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { processInstanceWorkflowId } = await load("client") as typeof import("../src/client.ts");
const { Scheduling } = await load("protocol") as typeof import("../src/protocol.ts");

const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
const generations = 100;
const waits = [["a User Task", user("Wait")], ["a Timer", `<bpmn:intermediateCatchEvent id="Wait">${timer("PT1M")}</bpmn:intermediateCatchEvent>`]] as const;

for (const [named, wait] of waits) {
  test(`a Process whose every instance starts the next by Signal after ${named} passes ${String(generations)} generations`, async () => {
    const { processes, population } = inMemory(config);
    const program = await wireProgram("signal", [], `${wait}<bpmn:intermediateThrowEvent id="Throw"><bpmn:signalEventDefinition id="ThrowD" signalRef="Next"/></bpmn:intermediateThrowEvent>` +
      flows(["Start", "Wait"], ["Wait", "Throw"], ["Throw", "End"]), "Next", { starting: `<bpmn:signalEventDefinition id="StartD" signalRef="Next"/>` });
    assert.ok("deploymentId" in await population.registerDeployment({ deploymentRequestId: "D", label: null, digest: "d", program }));
    const begun = await population.command("broadcast", { commandId: "0d9f6b54-6f0e-4a5b-9a53-0c1d2e3f4a5b", address: { name: "Next" }, variables: [] });
    let instanceId = (begun as unknown as { resolution: { entries: { instanceId: string }[] } }).resolution.entries[0]!.instanceId;
    let longest = 0;
    for (let generation = 1; generation < generations; generation += 1) {
      const before = new Set((await processes.instancesSince("q", null, null)).chains.map(({ workflowId }) => workflowId));
      const workflowId = processInstanceWorkflowId("P", instanceId);
      const [open] = (await processes.hostView(workflowId)).view!.openWaits;
      const occurrence = open!.id as unknown as JsonValue;
      const result = named === "a Timer"
        ? await processes.arrive(workflowId, { kind: "timerFire", commandId: "the host's", occurrence, logicalTimeMs: firesAt(open!)! })
        : await processes.command(workflowId, { ...completeTask(`4a5b0c1d-2e3f-4a5b-9a53-${String(generation).padStart(12, "0")}`, "Wait", 1, []) as Record<string, JsonValue>, occurrence });
      assert.equal(result.outcome, "committed");
      const next = (await processes.instancesSince("q", null, null)).chains.find((chain) => !before.has(chain.workflowId));
      assert.ok(next !== undefined, `instance ${String(generation)} started no successor, and nobody was told`);
      instanceId = (await processes.hostView(next.workflowId)).view!.openWaits[0]!.id.processInstanceId;
      longest = Math.max(longest, Buffer.byteLength(instanceId));
    }
    assert.ok(longest <= 255, `the longest identity took ${String(longest)} bytes`);
  });
}
