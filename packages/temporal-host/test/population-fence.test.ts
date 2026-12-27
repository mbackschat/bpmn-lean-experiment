/**
 * The Updates a fan-out needs of its Run before the ingress can carry it (`receiversUntilCarried`,
 * `population-fence.ts`), for a broadcast to 1,000 receivers beside a queue that holds all the ingress admits.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { Order, orderInstances, orderProgram, recall } from "./fixtures/order-burst.ts";
import type { JsonValue, Wire } from "../src/port.ts";

const load = async (name: string): Promise<unknown> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as unknown;
const { chainCapacity } = await load("capacity") as typeof import("../src/capacity.ts");
const { historyBudget } = await load("population-history") as typeof import("../src/population-history.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort: port } = await load("population-port") as typeof import("../src/population-port.ts");
const population = await load("population") as typeof import("../src/population.ts");
const carry = await load("population-carry") as typeof import("../src/population-carry.ts");
const { runLacks, takesOthers, updateBudget } = await load("population-fence") as typeof import("../src/population-fence.ts");
const { Scheduling } = await load("protocol") as typeof import("../src/protocol.ts");
const { fanOutCapacityCode, historyBudgetCode, populationCapacity } = population;

const frame = { population: "P", config: { scheduling: Scheduling.Durable, effectStartToCloseMs: 60_000, historyEventBudget: null },
  rolloverEvents: null, continuationBytes: chainCapacity.continuationBytes, historyBytes: historyBudget.bytes, queryBytes: chainCapacity.queryBytes };
type State = Extract<ReturnType<typeof population.enqueueCommand<ReturnType<typeof port.machineOf>>>, { state: unknown }>["state"];

const digest = "d".repeat(64);
const program = kernelPort.decodeProgram(await orderProgram(Order.Recalled));
const receiver = (() => {
  const [{ start } = assert.fail()] = orderInstances(0, 1);
  const started = kernelPort.step(program, null, kernelPort.decodeStimulus(start).input);
  assert.ok(started.committed);
  const [first] = port.signalReceivers(program, started.state,
    port.emissionAddress(port.broadcastEmission(port.decodeCommand("broadcast", recall).command)), null);
  return JSON.stringify(first);
})();

/** The ingress once it scanned the broadcast's 1,000 receivers, beside a queue filled with what it admits. */
function scanned(identityLength: number, workflowIdLength: number): State {
  const enqueue = (state: State, commandId: string, kind: "broadcast" | "publish", command: JsonValue) =>
    population.enqueueCommand(frame, state, commandId, kind, command, digest, []);
  const first = enqueue({ ...population.emptyIngress, identityBytes: identityLength, identifierBytes: 20 }, "recall", "broadcast", recall);
  assert.ok("state" in first);
  let [state] = population.advance(port, frame, first.state, 1);
  for (let bytes = 60_000, index = 0; bytes >= 1;) {
    const queued = enqueue(state, `q${String(index)}`, "publish", { pad: "x".repeat(bytes) });
    if ("state" in queued) [state, index] = [queued.state, index + 1];
    else bytes = Math.floor(bytes / 2);
  }
  const chains = Array.from({ length: populationCapacity.receivers }, (_, index) => {
    const instanceId = String(index).padStart(identityLength, "I");
    return { workflowId: String(index).padEnd(workflowIdLength, "w"), instanceId, refusesVariables: false,
      receivers: [JSON.parse(receiver.replaceAll("recalled_0", instanceId)) as Wire] };
  });
  return population.answer(port, frame, state, { kind: "signalScan", chains, starts: [] }, populationCapacity.receivers);
}

for (const [identityLength, workflowIdLength] of [[36, 85], [36, 1_000], [108, 1_000]] as const) {
  test(`identities of ${String(identityLength)} and Workflow IDs of ${String(workflowIdLength)}: the ingress can carry the fan-out after as many receivers as it measured`, () => {
    let state = scanned(identityLength, workflowIdLength);
    const measured = carry.receiversUntilCarried(port, frame, state);
    assert.ok(measured > 500, String(measured));
    for (let reached = 0; reached < measured; reached += 1) {
      if (reached === measured - 2) assert.equal(carry.fittedIngress(port, frame, state), null);
      const [next, action] = population.advance(port, frame, state, 1);
      assert.ok(action?.kind === "deliver");
      state = population.answer(port, frame, next, { kind: "reached", outcome: { kind: "committed", instanceId: "", intents: [] } },
        populationCapacity.receivers);
    }
    assert.notEqual(carry.fittedIngress(port, frame, state), null);
  });
}

test("a Run as good as fresh holds a fan-out carried after 945 receivers, and none that needs one more", () => {
  const holds = () => true;
  assert.equal(runLacks(updateBudget.resumed, 945, 0, holds), null);
  assert.equal(runLacks(updateBudget.resumed, 946, 0, holds), fanOutCapacityCode);
  assert.equal(runLacks(0, 1, 0, () => false), historyBudgetCode);
  // What the fan-out may still need and the margin stay when the Run takes no other Update.
  const last = Array.from({ length: updateBudget.perRun }, (_, accepted) => accepted).findLast((accepted) => takesOthers(accepted, 945, false))!;
  assert.equal(last + 1 + 945 * updateBudget.receiver + updateBudget.margin, updateBudget.perRun);
  assert.ok(!takesOthers(updateBudget.resumed, 0, true));
});
