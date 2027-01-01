/**
 * What the comparison around each validator and Query handler finds (`fixtures/written-by.ts`), which the stand-in for Temporal makes
 * in every test that uses it, and that each write it lets pass still happens.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { chainOf, hosted } from "./fixtures/hosted-population.ts";
import { allowed, allowedWritten, writtenBy } from "./fixtures/written-by.ts";
import { handlers } from "./fixtures/writing-handlers.ts";

const { populationIngressWorkflowId } = await import(new URL("../dist/population-address.js", import.meta.url).href) as typeof import("../src/population-address.ts");

for (const [name, written] of [
  ["reads", []],
  ["counts", ["handlers.count"]],
  ["lengthens", ["handlers.list"]],
  ["learns", ["handlers.reaching.workflowId"]],
  ["walks", ["handlers.fence.walked"]],
  ["settles", ["handlers.order.last.1.settled"]],
  ["keeps", ["kept.value"]],
  ["keeps in another made alike", ["kept.value"]],
  ["drops", ["a promise"]],
  ["refuses", ["handlers.count"]],
  ["begins", ["handlers.later", "a promise"]],
] as const) {
  test(`of a handler that ${name} the comparison tells ${written.length === 0 ? "nothing" : written.join(" and ")}`, () => {
    const handler: () => unknown = handlers()[name];
    assert.deepEqual(writtenBy(handler, handler).written, written);
  });
}

test("each write that a validator is allowed still happens", async () => {
  const { temporal, holds, start, publish, broadcast, deliver, answer } = await hosted();
  await answer(publish("first", "N"));
  assert.equal((await answer(deliver("R", "Second", "Q"))).outcome, "committed");
  for (const instanceId of ["L2", "L3"]) await start(instanceId, "L");
  let reaching = false;
  holds(({ label }) => label.startsWith("answer of populationDeliver") && (reaching = true));
  const sent = broadcast("second", "S");
  assert.ok(await temporal.settle(() => reaching, { limit: 500 }));
  // Chains that the broadcast has still to reach register meanwhile, and one asks at once what became of that.
  const ingress = temporal.client().workflow.getHandle(populationIngressWorkflowId("P"));
  const update = (name: string, id: string, given: object) =>
    temporal.as("a client", () => ingress.executeUpdate(name, { updateId: id, args: [given] })).catch((error: unknown) => error);
  const registering = ["L2", "L3"].flatMap((instanceId) => {
    const named = { workflowId: chainOf(instanceId), processInstanceId: instanceId, revision: 1 };
    return [update("register", instanceId, { ...named, deploymentId: 2, addresses: [] }), update("registrationVerdict", `${instanceId} asks`, { ...named, id: instanceId, reach: "none" })];
  });
  assert.ok(await temporal.settle(() => allowedWritten.has("hostIngress.early"), { limit: 500 }));
  holds(() => false);
  await answer(sent);
  await Promise.all(registering);
  assert.deepEqual([...allowedWritten].sort(), Object.keys(allowed).sort());
});
