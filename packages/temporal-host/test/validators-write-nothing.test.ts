/**
 * What the comparison around each validator and Query handler finds (`fixtures/written-by.ts`), which the stand-in for Temporal makes
 * in every test that uses it, and that each write it lets pass still happens.
 */
import assert from "node:assert/strict";
import { test, type TestContext } from "node:test";

import { chainOf, hosted } from "./fixtures/hosted-population.ts";
import { allowed, allowedWritten, writesNothing, writtenBy } from "./fixtures/written-by.ts";
import { handlers } from "./fixtures/writing-handlers.ts";
import { TemporalStandIn, condition, setHandler } from "./temporal-stand-in.ts";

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
  ["joins", ["handlers.early.chains"]],
  ["fills", ["handlers.rooms.0"]],
] as const) {
  test(`of a handler that ${name} the comparison tells ${written.length === 0 ? "nothing" : written.join(" and ")}`, () => {
    const handler: () => unknown = handlers()[name];
    assert.deepEqual(writtenBy(handler, handler).written, written);
  });
}

/** Runs `act` and tells what was raised beside it, which would fail the test and by the exit code the process, both of which it prevents. */
async function raisedBy({ mock }: TestContext, act: () => unknown): Promise<readonly string[]> {
  const raised: string[] = [];
  const later = globalThis.queueMicrotask;
  const mocked = mock.method(globalThis, "queueMicrotask", (callback: () => void) => {
    later(() => {
      try {
        callback();
      } catch (error) {
        raised.push((error as Error).message);
      }
    });
  });
  const code = process.exitCode;
  process.exitCode = undefined;
  try {
    await act();
    await new Promise(setImmediate);
    assert.equal(process.exitCode, raised.length > 0 ? 1 : undefined);
  } finally {
    process.exitCode = code;
    mocked.mock.restore();
  }
  return raised;
}

test("a handler that writes fails the test and the process, and is answered as without the comparison", async (context) => {
  const { counts, refuses, reads } = handlers();
  const raised = await raisedBy(context, () => {
    assert.equal(writesNothing("the Query one", counts, () => (counts(), "answered")), "answered");
    assert.throws(() => writesNothing("the validator of one", refuses, refuses), /^Error: refused$/u);
  });
  assert.deepEqual(raised, ["the Query one", "the validator of one"].map((name) => `${name} wrote handlers.count, which a rebuild of the Run would not have (written-by.ts)`));
  assert.deepEqual(await raisedBy(context, () => writesNothing("the Query two", reads, reads)), []);
});

test("a comparison that fails is told as such, and the handler is answered as without it", async (context) => {
  const { breaks, refuses } = handlers();
  const raised = await raisedBy(context, () => {
    // The first breaks what the look after it reads, so for the second the look before it fails.
    assert.equal(writesNothing("the Query three", breaks, () => (breaks(), "answered")), "answered");
    assert.throws(() => writesNothing("the validator of three", refuses, refuses), /^Error: refused$/u);
  });
  assert.deepEqual(raised.map((message) => message.split("\n")[0]), ["the Query three", "the validator of three"]
    .map((name) => `what ${name} writes could not be compared (written-by.ts): Error: no value`));
});

test("the stand-in for Temporal compares around each Query handler and validator, and takes a failed comparison for no refusal", async (context) => {
  const { counts, breaks } = handlers();
  const temporal = new TemporalStandIn({ activities: {}, workflows: { asked: async () => {
    setHandler({ name: "counts" } as never, counts);
    setHandler({ name: "step" } as never, async () => "taken", { validator: breaks });
    await condition(() => false);
  } } as unknown as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"] });
  temporal.begin("asked", { workflowId: "W", args: [] }, null);
  await temporal.settle();
  let answer: unknown = null;
  const raised = await raisedBy(context, async () => {
    temporal.peek("W", "counts");
    void temporal.as("a client", () => temporal.client().workflow.getHandle("W").executeUpdate("step", { updateId: "step", args: [] }))
      .then((value) => { answer = value; }, (error: unknown) => { answer = error; });
    await temporal.settle(() => answer !== null);
  });
  assert.equal(answer, "taken");
  assert.deepEqual(raised.map((message) => message.split(/ \(|, which/u)[0]), ["the Query counts wrote handlers.count", "what the validator of step writes could not be compared"]);
});

test("a Query that a Run answered is compared again once a Workflow Task changed what it does", async (context) => {
  const { turns, "counts once turned": late } = handlers();
  const temporal = new TemporalStandIn({ activities: {}, workflows: { asked: async () => {
    setHandler({ name: "late" } as never, late);
    setHandler({ name: "turn" } as never, async () => { turns(); });
    await condition(() => false);
  } } as unknown as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"] });
  temporal.begin("asked", { workflowId: "W", args: [] }, null);
  await temporal.settle();
  const asks = (): unknown => temporal.peek("W", "late");
  assert.deepEqual(await raisedBy(context, asks), []);
  void temporal.as("a client", () => temporal.client().workflow.getHandle("W").executeUpdate("turn", { updateId: "turn", args: [] }));
  await temporal.settle();
  assert.deepEqual((await raisedBy(context, asks)).map((message) => message.split(", which")[0]), ["the Query late wrote handlers.count"]);
});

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
