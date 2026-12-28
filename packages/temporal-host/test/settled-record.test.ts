/**
 * The Signals of one commit act once, also when the ingress that performed them has forgotten it and their chain is closed.
 * An open chain remembers that they are settled; for a closed one a record of its own does (`runSettledRecord`). The
 * ingress forgets once its ledger is full, which has room for one entry here, and the offer comes again as a request that
 * was long on its way.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { WorkflowExecutionAlreadyStartedError, WorkflowNotFoundError, type Client } from "@temporalio/client";
import { MockActivityEnvironment } from "@temporalio/testing";

import type { EmitRequest, HeldIntents } from "../src/population-contract.ts";
import { chainOf, hosted, reached, waitsAt } from "./fixtures/hosted-population.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { populationIngressWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");
const { createPopulationActivities } = await load("population-activities") as typeof import("../src/population-activities.ts");
const { populationCapacity } = await load("population") as { populationCapacity: { ledger: number } };
const { populationEmitUpdate } = await load("protocol") as typeof import("../src/protocol.ts");
const ingressId = populationIngressWorkflowId("P");

type World = Awaited<ReturnType<typeof hosted>>;

/** The hand-off of the Signal `R` threw, as its chain offered it. */
const offered = ({ temporal }: World) => {
  const [, [request]] = temporal.run(chainOf("R"))!.scheduled.find(([name]) => name === "offerEmit") ?? assert.fail("R offered its Signals");
  return (request as EmitRequest).reference;
};

/** `R` throws a Signal and its chain is closed before the ingress read it; `broken`, no Worker can replay that chain. */
async function closedOwing(world: World, broken: boolean): Promise<void> {
  const { temporal, deliver, answer, holds } = world;
  const query = `pendingIntents? ${chainOf("R")}`;
  holds(({ label }) => label === query);
  assert.equal((await answer(deliver("R", "First", "N"))).outcome, "committed");
  assert.ok(await temporal.settle(() => temporal.waits(query)), "the ingress reads R's Signals");
  if (broken) temporal.breaks(chainOf("R"));
  temporal.terminate(chainOf("R"));
  holds(() => false);
}

for (const broken of [false, true]) {
  test(`the Signals of a closed chain ${broken ? "no Worker can replay " : ""}reach nobody a second time once the ingress forgot them`, async (context) => {
    const { ledger } = populationCapacity;
    context.after(() => { populationCapacity.ledger = ledger; });
    populationCapacity.ledger = 1;
    const world = await hosted();
    const { temporal, start, publish, answer } = world;
    const nobody = async (commandId: string) => assert.deepEqual(reached(await answer(publish(commandId, "nobody"))), ["noMatch", undefined, undefined]);
    await closedOwing(world, broken);
    await nobody("performed");
    assert.ok(waitsAt(temporal, "L", "Last"), "its Signal arrived");
    await start("L2", "L");
    void temporal.as("a late request", () => temporal.client().workflow.getHandle(ingressId)
      .executeUpdate(populationEmitUpdate, { args: [{ reference: offered(world), behind: null }], updateId: "late" }));
    await temporal.settle();
    assert.ok(waitsAt(temporal, "L2", "Heard"), "no Signal arrived");
    assert.deepEqual(reached(await answer(publish("later", "Z"))), ["committed", "L", undefined], "the ingress goes on");
  });
}

test("the record of a settlement says nothing of the next life of the same identity, whose revisions start anew", async () => {
  const world = await hosted();
  const { temporal, start, publish, deliver, answer } = world;
  const { readPopulationIntents } = createPopulationActivities();
  const read = async () => {
    const { workflowId, revision } = offered(world);
    let held: HeldIntents | null | undefined;
    void temporal.as("a reader", () => new MockActivityEnvironment({ taskQueue: "q" }, { client: temporal.client() })
      .run(readPopulationIntents, { workflowId, revision })).then((found) => { held = found; });
    await temporal.settle(() => held !== undefined);
    return held;
  };
  await closedOwing(world, false);
  await answer(publish("performed", "nobody"));
  const first = offered(world);
  assert.equal(await read(), null, "settled");
  // Temporal removes the chain at the end of the retention period.
  temporal.executions.delete(chainOf("R"));
  await start("R", "R");
  // The ingress still knows the first life's hand-off by the same name and takes the offer for a repeat.
  assert.equal((await answer(deliver("R", "First", "N"))).outcome, "committed");
  temporal.terminate(chainOf("R"));
  assert.deepEqual([offered(world).workflowId, offered(world).revision], [first.workflowId, first.revision]);
  assert.equal((await read())?.intents.length, 1, "owed");
});

/** What a settlement does that its chain takes no more: the records it starts, by what Temporal then tells of the chain. */
async function settled(chain: "TERMINATED" | "RUNNING" | "removed", startsRecord: () => Promise<unknown>) {
  const records: unknown[] = [];
  const gone = new WorkflowNotFoundError("workflow execution already completed", "chain", undefined);
  const client = { withAbortSignal: <R>(_signal: AbortSignal, call: () => Promise<R>): Promise<R> => call(), workflow: {
    getHandle: () => ({
      executeUpdate: () => Promise.reject(gone),
      describe: () => chain === "removed" ? Promise.reject(gone)
        : Promise.resolve({ runId: "last", status: { name: chain, code: chain === "RUNNING" ? 1 : 5 }, raw: { workflowExecutionInfo: { firstRunId: "first" } } }),
    }),
    start: (type: string, { taskQueue, workflowIdReusePolicy, args }: Readonly<Record<string, unknown>>) => {
      records.push([type, taskQueue, workflowIdReusePolicy, args]);
      return startsRecord();
    },
  } } as unknown as Client;
  await new MockActivityEnvironment({ taskQueue: "q" }, { client }).run(createPopulationActivities().settlePopulationEmit, { workflowId: "chain", revision: 3 });
  return records;
}

test("a settlement leaves one record for a closed chain, none for one Temporal removed, and is made again for one that runs after all", async () => {
  const record = [["runSettledRecord", "q", "REJECT_DUPLICATE", [{ workflowId: "chain", revision: 3, firstRunId: "first" }]]];
  assert.deepEqual(await settled("TERMINATED", async () => ({})), record);
  assert.deepEqual(await settled("TERMINATED", () => Promise.reject(new WorkflowExecutionAlreadyStartedError("started", "record", "runSettledRecord"))), record);
  assert.deepEqual(await settled("removed", () => assert.fail("nobody can read its Signals again")), []);
  await assert.rejects(settled("RUNNING", () => assert.fail("the chain takes the word itself")), WorkflowNotFoundError);
  const lost = new Error("the connection is lost");
  await assert.rejects(settled("TERMINATED", () => Promise.reject(lost)), lost);
});

/** What `readPopulationIntents` answers and asks, by what Temporal tells of the chain once its Query is answered. */
async function readOwed(described: "TERMINATED" | "RUNNING" | "removed", record: boolean) {
  const asked: string[] = [];
  const gone = (workflowId: string) => Promise.reject(new WorkflowNotFoundError("workflow not found", workflowId, undefined));
  const held = { instanceId: "R", intents: [{}] };
  const client = { withAbortSignal: <R>(_signal: AbortSignal, call: () => Promise<R>): Promise<R> => call(), workflow: {
    getHandle: (workflowId: string) => {
      const chain = workflowId === "chain";
      return {
        query: async () => { asked.push("Signals"); return { text: JSON.stringify(held), next: null }; },
        describe: () => {
          asked.push(chain ? "chain" : "record");
          return chain && described === "removed" || !chain && !record ? gone(workflowId)
            : Promise.resolve({ runId: "last", status: { name: described, code: described === "RUNNING" ? 1 : 5 }, raw: { workflowExecutionInfo: { firstRunId: "first" } } });
        },
      };
    },
  } } as unknown as Client;
  const answer = await new MockActivityEnvironment({ taskQueue: "q" }, { client }).run(createPopulationActivities().readPopulationIntents, { workflowId: "chain", revision: 3 });
  return [answer === null ? "nothing" : answer.intents.length, asked];
}

// Asked before, a chain that closed and was settled between the two questions would still tell its Signals.
test("whether a chain closed is asked after its Signals, and one Temporal removed since still owes those it told", async () => {
  assert.deepEqual(await readOwed("RUNNING", false), [1, ["Signals", "chain"]]);
  assert.deepEqual(await readOwed("TERMINATED", false), [1, ["Signals", "chain", "record"]]);
  assert.deepEqual(await readOwed("TERMINATED", true), ["nothing", ["Signals", "chain", "record"]]);
  assert.deepEqual(await readOwed("removed", false), [1, ["Signals", "chain"]]);
});
