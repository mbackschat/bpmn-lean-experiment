/**
 * What a Run leaves of its publication in its Event History as it continues as new, on the compiled Workflow over the
 * stand-in for Temporal: every batch once, in Activities scheduled with the continuation, whose order and fate only a server
 * shows (`run-record.temporal-test.ts`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { JsonValue } from "../src/port.ts";
import type { PublicationRecord } from "../src/publication.ts";
import { completeTask, instanceId } from "./fixtures/capacity-journey.ts";
import { loops } from "./fixtures/record-loops.ts";
import { TemporalStandIn, inOrder } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createRunProcess } = await load("workflow-host") as typeof import("../src/workflow-host.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { canonicalBytes } = await load("capacity") as typeof import("../src/capacity.ts");
const { recordCapacity } = await load("publication") as typeof import("../src/publication.ts");

function chain(program: JsonValue, record: boolean) {
  const told = { suggests: false };
  const slow = Promise.withResolvers<unknown>();
  const temporal = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, populationPort) },
    activities: { executeEffect: () => slow.promise, keepPublication: async () => undefined },
    scheduler: { ...inOrder, suggests: () => told.suggests },
  });
  temporal.begin("runProcess", { workflowId: "W", args: [{ kind: "start", program, population: null,
    config: { scheduling: "durable", effectStartToCloseMs: 3_600_000, historyEventBudget: null, record },
    start: { kind: "start", commandId: "start", instanceId, variables: [] } }] }, null);
  const quiet = async (): Promise<void> => { await temporal.settle(undefined, { patient: false }); };
  let activation = 0;
  return {
    temporal, told, quiet, slow,
    complete: async (): Promise<string> => {
      activation += 1;
      const commandId = `c-${String(activation)}`;
      let failed: unknown = null;
      void temporal.as("a client", () => temporal.client().workflow.getHandle("W").executeUpdate("command", { args: [completeTask(commandId, "T1", activation)] }))
        .catch((error: unknown) => { failed = error; });
      await quiet();
      assert.equal(failed, null);
      return commandId;
    },
  };
}
const recordsOf = (run: { readonly scheduled: readonly (readonly [string, readonly unknown[]])[] }): PublicationRecord[] =>
  run.scheduled.filter(([name]) => name === "keepPublication").map(([, [record]]) => record as PublicationRecord);

test("a Run keeps every batch once as it continues as new, and nothing without the switch", async () => {
  const program = await loops(1, 3);
  for (const record of [true, false]) {
    const { temporal, told, quiet, complete } = chain(program, record);
    await quiet();
    const sent = ["start", await complete(), await complete()];
    assert.deepEqual(recordsOf(temporal.run("W")!), [], "nothing is kept before the Run closes");
    told.suggests = true;
    sent.push(await complete());
    const [first, second] = temporal.executions.get("W")!;
    assert.equal(first!.status, "CONTINUED_AS_NEW");
    const records = recordsOf(first!);
    assert.deepEqual(records.flatMap(({ execution }) => execution.map(({ commandId }) => commandId)), record ? sent : []);
    assert.deepEqual(records.flatMap(({ occurrences }) => occurrences.map(({ commandId }) => commandId)), record ? sent : []);
    if (record) {
      assert.equal(first!.scheduled.at(-1)![0], "keepPublication");
      assert.equal((second!.args as { readonly cursor: { readonly revision: number } }).cursor.revision, records.at(-1)!.execution.at(-1)!.throughRevision);
    }
  }
});

test("a Run that is held while inputs go on keeps parts before its last completion, which stays within its bound", async () => {
  const { temporal, quiet, slow, complete } = chain(await loops(1, 130, true), true);
  await quiet();
  const sent = ["start"];
  while (sent.length < 61) sent.push(await complete());
  assert.equal(temporal.executions.get("W")!.length, 1, "the effect holds the Run");
  assert.deepEqual(recordsOf(temporal.run("W")!), []);
  slow.resolve({ kind: "success", outputs: [] });
  await quiet();
  const [first] = temporal.executions.get("W")!;
  assert.equal(first!.status, "CONTINUED_AS_NEW");
  const records = recordsOf(first!);
  const bytes = records.map((record) => canonicalBytes(record));
  assert.ok(bytes.reduce((sum, size) => sum + size, 0) > recordCapacity.closingBytes, "more than one completion may hold");
  assert.ok(bytes.every((size) => size < recordCapacity.recordBytes + 1_024));
  assert.equal(temporal.history.filter((label) => label.startsWith("keepPublication")).length > 0, true, "the first part was waited for");
  const kept = records.flatMap(({ execution }) => execution);
  assert.deepEqual(kept.filter(({ commandId }) => commandId.startsWith("c-") || commandId === "start").map(({ commandId }) => commandId), sent);
  kept.reduce((through, { fromRevision, throughRevision }) => { assert.equal(fromRevision, through); return throughRevision; }, 0);
});
