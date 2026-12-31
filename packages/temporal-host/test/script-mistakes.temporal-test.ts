/**
 * Scripts with a mistake on the pinned server and one real Worker: another instance goes on beside each, the Worker keeps
 * running, and stopping it ends a Script under way. What ends a Script, and what each end means, is `script-processes.test.ts`'s.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";

import { ProcessClient, ResultKind, Scheduling } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { createHostWorker } from "@bpmn-lean/temporal-host/worker";

import type { JsonValue } from "../src/port.ts";
import { completeTask, instanceId } from "./fixtures/capacity-journey.ts";
import { until } from "./fixtures/live-instance.ts";
import { flows, model, user } from "./fixtures/service-tasks.ts";

const { stoppingScriptMs } = await import(new URL("../dist/script-activity.js", import.meta.url).href) as typeof import("../src/script-activity.ts");

const deadlineMs = 25_000;
const bounded = { timeout: 80_000 };
let environment: TestWorkflowEnvironment;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "script-mistakes",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

const scripted = (source: string): Promise<JsonValue> => model(`<bpmn:scriptTask id="S" scriptFormat="javascript"><bpmn:script><![CDATA[${source}]]></bpmn:script></bpmn:scriptTask>`,
  flows(["Start", "S"], ["S", "End"]));
const asking = (): Promise<JsonValue> => model(user("U"), user("V"), flows(["Start", "U"], ["U", "V"], ["V", "End"]));

/** One Worker whose Scripts may take `scriptTimeoutMs`, and its instances. */
async function serving(scriptTimeoutMs: number) {
  const queue = `script-mistakes-${randomUUID()}`;
  const worker = await createHostWorker({ connection: environment.nativeConnection, taskQueue: queue, scriptTimeoutMs, effects: [], identity: queue });
  const over = worker.run();
  const client = new ProcessClient(environment.client, queue);
  const start = async (program: JsonValue): Promise<string> => {
    const id = `${queue}-${randomUUID()}`;
    const { outcome } = await client.start({ workflowId: id, program, config: { scheduling: Scheduling.Durable, historyEventBudget: null },
      start: { kind: "start", commandId: "start", instanceId, variables: [] } });
    assert.equal(outcome, "committed");
    return id;
  };
  const opens = async (id: string): Promise<readonly string[]> => (await client.hostView(id)).view?.openWaits.map((wait) => wait.id.elementId) ?? [];
  /** The incident of the Script `S`, once it has one. */
  const incident = async (id: string): Promise<unknown> => {
    for (const until = Date.now() + deadlineMs; ;) {
      const { view } = await client.hostView(id);
      const found = view?.openWaits.find((wait) => wait.id.elementId === "S")?.incident;
      if (found !== undefined) return found;
      assert.ok(Date.now() < until, `no incident: ${JSON.stringify(view)}`);
      await new Promise((resolve) => setTimeout(resolve, 50));
    }
  };
  return {
    worker, client, start, opens, incident,
    stop: async (): Promise<void> => { if (worker.getState() === "RUNNING") worker.shutdown(); await over; },
  };
}

test("a Script with a mistake leaves its Worker running and another instance going on", bounded, async () => {
  const run = await serving(1_000);
  try {
    const beside = await run.start(await asking());
    for (const [source, ends] of [
      ["Promise.reject(new Error('nobody handles this')); 1", true],
      ["(async function () { return missing; })(); 1", true],
      ["const kept = []; for (;;) kept.push(kept.length + 0.5);", false],
    ] as const) {
      const id = await run.start(await scripted(source));
      if (ends) assert.equal((await run.client.result(id)).kind, ResultKind.Ended, source);
      else assert.deepEqual(await run.incident(id), { generation: 1, cancellable: true });
      assert.equal(run.worker.getState(), "RUNNING", source);
    }
    assert.equal((await run.client.command(beside, completeTask("complete-U", "U", 1))).outcome, "committed");
    assert.deepEqual(await run.opens(beside), ["V"]);
  } finally {
    await run.stop();
  }
});

test("a Script that takes long holds up no other instance, and a Worker told to stop ends it and stops", bounded, async () => {
  const run = await serving(50_000);
  try {
    const long = await run.start(await scripted("for (;;);"));
    const beside = await run.start(await asking());
    assert.equal((await run.client.command(beside, completeTask("complete-U", "U", 1))).outcome, "committed");
    assert.deepEqual([await run.opens(long), await run.opens(beside)], [["S"], ["V"]]);
  } finally {
    const begun = performance.now();
    await run.stop();
    const tookMs = performance.now() - begun;
    assert.ok(tookMs < stoppingScriptMs + 15_000, `stopping took ${String(Math.round(tookMs))} ms`);
  }
});

test("beside more text than one request takes, a Script that writes out what it reads runs, and one that does not is held and told so", bounded, async () => {
  const run = await serving(1_000);
  const script = (id: string, source: string): string => `<bpmn:scriptTask id="${id}" scriptFormat="javascript" camunda:resultVariable="result"><bpmn:script><![CDATA[${source}]]></bpmn:script></bpmn:scriptTask>`;
  const texts = (from: number, to: number): JsonValue[] => Array.from({ length: to - from }, (_, index) =>
    ({ name: `t${String(from + index)}`, value: { kind: "string", value: "x".repeat(8_000) } }));
  const reached = async (source: string): Promise<string> => {
    const id = `script-variables-${randomUUID()}`;
    const program = await model(user("U"), script("S", source), script("Checks", "if (result !== 12) throw new Error('another result'); result"), user("V"),
      flows(["Start", "U"], ["U", "S"], ["S", "Checks"], ["Checks", "V"], ["V", "End"]));
    const variables = [{ name: "price", value: { kind: "integer", value: 6 } }, ...texts(1, 6)];
    assert.equal((await run.client.start({ workflowId: id, program, config: { scheduling: Scheduling.Durable, historyEventBudget: null },
      start: { kind: "start", commandId: "start", instanceId, variables } })).outcome, "committed");
    assert.equal((await run.client.command(id, completeTask("complete-U", "U", 1, texts(6, 10)))).outcome, "committed", source);
    return id;
  };
  try {
    const named = await reached("price * 2");
    await until("the User Task after both Scripts", () => run.opens(named), (open) => open.includes("V"));
    const unnamed = await reached("Object.prototype.__defineGetter__('g', Object.prototype.valueOf); g['t' + '1'].length");
    const { holds } = await until("the step held", () => run.client.hostView(unnamed), (view) => view.holds.length > 0);
    assert.deepEqual(holds.map(({ reason, received, occurrence, script: isScript }) => [reason, received, occurrence.elementId, isScript]),
      [["scriptVariableUnnamed", "none", "S", true]]);
    assert.equal(run.worker.getState(), "RUNNING");
  } finally {
    await run.stop();
  }
});
