/**
 * The Temporal host target of the differential, run in hosted CI only (it starts an ephemeral Temporal server): every
 * discovered single-instance scenario runs through `@bpmn-lean/temporal-host`'s scenario runner on external
 * scheduling, and its canonical result equals the TypeScript kernel's whole result. The kernel oracle
 * (`kernel-behavior-oracle.integration-test.ts`) establishes that the TypeScript result is also Lean's and that it
 * agrees with every retained CIB Seven result, so this closes the host against both.
 *
 * Population scenarios are not run here: the host serves one process instance per Workflow chain, and cross-instance
 * routing is population-row work (proposal, Temporal hosting preflight). On external scheduling timer firings and effect
 * results are the scenario's own inputs, so the host must never start an effect Activity; one that does is a host
 * defect this test reports.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { readFile } from "node:fs/promises";
import path from "node:path";
import { after, before, test } from "node:test";

import { firstValueDisagreement } from "@bpmn-lean/differential";
import { runScenario as runKernelScenario } from "@bpmn-lean/kernel";
import { ProcessClient } from "@bpmn-lean/temporal-host/client";
import type { JsonValue } from "@bpmn-lean/temporal-host/client";
import { chainHistories, createCachedLocalEnvironment, runScenario } from "@bpmn-lean/temporal-host/testing";
import { createHostWorker } from "@bpmn-lean/temporal-host/worker";

import { projectRoot } from "./pipeline-target-support.ts";
import { firstUncommitted, hostCapacityRestrictions } from "./host-capacity-restrictions.ts";
import { DiscoveredKind, discoverScenarios, scenarioKernelInput } from "./scenario-discovery.ts";
import { startedWork } from "./started-work.ts";

const taskQueue = "bpmn-lean-differential-temporal-host";

/** JSON serialization erases what a wire value cannot carry, as every Temporal payload does. */
const wire = (value: unknown): JsonValue => JSON.parse(JSON.stringify(value)) as JsonValue;

let environment: Awaited<ReturnType<typeof createCachedLocalEnvironment>>;
let worker: Awaited<ReturnType<typeof createHostWorker>>;
let running: Promise<void>;
let client: ProcessClient;
/** The effect Activities the chains of the compared scenarios scheduled, by scenario. */
const startedEffects: string[] = [];

before(async () => {
  environment = await createCachedLocalEnvironment({
    identity: "bpmn-lean-differential-temporal-host",
    downloadDirectory: path.join(projectRoot, ".cache/temporal-cli/"),
  });
  worker = await createHostWorker({
    connection: environment.nativeConnection,
    taskQueue,
    scriptTimeoutMs: 1_000,
    effects: [],
  });
  running = worker.run();
  client = new ProcessClient(environment.client, taskQueue);
});

after(async () => {
  worker.shutdown();
  await running;
  await environment.teardown();
});

/**
 * One test per scenario, so the runner's per-test deadline bounds one scenario rather than the whole corpus: the corpus
 * ran in 142 s at 51131ee87 (Verify 43413430103) and crossed the 180 s deadline as one test at d8cffcfcb (Verify
 * 43419579034) with no scenario added. The job's own time limit bounds the lane.
 */
let compared = 0;
const restricted = new Set<string>();
const scenarios = await discoverScenarios();

for (const scenario of scenarios) {
  if (scenario.kind !== DiscoveredKind.Scenario) continue;
  test(`the Temporal host returns the kernel's result on ${scenario.relativePath}`, async () => {
    const input = await scenarioKernelInput(scenario.relativePath, scenario.document.bpmn, scenario.document.profile);
    // A source the reader refuses is rejected at deployment and never reaches a Workflow; the oracle owns its result.
    if (input.kind === "refused") return;
    const program = wire(input.program);
    const document = wire(JSON.parse(await readFile(path.join(projectRoot, scenario.relativePath), "utf8")));
    const workflowIdPrefix = `differential-${scenario.document.id}-${randomUUID()}`;
    const hosted = await runScenario(program, document, { client, workflowIdPrefix });
    const restriction = hostCapacityRestrictions.get(scenario.relativePath);
    if (restriction !== undefined) {
      assert.deepEqual(firstUncommitted(hosted), { ...restriction, outcome: "rejected" });
      restricted.add(scenario.relativePath);
      return;
    }
    assert.equal(firstValueDisagreement(wire(runKernelScenario(program, document)), wire(hosted), "result"), null);
    // The runner numbers the chain of each start it sends; one refused before any Workflow began has none.
    const starts = (document as Readonly<{ stimuli: ReadonlyArray<Readonly<{ kind: string }>> }>).stimuli.filter(({ kind }) => kind === "start").length;
    for (let start = 1; start <= starts; start += 1) {
      const id = `${workflowIdPrefix}-${String(start)}`;
      if (await client.describe(id) === null) continue;
      startedEffects.push(...(await chainHistories(environment.client, id)).flatMap(startedWork).map((name) => `${scenario.relativePath}: ${name}`));
    }
    compared += 1;
  });
}

test("the corpus run compared scenarios, met every declared restriction and started no effect Activity", (t) => {
  t.diagnostic(`scenarios ${String(compared)}, restricted ${String(restricted.size)}, effect Activities ${String(startedEffects.length)}`);
  assert.ok(compared > 0, "discovery found no single-instance scenario");
  assert.deepEqual([...hostCapacityRestrictions.keys()].filter((scenario) => !restricted.has(scenario)), [],
    "every declared restriction names a discovered scenario");
  assert.deepEqual(startedEffects, []);
});
