/**
 * K3's standing schedule sweep (KD3): every admitted `orderInvariant` scenario runs under the kernel's own order and
 * under `choose` schedules (always the first enabled unit, always the last, and seeded picks), and each run agrees with
 * the kernel's order up to its journal's transition order (`scheduleDisagreement`). A unit a schedule may pick is one
 * `enabledUnits` lists; a schedule that refutes a scenario is a K3 finding, refused at admission or fixed in the kernel,
 * never absorbed into the kernel's order. The test also fails when no run made a choice, which a sweep that offers one
 * unit at a time would pass vacuously.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { runHostView } from "@bpmn-lean/kernel";
import { runHostViewScheduled, ScheduleTag, type Schedule } from "@bpmn-lean/kernel/testing";
import { withScriptResults } from "@bpmn-lean/temporal-host/testing";

import { scriptTimeoutMs } from "./pipeline-target-support.ts";
import { scheduleDisagreement, seededPick } from "./schedule-agreement.ts";
import { DiscoveredKind, discoverScenarios, scenarioKernelInput } from "./scenario-discovery.ts";

type HostViewRun = Parameters<typeof scheduleDisagreement>[0];
const wire = (value: unknown): unknown => JSON.parse(JSON.stringify(value));

test("every orderInvariant scenario commits the same state under every schedule the closure admits", async () => {
  let choices = 0;
  const counting = (pick: (options: number, round: number) => number): Schedule => ({
    tag: ScheduleTag.Choose,
    pick: (options, round) => { if (options > 1) choices += 1; return pick(options, round); },
  });
  const disagreements: string[] = [];
  let swept = 0;
  for (const scenario of await discoverScenarios()) {
    if (scenario.kind !== DiscoveredKind.Scenario) continue;
    const input = await scenarioKernelInput(scenario.relativePath, scenario.document.bpmn, scenario.document.profile);
    if (input.kind === "refused") continue;
    const options = (input.program as { options?: { branchSchedule?: unknown } }).options;
    if (options?.branchSchedule !== "orderInvariant") continue;
    swept += 1;
    const document = withScriptResults(wire(input.program) as never, wire(scenario.document) as never, { timeoutMs: scriptTimeoutMs });
    const base = wire(runHostView(input.program, document)) as HostViewRun;
    const schedules: ReadonlyArray<readonly [string, Schedule]> = [
      ["first", counting(() => 0)],
      ["last", counting((count) => count - 1)],
      ...[1, 2, 3].map((seed) => [`seed ${String(seed)}`, counting(seededPick(seed))] as const),
    ];
    for (const [name, schedule] of schedules) {
      const variant = wire(runHostViewScheduled(input.program, document, schedule)) as HostViewRun;
      const where = scheduleDisagreement(base, variant);
      if (where !== null) disagreements.push(`${scenario.relativePath} under ${name}: ${where}`);
    }
  }
  assert.ok(swept > 0, "discovery found no orderInvariant scenario");
  assert.ok(choices > 0, "no schedule had a choice to make");
  assert.deepEqual(disagreements, []);
});

// Lean's `pick` returns a `Nat`, so a TypeScript pick outside it is a harness defect the kernel must not absorb by falling
// back to its own order.
test("a closure schedule that picks no natural number fails instead of falling back to the kernel's order", async () => {
  for (const scenario of await discoverScenarios()) {
    if (scenario.kind !== DiscoveredKind.Scenario) continue;
    const input = await scenarioKernelInput(scenario.relativePath, scenario.document.bpmn, scenario.document.profile);
    if (input.kind === "refused") continue;
    if ((input.program as { options?: { branchSchedule?: unknown } }).options?.branchSchedule !== "orderInvariant") continue;
    const document = withScriptResults(wire(input.program) as never, wire(scenario.document) as never, { timeoutMs: scriptTimeoutMs });
    for (const picked of [-1, 0.5, Number.NaN]) {
      assert.throws(() => runHostViewScheduled(input.program, document, { tag: ScheduleTag.Choose, pick: () => picked }), RangeError);
    }
    return;
  }
  assert.fail("discovery found no orderInvariant scenario");
});
