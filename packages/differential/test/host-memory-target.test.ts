/**
 * The host's in-process chain path against the kernel runner, without a server: every discovered single-instance
 * scenario runs through the scenario runner over the memory host, which applies each input through the same kernel
 * binding and `applyInput` the process Workflow uses, and its canonical result equals the TypeScript kernel's whole
 * result. Any decision the runner makes on a single-instance input that the host's chain does not share, such as a
 * Timer start's on-time refusal, shows here before the hosted target (`temporal-host-target.temporal-test.ts`) runs.
 * The memory host evaluates no Script, so both take a Script Task's recorded result as an input (`withScriptResults`).
 *
 * After every input, and once more two days later, it also looks whether a chain whose mark stands is told as before: the platform
 * asks an instance again only when its mark moved, so a fact that changes without a step would grow old there unseen.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { readFile } from "node:fs/promises";
import path from "node:path";
import { test } from "node:test";

import { firstValueDisagreement } from "@bpmn-lean/differential";
import type { ValueDisagreement } from "@bpmn-lean/differential";
import { runScenario as runKernelScenario } from "../../kernel/test/lean-paired.ts";
import { Scheduling, type JsonValue } from "@bpmn-lean/temporal-host/host";
import { createMemoryProcessHost } from "@bpmn-lean/temporal-host/memory-host";
import { runScenario, withScriptResults } from "@bpmn-lean/temporal-host/testing";

import { firstUncommitted, hostCapacityRestrictions } from "./host-capacity-restrictions.ts";
import { projectRoot, scriptTimeoutMs } from "./pipeline-target-support.ts";
import { UnmovedMarks } from "../../temporal-host/test/fixtures/unmoved-marks.ts";
import { DiscoveredKind, discoverScenarios, scenarioKernelInput } from "./scenario-discovery.ts";

const twoDaysMs = 2 * 86_400_000;
const wire = (value: unknown): JsonValue => JSON.parse(JSON.stringify(value)) as JsonValue;

test("the memory host returns the kernel's result on every discovered single-instance scenario", async () => {
  let nowMs = Date.UTC(2026, 11, 31);
  const host = createMemoryProcessHost({ taskQueue: "memory-target", now: () => nowMs });
  const marks = new UnmovedMarks(host);
  const looked = async <Answer>(workflowId: string, call: () => Promise<Answer>): Promise<Answer> => {
    const answer = await call();
    await marks.look(workflowId);
    nowMs += twoDaysMs;
    await marks.look(workflowId);
    return answer;
  };
  const sent = (route: "command" | "deliver" | "timerFire" | "effectResult"): typeof host.command =>
    (workflowId, ...input) => looked(workflowId, () => host[route](workflowId, ...input));
  const client = {
    start: (request: Parameters<typeof host.start>[0]) => looked(request.workflowId, () => host.start(request)),
    command: sent("command"),
    deliver: sent("deliver"),
    timerFire: sent("timerFire"),
    effectResult: sent("effectResult"),
    observation: host.observation.bind(host),
    state: host.state.bind(host),
  };
  const disagreements: Array<Readonly<{ scenario: string } & ValueDisagreement>> = [];
  let compared = 0;
  let restricted = 0;
  for (const scenario of await discoverScenarios()) {
    if (scenario.kind !== DiscoveredKind.Scenario) continue;
    const input = await scenarioKernelInput(scenario.relativePath, scenario.document.bpmn, scenario.document.profile);
    if (input.kind === "refused") continue;
    const program = wire(input.program);
    const document = withScriptResults(program, wire(JSON.parse(await readFile(path.join(projectRoot, scenario.relativePath), "utf8"))),
      { timeoutMs: scriptTimeoutMs });
    const hosted = await runScenario(program, document, { client, workflowIdPrefix: `memory-${randomUUID()}` });
    const restriction = hostCapacityRestrictions.get(scenario.relativePath);
    if (restriction !== undefined) {
      assert.deepEqual(firstUncommitted(hosted), { ...restriction, outcome: "rejected" }, scenario.relativePath);
      restricted += 1;
      continue;
    }
    const difference = firstValueDisagreement(wire(runKernelScenario(program, document)), wire(hosted), "result");
    if (difference !== null) disagreements.push({ scenario: scenario.relativePath, ...difference });
    compared += 1;
  }
  assert.ok(compared > 0, "discovery found no single-instance scenario");
  assert.equal(restricted, hostCapacityRestrictions.size, "every declared restriction names a discovered scenario");
  assert.deepEqual(disagreements, []);
  assert.ok(marks.looks.moved > compared && marks.looks.unmoved > compared, "marks that moved and marks that stood were both seen");
});

// The scenario runner starts no Activity, so the bound on a Script's request is not met above. An instance that a person
// starts has its Scripts evaluated by the host, and there the same inputs meet it.
test("beside nine long texts the host's own scheduling runs a Script that names one of them and refuses the step to one that names all", async () => {
  for (const [name, answer] of [["one", ["committed", null]], ["all", ["rejected", "host.capacity.scriptRequest"]]] as const) {
    const relativePath = `scenarios/open-rows/script-task-javascript/long-texts-${name}-named.scenario.json`;
    const scenario = JSON.parse(await readFile(path.join(projectRoot, relativePath), "utf8")) as { bpmn: never; profile: string; stimuli: JsonValue[] };
    const input = await scenarioKernelInput(relativePath, scenario.bpmn, scenario.profile);
    assert.ok(input.kind !== "refused");
    const host = createMemoryProcessHost({ taskQueue: "memory-target", now: () => 0 });
    const [start, complete] = scenario.stimuli as [JsonValue, JsonValue];
    const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
    assert.equal((await host.start({ workflowId: name, program: wire(input.program), config, start })).outcome, "committed");
    const { outcome, code } = await host.command(name, complete);
    assert.deepEqual([outcome, code], answer, name);
  }
});
