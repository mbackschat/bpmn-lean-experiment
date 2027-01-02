/**
 * PC-TX-02 on `scenarios/open-rows/transaction-cancel-mixed/order.bpmn`: `UserTask_Unpack` completes before the Refund and `UserTask_UndoPick`
 * begin, since `SubProcess_Pack` reads `picked`, which the delegate of `ServiceTask_Charge` and the submission of `UserTask_Pick` may
 * write. The retained schedules address one of the two earlier, as CIB opens every handler at once, so in the kernel none of them runs the
 * cancellation to its end. These do.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import path from "node:path";
import { test } from "node:test";

import { runScenario } from "../../kernel/test/lean-paired.ts";

import { projectRoot } from "./pipeline-target-support.ts";
import { scenarioKernelInput } from "./scenario-discovery.ts";
import type { ScenarioDocument } from "./scenario-discovery.ts";

const directory = "scenarios/open-rows/transaction-cancel-mixed";
const occurrence = (elementId: string) => ({ processInstanceId: "Instance_1", elementId, activation: 1 });
const complete = (elementId: string) => ({ kind: "command", occurrence: occurrence(elementId), action: { kind: "completeUserTask", values: [] } });
const refund = (outcome: unknown) => ({ kind: "effectResult", occurrence: occurrence("ServiceTask_Refund"), outcome });
const succeeds = refund({ kind: "success", outputs: [] });
const fails = refund({ kind: "technicalFailure" });
const retried = { kind: "command", occurrence: occurrence("ServiceTask_Refund"), action: { kind: "retryIncident", generation: 1 } };

/** Each input after `UserTask_Decide` starts the cancellation, with the handlers and tasks open once it has committed. */
const unpacked = [complete("UserTask_Unpack"), ["ServiceTask_Refund", "UserTask_UndoPick"]] as const;
const schedules: ReadonlyArray<Readonly<{ name: string; steps: ReadonlyArray<readonly [unknown, readonly string[]]> }>> = [
  { name: "the Refund before the User Task", steps: [unpacked, [succeeds, ["UserTask_UndoPick"]], [complete("UserTask_UndoPick"), ["UserTask_Cancelled"]], [complete("UserTask_Cancelled"), []]] },
  { name: "the User Task before the Refund", steps: [unpacked, [complete("UserTask_UndoPick"), ["ServiceTask_Refund"]], [succeeds, ["UserTask_Cancelled"]], [complete("UserTask_Cancelled"), []]] },
  { name: "a Refund whose Error the Transaction's boundary Event catches",
    steps: [unpacked, [refund({ kind: "businessFailure", code: "ORDER_FAULT", outputs: [] }), ["UserTask_Fault"]], [complete("UserTask_Fault"), []]] },
  { name: "a Refund retried after its incident", steps: [unpacked, [fails, ["ServiceTask_Refund", "UserTask_UndoPick"]], [fails, ["ServiceTask_Refund", "UserTask_UndoPick"]],
    [fails, ["ServiceTask_Refund", "UserTask_UndoPick"]], [retried, ["ServiceTask_Refund", "UserTask_UndoPick"]], [succeeds, ["UserTask_UndoPick"]],
    [complete("UserTask_UndoPick"), ["UserTask_Cancelled"]], [complete("UserTask_Cancelled"), []]] },
];

for (const { name, steps } of schedules) {
  test(`a Cancel over mixed work compensates the last reader first: ${name}`, async () => {
    const relativePath = `${directory}/subjects-user-first.scenario.json`;
    const retained = JSON.parse(await readFile(path.join(projectRoot, relativePath), "utf8")) as ScenarioDocument;
    const input = await scenarioKernelInput(relativePath, retained.bpmn, retained.profile);
    assert.ok(input.kind === "program");
    const stimuli = [...retained.stimuli.slice(0, 5), ...steps.map(([step], index) => ({ ...(step as object), commandId: `t${String(index)}` }))];
    const result = JSON.parse(JSON.stringify(runScenario(input.program, { ...retained, stimuli }))) as
      Readonly<{ outcome: unknown; trace: ReadonlyArray<Readonly<{ kind: string; outcome?: string; openWaits?: ReadonlyArray<Readonly<{ id: { elementId: string } }>> }>> }>;
    const states = result.trace.filter(({ kind }) => kind === "state").slice(-steps.length - 1);
    assert.deepEqual(result.trace.filter(({ kind }) => kind === "command").map(({ outcome }) => outcome), stimuli.map(() => "committed"));
    assert.deepEqual(states.map(({ openWaits }) => (openWaits ?? []).map(({ id }) => id.elementId).sort()), [["UserTask_Unpack"], ...steps.map(([, open]) => open)]);
  });
}
