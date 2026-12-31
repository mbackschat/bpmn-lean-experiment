/**
 * The derived instance identities the CIB runner maps CIB's instances to
 * (docs/CIB-OBSERVATION-POLICY.md#population-evidence) are the kernel's, byte for byte: each literal here is also
 * pinned by the runner's `PopulationContractTest`, so a change on either side fails one of them.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { fixture } from "../../kernel/test/lean-paired.ts";

test("the kernel names a cascade-started instance as the CIB runner does, multi-byte identifiers and names past 255 bytes included", () => {
  /** The kernel's identity of an instance `startEvent` starts for `commandId` in `deploymentId`, thrown by `emitter`. */
  const cascadeInstanceId = (commandId: string, deploymentId: number, startEvent: string, emitter: object): unknown =>
    fixture("instanceId", [], { commandId, deploymentId, startEvent, emitter });
  assert.equal(
    cascadeInstanceId("publish-ä", 2, "Start_Ü", { processInstanceId: "Antrag-ß", elementId: "Throw_1", activation: 3 }),
    "start:10:publish-ä:1:2:8:Start_Ü:23:9:Antrag-ß:7:Throw_1:3",
  );
  assert.equal(
    cascadeInstanceId("c-1", 3, "Start", { processInstanceId: "Bestellung-ä", elementId: "Wurf-€", activation: 2 }),
    "start:3:c-1:1:3:5:Start:29:13:Bestellung-ä:8:Wurf-€:2",
  );
  const emitter = (instance: string) => ({ processInstanceId: instance, elementId: "Throw", activation: 1 });
  const longest = `${"ä".repeat(100)}${"I".repeat(18)}`;
  assert.equal(cascadeInstanceId("c", 12, "S", emitter(longest)), `start:1:c:2:12:1:S:232:218:${longest}:5:Throw:1`);
  assert.equal(cascadeInstanceId("c", 12, "S", emitter(`${longest}I`)),
    "start:sha256:2b8bdbed830b313d5f661851633de68727e289ec2bcaaa85bd33793148ec730d:2:12");
});
