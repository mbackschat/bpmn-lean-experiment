import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { PostgresqlIncidentLookup, PostgresqlProcessInstanceRepository } from "@bpmn-lean/platform-operate";
import type { PublishedInteraction } from "@bpmn-lean/platform-operate";

import { lookAtList } from "../../../../foundation/recovery-runtime/test/support/stored-reading.ts";
import { processPublication } from "../support/process-instance-repository-contract.ts";
import { storeIncidents } from "../support/stored-open-incidents.ts";
import { createOperateTestRuntime, migrateOperateDatabase, resetOperateDatabase } from "./postgresql-operate-test-support.ts";

const connectionString = process.env.BPMN_TEST_POSTGRES_URL;

if (connectionString === undefined) {
  test("the lookup of one incident requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const runtime = createOperateTestRuntime(connectionString, "incident-lookup-test");
  before(async () => { await migrateOperateDatabase(connectionString); });
  after(async () => { await runtime.close(); });

  test("a stored incident and held step are found by their key alone, whichever instance called the one that has them", async () => {
    await resetOperateDatabase(runtime);
    const repository = new PostgresqlProcessInstanceRepository(runtime);
    const lookup = new PostgresqlIncidentLookup({ runtime, maxAgeMs: 30_000 });
    const hosting = async (interaction: PublishedInteraction) => {
      const found = await lookup.find(interaction);
      if (found !== null) assert.deepEqual(found.subject?.interaction, interaction);
      return found?.registration.instance.processInstanceId ?? null;
    };
    const retry = (id: string) => failedEffect(id).interactions[0];
    const release = (id: string, number = 1) => ({ kind: "releaseHeldStep", heldStepId: heldStep(id, number).id }) as const;
    const absentOnes = [retry("absent"), release("absent"), release("host-50", 2)];

    for (const id of ["caller", ...Array.from({ length: 100 }, (_, index) => `host-${String(index)}`)]) {
      const from = id === "caller" ? "called \"\\ü" : id;
      await repository.recordConfirmed(processPublication(id));
      await storeIncidents(runtime, id, { incidents: [failedEffect(from)], heldSteps: [heldStep(from, 1), heldStep(from, 12)] });
    }
    assert.deepEqual([await hosting(retry("host-50")), await hosting(release("host-50", 12))], ["host-50", "host-50"]);
    assert.deepEqual([await hosting(release("called \"\\ü")), await hosting(release("caller"))], ["caller", null]);
    assert.deepEqual([await hosting(retry("called \"\\ü")), await hosting(retry("caller"))], ["caller", null]);
    assert.deepEqual(await Promise.all(absentOnes.map(hosting)), [null, null, null]);
    await lookAtList(runtime);
    assert.deepEqual(await Promise.all([...absentOnes, release("called \"\\ü")].map(async (interaction) => await lookup.isKnownAbsent(interaction))), [true, true, true, false]);
  });
}

function failedEffect(processInstanceId: string) {
  const effectId = { processInstanceId, elementId: "Pay", activation: 1 } as const;
  const incidentId = { effectId, generation: 1 } as const;
  return {
    incident: {
      kind: "effectExecutionFailed", id: incidentId,
      effect: { id: effectId, descriptor: { protocol: "demo", operation: "invoke" }, withheldInputs: 0 },
    },
    interactions: [{ kind: "retryIncident", incidentId }],
  } as const;
}

function heldStep(processInstanceId: string, number: number) {
  return {
    id: { life: "life-1", number, occurrence: { processInstanceId, elementId: "Send", activation: 1 } },
    heldAt: "2026-12-29T00:00:00.000Z", reason: "answerTooLarge", received: "answer",
  } as const;
}
