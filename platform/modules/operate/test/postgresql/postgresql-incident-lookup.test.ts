import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import {
  OperatePostgresqlRecoveryFamily,
  PostgresqlIncidentLookup,
  PostgresqlIncidentSnapshotRecoveryStep,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { PublishedInteraction } from "@bpmn-lean/platform-operate";

import { processPublication } from "../support/process-instance-repository-contract.ts";
import { createOperateTestRuntime, migrateOperateDatabase, resetOperateDatabase } from "./postgresql-operate-test-support.ts";

const connectionString = process.env.BPMN_TEST_POSTGRES_URL;

if (connectionString === undefined) {
  test("the lookup of one incident requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const runtime = createOperateTestRuntime(connectionString, "incident-lookup-test");
  before(async () => { await migrateOperateDatabase(connectionString); });
  after(async () => { await runtime.close(); });

  test("a stored incident and held step are found by their key alone, and an absent one is known to be only from a whole list within the permitted age", async () => {
    await resetOperateDatabase(runtime);
    const repository = new PostgresqlProcessInstanceRepository(runtime);
    const silent = new Set<string>();
    const round = async () => {
      await runtime.query({ text: "SELECT pg_sleep(0.003)" });
      const step = new PostgresqlIncidentSnapshotRecoveryStep({
        runtime, maxIncidentsPerProcess: 10,
        gateway: {
          observeIncidents: async ({ hostingProcessInstanceId: id }) => {
            if (silent.has(id)) return { status: "unavailable" };
            const from = id === "caller" ? "called \"\\ü" : id;
            return { status: "observed", incidents: [failedEffect(from)], heldSteps: [heldStep(from, 1), heldStep(from, 12)], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [] };
          },
        },
      });
      for (const key of await new PostgresqlOperateRecoveryCandidateSource(runtime).listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentSnapshot, 200, 1)) {
        const prepared = await step.prepare(key, { deadlineEpochMs: Date.now() + 10_000 });
        if ("apply" in prepared && prepared.apply !== undefined) await runtime.transaction(prepared.apply);
      }
    };
    const lookup = new PostgresqlIncidentLookup({ runtime, maxAgeMs: 30_000 });
    const hosting = async (interaction: PublishedInteraction) => {
      const found = await lookup.find(interaction);
      if (found !== null) assert.deepEqual(found.subject?.interaction, interaction);
      return found?.registration.instance.processInstanceId ?? null;
    };
    const retry = (id: string) => failedEffect(id).interactions[0];
    const release = (id: string, number = 1) => ({ kind: "releaseHeldStep", heldStepId: heldStep(id, number).id }) as const;
    const absentOnes = [retry("absent"), release("absent"), release("host-50", 2)];
    const areKnownAbsent = async () => await Promise.all(absentOnes.map(async (interaction) => await lookup.isKnownAbsent(interaction)));

    for (const id of ["caller", ...Array.from({ length: 100 }, (_, index) => `host-${index}`)]) await repository.recordConfirmed(processPublication(id));
    assert.deepEqual([await hosting(retry("host-50")), await areKnownAbsent()], [null, [false, false, false]], "no list was ever read");
    silent.add("host-7");
    await round();
    // The first round waits for the silent instance, and the list tells what it has read of the others.
    assert.equal((await runtime.query({ text: "SELECT completed_generation AS complete FROM bpmn_platform.operate_incident_snapshot_control" })).rows[0]?.complete, null);
    assert.deepEqual([await hosting(retry("host-50")), await hosting(release("called \"\\ü")), await areKnownAbsent()], ["host-50", "caller", [false, false, false]]);
    silent.clear();
    await round();
    const everyStored = async () => {
      assert.deepEqual([await hosting(retry("host-50")), await hosting(release("host-50", 12))], ["host-50", "host-50"]);
      assert.deepEqual([await hosting(release("called \"\\ü")), await hosting(release("caller"))], ["caller", null]);
      assert.deepEqual([await hosting(retry("called \"\\ü")), await hosting(retry("caller"))], ["caller", null]);
      assert.deepEqual(await Promise.all(absentOnes.map(hosting)), [null, null, null]);
    };
    await everyStored();
    assert.notEqual((await lookup.find(retry("host-50")))?.observedAtEpochMs, null);
    assert.deepEqual([await areKnownAbsent(), await lookup.isKnownAbsent(release("called \"\\ü"))], [[true, true, true], false]);
    await repository.recordConfirmed(processPublication("since"));
    assert.deepEqual(await areKnownAbsent(), [false, false, false], "an instance registered since was not read");
    silent.add("host-7");
    await round();
    // The list waits for the silent instance until its grace is over, and only then goes on without it.
    await runtime.query({ text: "UPDATE bpmn_platform.operate_incident_snapshot_generation_items SET unread_since_at = clock_timestamp() - interval '11 seconds' WHERE state = 'pending'" });
    await round();
    assert.deepEqual(await areKnownAbsent(), [false, false, false], "an instance could not be read");
    await repository.recordObservation("host-7", "closed");
    assert.deepEqual(await areKnownAbsent(), [true, true, true]);
    await runtime.query({ text: `
      UPDATE bpmn_platform.operate_incident_snapshot_generation_items SET observed_at = clock_timestamp() - interval '31 seconds' WHERE observed_at IS NOT NULL;
      UPDATE bpmn_platform.operate_incident_snapshot_generations SET observed_after_at = clock_timestamp() - interval '31 seconds' WHERE state = 'completed'
    ` });
    await everyStored();
    assert.equal((await lookup.find(retry("host-50")))?.observedAtEpochMs, null);
    assert.deepEqual(await areKnownAbsent(), [false, false, false]);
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
