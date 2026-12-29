/** A task or an incident that somebody dealt with leaves the shared list at once, not only when its instance is read again. */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";

import { PostgresqlIncidentActionRepository } from "@bpmn-lean/platform-operate";
import type { BoundIncidentAction, IncidentActionResult } from "@bpmn-lean/platform-operate";
import { PostgresqlWorkRepository } from "@bpmn-lean/platform-work";
import type { WorkCompletionBinding, WorkTaskReference } from "@bpmn-lean/platform-work";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { incidentAudit } from "../../../../modules/operate/test/support/incident-action-repository-contract.ts";
import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { claimInput, completionAudit, completionBinding } from "../../../../modules/work/test/support/work-repository-contract.ts";
import { failedEffect, snapshotLists } from "./support/snapshot-lists.ts";

type Outcome = "committed" | "rejected" | "indeterminate";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("finished entries require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const { runtime, create, migrate, drop } = migratedDatabase(baseUrl, "finished-entries");
  const { start, lists, turn } = snapshotLists(runtime);

  before(async () => {
    await create();
    await migrate();
  });
  after(drop);
  beforeEach(async () => {
    await runtime.query({
      text: `
        TRUNCATE bpmn_platform.operate_process_instances, bpmn_platform.operate_incident_snapshot_control,
          bpmn_platform.operate_incident_snapshot_generations, bpmn_platform.operate_incident_actions,
          bpmn_platform.work_processes, bpmn_platform.work_snapshot_control, bpmn_platform.work_snapshot_generations,
          bpmn_platform.work_claims, bpmn_platform.work_actions, bpmn_platform.work_completions, bpmn_platform.work_audit_outbox CASCADE;
        INSERT INTO bpmn_platform.operate_incident_snapshot_control (singleton, population_head, next_generation) VALUES (true, 0, 1);
        INSERT INTO bpmn_platform.work_snapshot_control (singleton, population_head, next_generation) VALUES (true, 0, 1)
      `,
    });
  });

  /** Sends Retry for the instance's incident and records what the engine answered. */
  async function retry(id: string, outcome: Outcome): Promise<void> {
    const repository = new PostgresqlIncidentActionRepository(runtime);
    const { instance: hostingInstance, locator } = processPublication(id);
    const { incident } = failedEffect(id);
    const interaction = { kind: "retryIncident", incidentId: incident.id } as const;
    const binding: BoundIncidentAction = { actionId: `retry-${id}`, actorId: "otto", hostingInstance, locator, incident, interaction };
    const { actionId } = binding;
    await repository.reserve(binding, incidentAudit(binding, "reserved"));
    await repository.beginSubmission(actionId, binding);
    const result: IncidentActionResult = outcome === "rejected"
      ? { state: outcome, actionId, interaction, engineResult: { kind: "semantic", outcome: "rejected" } }
      : { state: outcome, actionId, interaction };
    assert.equal((await repository.recordOutcome(binding, result, incidentAudit(binding, outcome))).kind, "recorded");
  }

  /** Claims the instance's task, completes it and records what the engine answered. */
  async function complete(id: string, outcome: Outcome): Promise<void> {
    const repository = new PostgresqlWorkRepository(runtime);
    const task: WorkTaskReference = { hostingProcessInstanceId: id, taskId: { processInstanceId: id, elementId: "Review", activation: 1 } };
    const own = <Event extends object>(event: Event) => ({ ...event, ...task });
    const { audit: { claimed, idempotent, conflict }, ...claim } = claimInput(`claim-${id}`, "ada", 0, `claim-${id}`);
    await repository.claimTask({ ...claim, task, audit: { claimed: own(claimed), idempotent: own(idempotent), conflict: own(conflict) } });
    const binding: WorkCompletionBinding = { ...completionBinding(`complete-${id}`), actorId: "ada", task };
    assert.equal((await repository.reserveCompletion({ binding, audit: completionAudit(binding, "reserved") })).kind, "reserved");
    await repository.beginCompletionSubmission(binding.actionId, binding);
    assert.equal((await repository.recordCompletionOutcome({
      binding, audit: completionAudit(binding, outcome),
      outcome: outcome === "rejected" ? { kind: "semanticRejected", outcome } : { kind: outcome },
    })).kind, "recorded");
  }

  for (const [index, finish] of [[0, retry], [1, complete]] as const) {
    const list = lists()[index];
    const told = async (of: Pick<typeof list, "read"> = list) => (await of.read()).told.toSorted();

    test(`${list.name}: what somebody finished is gone at the next look, at every server and while a reading is shared`, async () => {
      const servers = [list, lists({ sharedForMs: 60_000 })[index], lists({ sharedForMs: 60_000 })[index]];
      await start("done", "open");
      await turn(list);
      for (const server of servers) assert.deepEqual(await told(server), ["done", "open"]);
      await finish("done", "committed");
      for (const server of servers) assert.deepEqual(await told(server), ["open"]);
    });

    test(`${list.name}: a reading that was under way does not bring it back, and one that began afterwards shows what the engine then has`, async () => {
      await start("done", "open");
      const answers = [];
      for (const key of await list.list()) answers.push(await list.prepare(key));
      await finish("done", "committed");
      for (const answer of answers) if ("apply" in answer && answer.apply !== undefined) await runtime.transaction(answer.apply);
      assert.deepEqual(await told(), ["open"]);
      // The engine here still has it open, as one does that was restored from a backup.
      await turn(list);
      assert.deepEqual(await told(), ["done", "open"]);
    });

    test(`${list.name}: whichever of the reading and the outcome is stored first, it is gone`, async () => {
      const ids = Array.from({ length: 12 }, (_, number) => `done-${String(number).padStart(2, "0")}`);
      await start(...ids);
      const keys = await list.list();
      assert.equal(keys.length, ids.length);
      for (const [number, key] of keys.entries()) {
        const answer = await list.prepare(key);
        assert.ok("apply" in answer && answer.apply !== undefined);
        await Promise.all([runtime.transaction(answer.apply), finish(ids[number]!, "committed")]);
      }
      assert.deepEqual(await told(), []);
    });

    test(`${list.name}: what the engine refused, or gave no answer to, stays`, async () => {
      const shared = lists({ sharedForMs: 60_000 })[index];
      await start("refused", "unknown");
      await turn(list);
      assert.deepEqual(await told(shared), ["refused", "unknown"]);
      await finish("refused", "rejected");
      await finish("unknown", "indeterminate");
      for (const server of [list, shared]) assert.deepEqual(await told(server), ["refused", "unknown"]);
    });
  }
}
