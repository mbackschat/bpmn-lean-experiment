/** What the lists, the recovery and late writers make of an instance from the decision to delete it on, over SQLite and over the real database. */
import assert from "node:assert/strict";

import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlIncidentActionRepository } from "@bpmn-lean/platform-operate";

import { incidentAudit } from "../../../../modules/operate/test/support/incident-action-repository-contract.ts";
import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { openLists, retryOf, reviewActions } from "./open-lists.ts";

const registrations = ["operate_process_instances", "work_processes"] as const;
const controls = ["operate_incident_snapshot_control", "work_snapshot_control"] as const;

/** Lets the instances end and their histories be read whole. */
export async function endAll(p: ReturnType<typeof openLists>, ...ids: readonly string[]): Promise<void> {
  for (const id of ids) p.engine.states.set(id, "closed");
  await p.look();
  await p.turn();
  for (let rounds = 0; rounds < 10 && (await p.readOn()).length > 0; rounds += 1);
  await p.look();
}

/** Marks the instance in both lists as the decision does. `decidedAt` is what the store notes besides in the list of instances. */
async function mark(runtime: PostgresqlRuntime, id: string, decidedAt: string): Promise<void> {
  for (const [index, table] of registrations.entries()) {
    await runtime.query({ text: `UPDATE bpmn_platform.${table} SET observation = 'deleted'${index === 0 ? decidedAt : ""} WHERE process_instance_id = $1`, values: [Buffer.from(id)] });
  }
  for (const table of controls) await runtime.query({ text: `UPDATE bpmn_platform.${table} SET settled_losses = settled_losses + 1` });
}

/** Stores the notes of deleted instances, which stay when their data is cleared. */
async function note(runtime: PostgresqlRuntime, ...ids: readonly string[]): Promise<void> {
  for (const id of ids) {
    await runtime.query({
      text: `
        INSERT INTO bpmn_platform.confirmed_process_instances (process_instance_id, public_instance_json, work_locator, state, operate_pending, work_pending, deleted_at_epoch_ms, deleted_after_days)
        VALUES ($1, '{}', $1, 'deleted', false, false, 1, 1) ON CONFLICT (process_instance_id) DO NOTHING
      `,
      values: [Buffer.from(id)],
    });
  }
}

const marks = async (runtime: PostgresqlRuntime, id: string) => await Promise.all(registrations.map(async (table) =>
  (await runtime.query({ text: `SELECT observation FROM bpmn_platform.${table} WHERE process_instance_id = $1`, values: [Buffer.from(id)] })).rows[0]?.observation));

export const deletedInstancesContract: Readonly<Record<string, (runtime: PostgresqlRuntime, decidedAt?: string) => Promise<void>>> = {
  "a deleted instance is in no list and is not asked for again, and a lost record beside it is still told": async (runtime, decidedAt = "") => {
    const p = openLists(runtime);
    await p.start("gone", "runs");
    await p.turn();
    await endAll(p, "gone");
    assert.deepEqual([(await p.operate.getRegistration("gone"))?.observation, (await p.work.getProcessRegistration("gone"))?.observation], ["closed", "closed"]);
    assert.equal((await p.pages.page("gone", { afterRevision: 0 })).kind, "available");
    await mark(runtime, "gone", decidedAt);
    for (const list of p.lists()) assert.deepEqual([(await list.read()).told.toSorted(), (await list.read()).lost], [["runs"], 0], list.name);
    assert.deepEqual([await p.operate.getRegistration("gone"), await p.work.getProcessRegistration("gone")], [null, null]);
    assert.equal((await p.pages.page("gone", { afterRevision: 0 })).kind, "notFound");
    p.engine.asked.length = 0;
    const again = await p.prepare(Buffer.from("gone"));
    assert.deepEqual([again.kind, again.cause], ["complete", null]);
    assert.deepEqual([p.engine.asked, await p.readOn(), p.reported], [[], [], []]);
    // One that nobody has read yet, as nothing else refers to its records then.
    await p.start("lost");
    for (const table of registrations) await runtime.query({ text: `DELETE FROM bpmn_platform.${table} WHERE process_instance_id = $1`, values: [Buffer.from("lost")] });
    for (const list of p.lists()) assert.equal((await list.read()).lost, 1, list.name);
  },

  "whatever still writes an instance that was deleted meanwhile neither fails nor brings it back": async (runtime, decidedAt = "") => {
    const p = openLists(runtime);
    await p.start("gone");
    const [late] = await p.due();
    const answered = await p.prepare(late!);
    await endAll(p, "gone");
    await mark(runtime, "gone", decidedAt);
    await p.start("gone");
    await p.operate.takeUp(processPublication("gone"), true, false);
    await p.operate.recordObservation("gone", "active");
    await p.work.recordObservation("gone", "active");
    await p.store(answered);
    assert.deepEqual(await marks(runtime, "gone"), ["deleted", "deleted"]);
    for (const list of p.lists()) assert.deepEqual([(await list.read()).told, (await list.read()).lost], [[], 0], list.name);
    const retry = retryOf("gone");
    const actions = new PostgresqlIncidentActionRepository(runtime);
    await assert.rejects(actions.reserve(retry, incidentAudit(retry, "reserved")));
    assert.equal(await actions.get(retry.actionId), null);
  },

  "whoever acts on a task of a deleted instance stores nothing, before its data is cleared and after": async (runtime) => {
    const p = openLists(runtime);
    await p.start("gone", "sent");
    const stored = async () => await Promise.all(["work_claims", "work_actions", "work_completions", "work_audit_outbox"].map(async (table) =>
      Number((await runtime.query({ text: `SELECT count(*) AS stored FROM bpmn_platform.${table}` })).rows[0]?.stored)));
    const held = reviewActions("gone");
    assert.equal((await p.work.claimTask(held.claim)).kind, "claimed");
    await note(runtime, "gone", "cleared");
    for (const { claim, release, completion } of [held, reviewActions("cleared")]) {
      assert.deepEqual(await p.work.claimTask(claim), { kind: "notFound" });
      assert.deepEqual(await p.work.releaseTask(release), { kind: "notFound" });
      assert.deepEqual(await p.work.reserveCompletion(completion), { kind: "notFound" });
    }
    assert.deepEqual(await stored(), [1, 1, 0, 1]);
    const sent = reviewActions("sent");
    const { binding } = sent.completion;
    await p.work.claimTask(sent.claim);
    assert.equal((await p.work.reserveCompletion(sent.completion)).kind, "reserved");
    await runtime.query({ text: "DELETE FROM bpmn_platform.work_claims" });
    assert.equal((await p.work.beginCompletionSubmission(binding.actionId, binding)).kind, "claimLost");
    assert.equal((await stored())[0], 0, "only who begins an action makes the row of a claim");
  },

  "a start that is delivered after the data of its instance was cleared stores nothing": async (runtime) => {
    const p = openLists(runtime);
    await p.start("runs");
    await p.turn();
    await note(runtime, "cleared");
    assert.equal(await p.operate.recordConfirmed(processPublication("cleared")), 0);
    await p.operate.takeUp(processPublication("cleared"), true, false);
    await p.work.recordConfirmedProcessInstance(processPublication("cleared"));
    await runtime.transaction(async (session) => {
      assert.equal(await p.operate.recordConfirmed(session, processPublication("cleared")), 0);
      await p.work.recordConfirmedProcessInstance(session, processPublication("cleared"));
    });
    assert.deepEqual(await marks(runtime, "cleared"), [undefined, undefined]);
    for (const list of p.lists()) assert.deepEqual([(await list.read()).told, (await list.read()).lost], [["runs"], 0], list.name);
  },
};
