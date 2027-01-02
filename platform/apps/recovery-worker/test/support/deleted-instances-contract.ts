/** What the lists, the recovery and late writers make of an instance from the decision to delete it on, over SQLite and over the real database. */
import assert from "node:assert/strict";

import { EnginePopulationLook } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { operateObstacles, PostgresqlIncidentActionRepository, PostgresqlInstanceReleaseRepository } from "@bpmn-lean/platform-operate";
import type { KnownEnginePopulation } from "@bpmn-lean/platform-operate";

import { incidentAudit } from "../../../../modules/operate/test/support/incident-action-repository-contract.ts";
import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { completionAudit } from "../../../../modules/work/test/support/work-repository-contract.ts";
import { openLists, retryOf, reviewActions } from "./open-lists.ts";

const hour = 3_600_000;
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

/** Finds the engine as the one that this database belongs to, for a day by now. */
async function findEngine(runtime: PostgresqlRuntime): Promise<KnownEnginePopulation> {
  const atEpochMs = await runtime.databaseClockEpochMs() - 24 * hour;
  await runtime.query({ text: "DELETE FROM bpmn_platform.operate_engine_population" });
  await runtime.query({
    text: `
      INSERT INTO bpmn_platform.operate_engine_population (
        revision, looked_at_epoch_ms, first_run_id, recorded_at_epoch_ms, same_since_epoch_ms, seen_run_started_at_epoch_ms, seen_history_length, seen_at_epoch_ms
      ) VALUES (1, $1, 'run', $1, $1, $1, 1, $1)
    `,
    values: [atEpochMs],
  });
  return { firstRunId: "run", recordedAtEpochMs: atEpochMs, sameSinceEpochMs: atEpochMs, seenRunStartedAtEpochMs: atEpochMs, seenHistoryLength: 1, seenAtEpochMs: atEpochMs, olderSinceEpochMs: null };
}

const marks = async (runtime: PostgresqlRuntime, id: string) => await Promise.all(registrations.map(async (table) =>
  (await runtime.query({ text: `SELECT observation FROM bpmn_platform.${table} WHERE process_instance_id = $1`, values: [Buffer.from(id)] })).rows[0]?.observation));

/**
 * Lets one instance end whole and three without all of their histories, by the product's own readings and a real release: `outside` was ended outside the
 * engine and can be read no more, `released` is unknown to the engine and an operator released it, and the last steps of `steps-lost` were given up. Nothing
 * here takes a reading away by hand.
 */
export async function endIncompletely(runtime: PostgresqlRuntime) {
  const p = openLists(runtime);
  const ids = ["outside", "released", "steps-lost", "whole"];
  await p.start(...ids);
  await p.turn();
  for (const id of ids) p.engine.states.set(id, id === "released" ? "unknown" : "closed");
  p.engine.histories.set("outside", "endedOutside").set("steps-lost", "unreadSteps");
  /** Of whom the engine is asked within ten minutes, for whatever reason. */
  const passes = async () => {
    await p.pass(600_000);
    assert.equal(await p.look(), null);
    return [...new Set([...await p.turn(), ...await p.readOn()])].toSorted();
  };
  await passes();
  p.engine.states.set("steps-lost", "unknown");
  p.engine.found = { look: EnginePopulationLook.Same, bound: true, known: await findEngine(runtime), failure: null };
  assert.deepEqual(await passes(), ["outside", "released", "steps-lost"]);
  await runtime.query({ text: `UPDATE bpmn_platform.operate_process_instances SET unknown_to_engine_since_epoch_ms = unknown_to_engine_since_epoch_ms - ${String(2 * hour)} WHERE unknown_to_engine_since_epoch_ms IS NOT NULL` });
  const releases = new PostgresqlInstanceReleaseRepository(runtime);
  assert.equal((await releases.release({
    releaseId: "0d9f6b54-6f0e-4a5b-9a53-0000000000aa", actorId: "otto", request: { processInstanceIds: ["released"] }, firstRunId: "run", retentionMs: null,
  })).kind, "released");
  await runtime.query({ text: "UPDATE bpmn_platform.operate_released_instance_watch SET answered_at_epoch_ms = 9000000000000000" });
  for (let rounds = 0; rounds < 4; rounds += 1) await passes();
  return { p, ids, passes };
}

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

  "no reading keeps an ended instance whose history stays incomplete, and only what may still be read is asked for again": async (runtime) => {
    const { p, ids, passes } = await endIncompletely(runtime);
    assert.deepEqual(await passes(), ["outside"], "of the others nothing can come any more");
    const held = async () => [...await operateObstacles(runtime, ids.map((id) => Buffer.from(id).toString("hex")))]
      .flatMap(([key, { obstacle }]) => obstacle === null ? [] : [`${Buffer.from(key, "hex").toString()} ${obstacle}`]).toSorted();
    assert.deepEqual(await held(), []);
    const { rows: [dated] } = await runtime.query({ text: "SELECT count(ended_at_epoch_ms) AS ends FROM bpmn_platform.operate_process_instances WHERE counted" });
    assert.equal(Number(dated?.ends), ids.length, "the days of each count");
    const { rows } = await runtime.query({ text: "SELECT process_instance_id FROM bpmn_platform.instance_readings" });
    assert.deepEqual(rows.map(({ process_instance_id: id }) => Buffer.from(id as Uint8Array).toString()), ["outside"]);
    await p.pass(600_000);
    assert.deepEqual((await p.reading.listHistories()).map((key) => Buffer.from(key).toString()), ["outside"], "no other is offered, which would take a place each time");

    p.engine.states.set("outside", "running");
    await p.pass(600_000);
    await p.look();
    assert.deepEqual(await held(), ["outside historyBeingRead"], "the engine's list names it again");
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

  "the answer to a completion that comes after the instance was deleted stores nothing, whether the completion is still there or not": async (runtime) => {
    const p = openLists(runtime);
    await p.start("gone");
    const { claim, completion } = reviewActions("gone");
    const { binding } = completion;
    const answers = (["committed", "indeterminate"] as const).map((kind) => ({ binding, outcome: { kind }, audit: completionAudit(binding, kind) }));
    await p.work.claimTask(claim);
    await p.work.reserveCompletion(completion);
    assert.equal((await p.work.beginCompletionSubmission(binding.actionId, binding)).kind, "acquired");
    await note(runtime, "gone");
    const stored = async () => (await runtime.query({ text: "SELECT state, (SELECT count(*) FROM bpmn_platform.work_audit_outbox) AS entries FROM bpmn_platform.work_completions" })).rows.map(({ state, entries }) => [state, Number(entries)]);
    for (const answer of answers) assert.deepEqual(await p.work.recordCompletionOutcome(answer), { kind: "notFound" });
    assert.deepEqual(await stored(), [["submitting", 2]], "an entry that comes now would be deleted before it is copied, and the copy goes by the numbers");
    for (const table of ["work_completions", "work_claims"]) await runtime.query({ text: `DELETE FROM bpmn_platform.${table}` });
    for (const answer of answers) assert.deepEqual(await p.work.recordCompletionOutcome(answer), { kind: "notFound" });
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
