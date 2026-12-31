/** The stored tasks of an instance, damaged in every way: they leave that instance unread and nobody without a list. A mistake in the program is not told as damage. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeHumanTaskCatalogV1 } from "@bpmn-lean/platform-contracts";
import { PostgresqlWorkSnapshotReader, WorkSnapshotUnavailableError } from "@bpmn-lean/platform-work";

import { damagedJson } from "../../../contracts/test/support/damaged-json.ts";
import { publication } from "./support/work-repository-contract.ts";

const identity = (id: string) => ({ process_instance_id: Buffer.from(id), public_instance_json: JSON.stringify({ ...publication.instance, processInstanceId: id }), work_locator: Buffer.from("private"), observation: "active" });
const text = { kind: "text", key: "note", label: "Note", helpText: null, defaultValue: null, visibleForActions: "all", requiredForActions: [], multiline: false, minLength: 1, maxLength: 100 };
const [taskDefinition] = decodeHumanTaskCatalogV1({ schemaVersion: "bpmn-lean-human-task-catalog/v1", processId: "Check", semanticProfile: "q", sourceSha256: "c".repeat(64), tasks: [{
  elementId: "Review", description: "The review", worklistPriority: 30,
  form: {
    schemaVersion: "bpmn-lean-structured-form/v1", fields: [text],
    actions: [{ id: "approve", label: "Approve", intent: "primary", resolutionValue: "yes" }, { id: "refuse", label: "Refuse", intent: "neutral", resolutionValue: "no" }],
    resolutionVariable: "resolution",
  },
}] }).tasks;
const calledProcess = { processId: "Check", version: 3, sourceSha256: "c".repeat(64) };
const id = { processInstanceId: "called", elementId: "Review", activation: 1 };
const row = {
  now_epoch_ms: "1000", has_begun: true, last_answer_at_epoch_ms: "999", deleted_readings: "0", work_action_head: "0", operate_action_head: "0", population_head: "2", registration_count: "2", lost_records: "0",
  population_ordinal: "1", read_at_epoch_ms: "999", unanswered_since_epoch_ms: null, fresh_at_epoch_ms: "999", unread_cause: null, unread_since_epoch_ms: null, later_actions: null,
  ...identity("one"),
  task_process_instance_id: Buffer.from("called"), element_id: Buffer.from("Review"), activation: "1", claim_generation: "1", actor_id: Buffer.from("somebody"), worklist_priority: 30,
  task_json: JSON.stringify({ id, name: "Review", state: "active", metadata: { assignment: { candidates: [{ kind: "group", id: "reviewers" }] } }, calledProcess }),
  structured_task_json: JSON.stringify({ catalogIdentity: { ...calledProcess, version: 2, semanticProfile: "q" }, taskDefinition }),
  unsupported_tasks_json: JSON.stringify([{ processInstanceId: "one", elementId: "Other", reason: "groupName" }]),
};
const beside = { ...row, ...identity("two"), population_ordinal: "2", task_json: null, structured_task_json: null, unsupported_tasks_json: "[]" };

async function read(damaged: object) {
  const reported: unknown[] = [];
  const reader = new PostgresqlWorkSnapshotReader({
    runtime: { query: async () => ({ rows: [damaged, beside] }) } as never, maxAgeMs: 60_000, reportUnread: (failure) => { reported.push(failure); },
  });
  const { tasks, unread, unnamedSinceEpochMs } = (await reader.read()).value;
  return { tasks: tasks.length, unread: unread.length + (unnamedSinceEpochMs?.length ?? 0), reported: reported.length };
}

test("whatever is damaged of the stored tasks of an instance leaves that instance alone unread", async () => {
  assert.deepEqual(await read(row), { tasks: 1, unread: 0, reported: 0 });
  const counts = { left: 0, read: 0 };
  const judge = async (over: object, name: string) => {
    const { tasks, unread, reported } = await read({ ...row, ...over });
    assert.deepEqual([tasks + unread, reported], [1, unread], name);
    counts[unread === 1 ? "left" : "read"] += 1;
  };
  for (const column of ["task_json", "structured_task_json", "unsupported_tasks_json", "public_instance_json"] as const) {
    for (const json of damagedJson(row[column])) await judge({ [column]: json }, `${column} ${json}`);
  }
  for (const column of ["task_process_instance_id", "element_id", "activation", "claim_generation", "actor_id", "worklist_priority", "work_locator", "observation"]) {
    for (const value of [undefined, "", "other", "-1", "0.5", Buffer.alloc(0), Buffer.of(0xff)]) await judge({ [column]: value }, `${column} ${String(value)}`);
  }
  for (const unread_cause of ["", "other", "unreadable"]) await judge({ unread_cause }, unread_cause);
  assert.ok(counts.left > 500 && counts.read > 0, JSON.stringify(counts));
});

test("a mistake while the tasks are decoded is not told as damage of the instance", async () => {
  const mistake = new RangeError("a mistake in a decoder");
  for (const column of ["task_json", "structured_task_json", "unsupported_tasks_json", "public_instance_json"]) {
    await assert.rejects(read(Object.defineProperty({ ...row }, column, { get: () => { throw mistake; } })),
      (error: unknown) => error instanceof WorkSnapshotUnavailableError && error.cause === mistake, column);
  }
});
