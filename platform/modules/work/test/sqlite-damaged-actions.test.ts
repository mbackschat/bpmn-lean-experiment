/** Stored completions, claims, releases and audit events, damaged in every way: each is told as damage, and a mistake in the program is not. */
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";
import type { TestContext } from "node:test";

import { FailureDiagnosis, isUnreadableAuditEvent } from "@bpmn-lean/platform-contracts";
import { SqliteWorkRepository, WorkRepositoryIntegrityError, WorkRepositoryStoredValueError } from "@bpmn-lean/platform-work";
import type { WorkCompletionBinding } from "@bpmn-lean/platform-work";

import { damagedJson } from "../../../contracts/test/support/damaged-json.ts";
import { upgradedStructuredBinding } from "./support/structured-completion-before-field-names.ts";
import { completionAudit, completionBinding } from "./support/work-repository-contract.ts";

const { actorId, task } = completionBinding("plain");
const { taskId } = task;
const rejected = (actionId: string) => JSON.stringify({ state: "rejected", actionId, taskId, engineResult: { kind: "semantic", outcome: "rejected", reason: "entriesExpected", names: ["amount"] } });

/** A store with a completion of each kind, a claim, a release and an event, and how to change a stored text. */
async function store(t: TestContext) {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-work-actions-"));
  const file = join(root, "work.sqlite");
  const repository = new SqliteWorkRepository(file);
  const database = new DatabaseSync(file);
  database.exec("PRAGMA synchronous = OFF");
  t.after(async () => { database.close(); await repository.close(); await rm(root, { recursive: true, force: true }); });
  const key = [task.hostingProcessInstanceId, taskId.processInstanceId, taskId.elementId, taskId.activation] as const;
  const complete = (binding: WorkCompletionBinding, state: string, result: string | null) => {
    database.prepare("INSERT INTO work_completions VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)").run(binding.actionId, actorId, ...key, binding.claimGeneration, JSON.stringify(binding), state, result);
  };
  complete(completionBinding("plain"), "rejected", rejected("plain"));
  complete(upgradedStructuredBinding("structured"), "rejected", rejected("structured"));
  const act = (kind: string, result: object) => {
    database.prepare("INSERT INTO work_actions VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)").run(kind, kind, actorId, ...key, 1, JSON.stringify(result));
  };
  act("claim", { taskId, claim: { actorId, generation: 2 } });
  act("release", { taskId, claimGeneration: 2, released: true });
  const event = completionAudit(completionBinding("plain"), "reserved");
  database.prepare("INSERT INTO work_audit_outbox VALUES (1, ?, 'plain', 'reserved', ?, 0)").run(event.eventId, JSON.stringify(event));
  const places = [
    ...["plain", "structured"].flatMap((id) => ["binding_json", "result_json"].map((column) => ({ table: "work_completions", key: "action_id", id, column, read: async () => await repository.getCompletionAction(id) }))),
    ...["claim", "release"].map((id) => ({ table: "work_actions", key: "action_id", id, column: "result_json", read: async () => await repository.getClaimReleaseAction(id) })),
    { table: "work_audit_outbox", key: "event_id", id: event.eventId, column: "event_json", read: async () => {
      await repository.listUndeliveredAuditEvents().catch((error: unknown) => {
        assert.ok(isUnreadableAuditEvent(error));
        assert.equal(error.diagnosis, error.cause instanceof RangeError ? FailureDiagnosis.RecordNotUnderstood : FailureDiagnosis.AuditEventDamaged);
        throw error.cause;
      });
    } },
  ].map(({ table, key: name, id, column, read }) => ({
    name: `${id} ${column}`, read,
    text: () => String(database.prepare(`SELECT ${column} FROM ${table} WHERE ${name} = ?`).get(id)?.[column]),
    write: (json: string) => { database.prepare(`UPDATE ${table} SET ${column} = ? WHERE ${name} = ?`).run(json, id); },
  }));
  return { places };
}

test("whatever is damaged of a stored action or event is told as damage", async (t) => {
  for (const { name, read, text, write } of (await store(t)).places) {
    const sound = text();
    await read();
    let refused = 0;
    for (const json of damagedJson(sound)) {
      write(json);
      const error: unknown = await read().then(() => null, (cause: unknown) => cause);
      if (error === null) continue;
      assert.ok(error instanceof WorkRepositoryStoredValueError || error instanceof WorkRepositoryIntegrityError, `${name} ${json}: ${String(error)}`);
      refused += 1;
    }
    write(sound);
    assert.ok(refused > 30, `${name} ${String(refused)}`);
  }
});

test("a mistake while a stored action or event is decoded is not told as damage", async (t) => {
  const { places } = await store(t);
  const mistake = new RangeError("a mistake in a decoder");
  t.mock.method(JSON, "stringify", () => { throw mistake; });
  for (const { name, read } of places) assert.equal(await read().then(() => null, (cause: unknown) => cause), mistake, name);
});
