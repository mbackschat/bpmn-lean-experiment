/** What a reading writes of the open tasks of its instance, and under which locks, over a session that answers as PostgreSQL would. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { PostgresqlQuery, PostgresqlRow, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { storeReading } from "@bpmn-lean/platform-recovery-runtime";
import { PostgresqlOpenTasks } from "@bpmn-lean/platform-work";
import type { OpenWorkAnswer } from "@bpmn-lean/platform-work";

import { noForms, noKeys } from "./support/stored-open-tasks.ts";
import { completionAudit, completionBinding, publication } from "./support/work-repository-contract.ts";

const hosting = publication.instance.processInstanceId;
const registration = { instance: publication.instance, locator: publication.locator, observation: "active" } as const;
const openTask = (activation: number) => ({
  id: { processInstanceId: hosting, elementId: "Review", activation }, name: "Review", state: "active", metadata: { assignment: { candidates: [{ kind: "group", id: "reviewers" }] } },
});
const columns = [
  "task_process_instance_id", "element_id", "activation", "task_json", "structured_task_json", "worklist_priority", "group_id", "holder", "named_person", "rank", "stands_back", "place",
  "search_text", "lacks_keys", "shown_json", "shown_form", "shown_hash",
] as const;

/** A reading of `answer` beside what is `stored`, with the events that were written and the statements that were sent. */
async function read(answer: OpenWorkAnswer, { stored = [], claims = [], finished = [], observation = "active" }: Readonly<{
  stored?: readonly PostgresqlRow[]; claims?: readonly PostgresqlRow[]; finished?: readonly number[]; observation?: string;
}> = {}) {
  const sent: string[] = [];
  const written: { deleted: unknown[]; inserted: PostgresqlRow[] } = { deleted: [], inserted: [] };
  const answers = async ({ text, values = [] }: PostgresqlQuery): Promise<readonly PostgresqlRow[]> => {
    if (/FROM bpmn_platform\.work_processes.*FOR UPDATE/su.test(text)) {
      sent.push("lock");
      return [{
        process_instance_id: Buffer.from(hosting), public_instance_json: JSON.stringify(publication.instance), work_locator: Buffer.from(publication.locator), observation, has_part: true, population_ordinal: "7",
      }];
    }
    if (text.includes("FROM bpmn_platform.work_audit_outbox\n")) return finished.map((activation) => ({ event_json: event(activation) }));
    if (text.includes("bpmn_platform.work_claims")) return sent.push("claims"), claims;
    if (text.includes("INSERT INTO bpmn_platform.work_open_tasks")) {
      sent.push("insert");
      const lists = values.slice(1) as readonly (readonly unknown[])[];
      written.inserted.push(...lists[0]!.map((_, row) => Object.fromEntries(columns.map((column, index) => [column, lists[index]![row]]))));
      return [];
    }
    if (text.includes("DELETE FROM bpmn_platform.work_open_tasks")) return sent.push("delete"), written.deleted.push(...(values[3] as unknown[] | undefined ?? ["all"])), [];
    if (text.includes("FROM bpmn_platform.work_open_tasks")) return stored;
    return [];
  };
  const session = { query: async (query: PostgresqlQuery) => { const rows = await answers(query); return { rows, rowCount: rows.length }; } } as unknown as PostgresqlSession;
  const tasks = new PostgresqlOpenTasks({ maxTasks: 1_000, catalogs: noForms, ...noKeys });
  const part = await tasks.prepare(registration, answer, false);
  const isStored = await storeReading(session, {
    processInstanceId: hosting, readAtEpochMs: 1, mark: "run:1", listedMark: null, lookAgainAtEpochMs: null, actionHeads: { work: 0, operate: 0 },
  }, [part], true, async () => { sent.push("history"); });
  return { sent, isStored, ...written };
}
const open = (...activations: readonly number[]) => ({ status: "open", openUserTasks: activations.map(openTask), unsupportedTasks: [] }) as const;
const event = (activation: number) => JSON.stringify(completionAudit({ ...completionBinding(`action-${String(activation)}`), task: { hostingProcessInstanceId: hosting, taskId: openTask(activation).id } }, "committed"));

test("the registration is locked after the history, as a claim waits for it, and the claims are read under that lock", async () => {
  const { sent, inserted, isStored } = await read(open(1, 2), { claims: [{ task_process_instance_id: Buffer.from(hosting), element_id: Buffer.from("Review"), activation: "2", claim_generation: "3", actor_id: Buffer.from("ada") }] });
  assert.deepEqual([isStored, sent], [true, ["history", "lock", "claims", "insert"]]);
  assert.deepEqual(inserted.map(({ holder, place }) => [holder === null ? null : String(holder), place]), [[null, 7], ["ada", 7]]);
});

test("nothing is written of an instance that has the same tasks, and a task that differs in any one column is written anew alone", async () => {
  const { inserted: rows } = await read(open(1, 2));
  // PostgreSQL gives its largest numbers as texts.
  const stored = rows.map((row) => ({ ...row, activation: String(row.activation), place: String(row.place) }));
  assert.deepEqual((await read(open(1, 2), { stored })).sent, ["history", "lock", "claims"]);
  const other: Readonly<Record<typeof columns[number], unknown>> = {
    task_process_instance_id: Buffer.from("other"), element_id: Buffer.from("other"), activation: "9", task_json: "{}", structured_task_json: "{}", worklist_priority: 1, group_id: Buffer.from("clerks"),
    holder: Buffer.from("ben"), named_person: Buffer.from("ben"), rank: 1, stands_back: true, place: "8", search_text: "", lacks_keys: true, shown_json: "{}", shown_form: 2, shown_hash: Buffer.alloc(32),
  };
  for (const column of columns) {
    const { deleted, inserted } = await read(open(1, 2), { stored: [{ ...stored[0], [column]: other[column] }, stored[1]!] });
    assert.deepEqual([deleted, inserted], [[column === "activation" ? "9" : "1"], [rows[0]]], column);
  }
});

test("a task that is over is taken out, one that was completed after the engine was asked is not stored again, and a closed instance keeps none", async () => {
  const { inserted: stored } = await read(open(1, 2));
  assert.deepEqual((({ deleted, inserted }) => [deleted, inserted])(await read(open(2), { stored })), [[1], []]);
  const late = await read(open(1, 2, 3), { stored: [stored[1]!], finished: [1] });
  assert.deepEqual([late.deleted, late.inserted.map(({ activation }) => activation)], [[], [3]]);
  assert.deepEqual((({ sent, deleted }) => [sent, deleted])(await read({ status: "closed" }, { stored })), [["history", "lock", "delete"], ["all"]]);
  assert.deepEqual((await read({ status: "unreadable", cause: new Error("damaged") }, { stored })).deleted, [1, 2]);
});

test("where somebody noted the end of the instance meanwhile, its tasks go, whatever the engine told before that", async () => {
  const { inserted: stored } = await read(open(1));
  for (const answer of [open(1), { status: "closed" }, { status: "unreadable", cause: new Error("damaged") }] as const) {
    const { sent, isStored } = await read(answer, { stored, observation: "closed" });
    assert.deepEqual([isStored, sent], [true, ["history", "lock", "delete"]]);
  }
});

test("an answer that names one task twice is unreadable as a whole, so none of its tasks is stored and the earlier ones go", async () => {
  const { inserted: stored } = await read(open(1, 2));
  const { deleted, inserted, isStored } = await read(open(1, 3, 1), { stored });
  assert.deepEqual([isStored, deleted, inserted], [true, [1, 2], []]);
});
