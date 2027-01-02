/** What a recorded action does to the one row that numbers all actions of all servers. The real database runs the meeting of two in postgresql-work-repository.test.ts. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { PostgresqlQuery, PostgresqlQueryResult, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlWorkRepository, WorkRepositoryIntegrityError } from "@bpmn-lean/platform-work";

const task = {
  hostingProcessInstanceId: "host",
  taskId: { processInstanceId: "host", elementId: "Review", activation: 1 },
} as const;
const numbering = "work_audit_source_head";

test("an action takes the row that numbers all actions once, in the last statement of its transaction", async () => {
  const database = imitated();
  assert.equal((await new PostgresqlWorkRepository(database.runtime).claimTask(claim)).kind, "claimed");
  const [statements] = database.transactions;
  assert.deepEqual(statements!.flatMap((text, place) => text.includes(numbering) ? [place] : []), [statements!.length - 1]);
});

test("an action that meets identical ones begins again and finds the entry of the first, also where a second one comes between", async () => {
  for (const meets of [1, 2]) {
    const database = imitated({ meets });
    assert.equal((await new PostgresqlWorkRepository(database.runtime).claimTask(claim)).kind, "claimed");
    assert.deepEqual(database.transactions.map((statements) => statements.filter((text) => text.includes(numbering)).length), meets === 1 ? [1, 0] : [1, 1, 0]);
  }
});

test("an action without the row that numbers it is refused and not stored without a number", async () => {
  const database = imitated({ numbered: false });
  await assert.rejects(new PostgresqlWorkRepository(database.runtime).claimTask(claim), WorkRepositoryIntegrityError);
  assert.equal(database.transactions.length, 1);
});

const event = (outcome: "claimed" | "idempotent" | "conflict") => ({
  eventId: `event-${outcome}`,
  actorId: "actor",
  recordedAt: "2027-01-02T12:00:00.000Z",
  hostingProcessInstanceId: "host",
  taskId: task.taskId,
  action: { kind: "claim" as const, actionId: "action", outcome },
});
const claim = {
  actionId: "action",
  actorId: "actor",
  task,
  expectedGeneration: 0,
  audit: { claimed: event("claimed"), idempotent: event("idempotent"), conflict: event("conflict") },
};

/** A free task. `meets`: as many identical actions of others are committed first, each of which this one learns of only from the unique index. */
function imitated({ meets = 0, numbered = true }: Readonly<{ meets?: number; numbered?: boolean }> = {}) {
  const transactions: string[][] = [];
  const answer = (text: string): PostgresqlQueryResult<PostgresqlRow> => {
    const rows = (...found: PostgresqlRow[]) => ({ rows: found, rowCount: found.length });
    if (text.includes(numbering) && !numbered) return rows();
    if (text.includes(numbering) && transactions.length <= meets) throw Object.assign(new Error("duplicate key value"), { code: "23505" });
    if (/FROM bpmn_platform\.work_claims/u.test(text)) return rows({ claim_generation: "0", actor_id: null });
    if (/SELECT event_json FROM bpmn_platform\.work_audit_outbox\s+WHERE event_id/u.test(text) && meets > 0 && transactions.length > meets) return rows({ event_json: JSON.stringify(event("claimed")) });
    if (/^\s*SELECT/u.test(text)) return rows();
    return rows({ ordinal: "1" });
  };
  const runtime: Pick<PostgresqlRuntime, "query" | "transaction"> = {
    query: async <Row extends PostgresqlRow = PostgresqlRow>({ text }: PostgresqlQuery) => answer(text) as PostgresqlQueryResult<Row>,
    transaction: async (run) => {
      const statements: string[] = [];
      transactions.push(statements);
      return await run({
        query: async <Row extends PostgresqlRow = PostgresqlRow>({ text }: PostgresqlQuery) => {
          statements.push(text);
          return answer(text) as PostgresqlQueryResult<Row>;
        },
      });
    },
  };
  return { runtime, transactions };
}
