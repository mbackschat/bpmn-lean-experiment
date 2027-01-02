import assert from "node:assert/strict";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import type { SQLInputValue } from "node:sqlite";
import { test } from "node:test";

import { SqliteSentMessageRepository, SqliteSentSignalRepository } from "@bpmn-lean/platform-operate";

import { exerciseBounds, exerciseDamage, exerciseKinds, exerciseNewest, exerciseOneAnswerEach, exerciseTurns, exerciseTurnsBesideBadOnes } from "./support/sent-message-repository-contract.ts";
import type { SentMessageStore } from "./support/sent-message-repository-contract.ts";

for (const [name, exercise] of [
  ["one identifier has one Message and one answer, the first", exerciseOneAnswerEach],
  ["the recovery gets what has no answer when its turn has come", exerciseTurns],
  ["every Message is asked for within three steps, however the engine treats ten others", exerciseTurnsBesideBadOnes],
  ["a damaged row fails whoever asks for it alone", exerciseDamage],
  ["the Messages sent last come first, page by page", exerciseNewest],
  ["a Signal is none of the Messages", exerciseKinds],
  ["a text is stored up to what a request can carry, and none beyond", exerciseBounds],
] as const) {
  test(name, async () => {
    const directory = mkdtempSync(join(tmpdir(), "bpmn-lean-sent-messages-"));
    const databaseFile = join(directory, "operate.sqlite");
    const now = 1_000 * 86_400_000;
    const repository = new SqliteSentMessageRepository(databaseFile, () => now);
    const signals = new SqliteSentSignalRepository(databaseFile, () => now);
    const ask = (sql: string, ...values: SQLInputValue[]) => {
      const database = new DatabaseSync(databaseFile);
      try { return database.prepare(sql).all(...values); } finally { database.close(); }
    };
    const store: SentMessageStore = {
      repository,
      age: async (id, ms) => { ask("UPDATE sent_commands SET sent_at_epoch_ms = sent_at_epoch_ms - ?, asks_at_epoch_ms = asks_at_epoch_ms - ? WHERE command_id = ?", ms, ms, id); },
      turnIn: async (id) => Number(ask("SELECT asks_at_epoch_ms AS at FROM sent_commands WHERE command_id = ?", id)[0]?.at) - now,
      texts: async () => JSON.stringify(ask("SELECT * FROM sent_commands")),
      damage: async (id) => { ask("UPDATE sent_commands SET result_json = '{\"kind\":\"undecided\"}' WHERE command_id = ?", id); },
    };
    try {
      await exercise(store, signals);
    } finally {
      repository.close();
      signals.close();
      rmSync(directory, { recursive: true, force: true });
    }
  });
}

test("the local store reads a page of the list by its index and sorts nothing for it", async (t) => {
  const repository = new SqliteSentMessageRepository(":memory:");
  t.after(() => { repository.close(); });
  const prepare = DatabaseSync.prototype.prepare;
  const plans: string[] = [];
  t.mock.method(DatabaseSync.prototype, "prepare", function (this: DatabaseSync, sql: string) {
    plans.push(prepare.call(this, `EXPLAIN QUERY PLAN ${sql}`).all().map(({ detail }) => String(detail)).join(" | "));
    return prepare.call(this, sql);
  });
  await repository.newest(50, null);
  await repository.newest(50, { sentAtEpochMs: 1, commandId: "a" });
  assert.deepEqual(plans, ["kind=?", "kind=? AND sent_at_epoch_ms<?"].map((place) => `SEARCH sent_commands USING INDEX sent_commands_newest (${place})`));
});
