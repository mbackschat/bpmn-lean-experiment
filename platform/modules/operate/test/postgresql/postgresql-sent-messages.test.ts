/** The sent Messages in the shared store: the contract of both stores, and that none of its looks goes through all rows of a large table. */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";

import { OperatePostgresqlRecoveryFamily, PostgresqlOperateRecoveryCandidateSource, PostgresqlSentMessageRepository, PostgresqlSentSignalRepository } from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery, PostgresqlRow } from "@bpmn-lean/platform-postgresql-runtime";

import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { exerciseBounds, exerciseDamage, exerciseKinds, exerciseNewest, exerciseOneAnswerEach, exerciseTurns, exerciseTurnsBesideBadOnes, message } from "../support/sent-message-repository-contract.ts";
import type { SentMessageStore } from "../support/sent-message-repository-contract.ts";
import { createOperateTestRuntime, migrateOperateDatabase, resetOperateDatabase } from "./postgresql-operate-test-support.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("the sent Messages require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const runtime = createOperateTestRuntime(baseUrl, "operate-sent-messages");
  before(async () => { await migrateOperateDatabase(baseUrl); });
  beforeEach(async () => { await resetOperateDatabase(runtime); });
  after(async () => {
    await resetOperateDatabase(runtime);
    await runtime.close();
  });

  const table = "bpmn_platform.operate_sent_commands";
  const ask = async (text: string, ...values: (string | number)[]) =>
    (await runtime.query({ text, values: values.map((value) => typeof value === "string" ? Buffer.from(value, "utf8") : value) })).rows;
  const store: SentMessageStore = {
    repository: new PostgresqlSentMessageRepository(runtime),
    age: async (id, ms) => { await ask(`UPDATE ${table} SET sent_at_epoch_ms = sent_at_epoch_ms - $2::bigint, asks_at_epoch_ms = asks_at_epoch_ms - $2::bigint WHERE command_id = $1`, id, ms); },
    turnIn: async (id) => Number((await ask(`SELECT (asks_at_epoch_ms - extract(epoch FROM clock_timestamp()) * 1000)::bigint::text AS turn FROM ${table} WHERE command_id = $1`, id))[0]?.turn),
    texts: async () => JSON.stringify((await ask(`SELECT value_names_json, result_json FROM ${table}`))),
    damage: async (id) => { await ask(`UPDATE ${table} SET result_json = '{"kind":"undecided"}' WHERE command_id = $1`, id); },
  };

  test("one identifier has one Message and one answer, the first", async () => { await exerciseOneAnswerEach(store); });
  test("the recovery gets what has no answer when its turn has come", async () => { await exerciseTurns(store); });
  test("every Message is asked for within three steps, however the engine treats ten others", async () => { await exerciseTurnsBesideBadOnes(store); });
  test("a damaged row fails whoever asks for it alone", async () => { await exerciseDamage(store); });
  test("the Messages sent last come first, page by page", async () => { await exerciseNewest(store); });
  test("a Signal is none of the Messages", async () => { await exerciseKinds(store, new PostgresqlSentSignalRepository(runtime)); });
  test("a text is stored up to what a request can carry, and none beyond", async () => { await exerciseBounds(store); });

  test("the recovery Workers are told of open Messages and Signals once the turn of one has come, and of no answered one", async () => {
    const candidates = new PostgresqlOperateRecoveryCandidateSource(runtime);
    const listed = async () => (await candidates.listCandidateKeys(OperatePostgresqlRecoveryFamily.SentMessages, 10)).map((key) => Buffer.from(key).toString());
    for (const id of ["open", "answered"]) await store.repository.take(message(id));
    await store.repository.answer("answered", "ab".repeat(32), { kind: "noReceiver" });
    assert.deepEqual(await listed(), []);
    await store.age("answered", 60_000);
    assert.deepEqual(await listed(), []);
    await store.age("open", 60_000);
    assert.deepEqual(await listed(), ["messages"]);
    await store.repository.takeDue(1);
    assert.deepEqual(await listed(), []);
    const signals = new PostgresqlSentSignalRepository(runtime);
    await signals.take({ ...message("a Signal"), businessKey: null, receivers: null });
    await store.age("a Signal", 60_000);
    assert.deepEqual(await listed(), ["messages"], "a Signal wakes them too");
    await signals.takeDue(1);
    assert.deepEqual(await listed(), []);
  });

  test("an answer that names an instance is stored with the one that hosts it, with which the Message goes later", async () => {
    const answers = {
      delivered: { kind: "delivered", instance: { processInstanceId: "part", hostingProcessInstanceId: "whole" } },
      untold: { kind: "delivered", instance: { processInstanceId: "part", hostingProcessInstanceId: null } },
      unsure: { kind: "mayHaveBeenDelivered", instance: null },
      nobody: { kind: "noReceiver" },
    } as const;
    for (const [id, answer] of Object.entries(answers)) {
      await store.repository.take(message(id));
      await store.repository.answer(id, "ab".repeat(32), answer);
    }
    const named = await ask(`SELECT convert_from(command_id, 'UTF8') AS id, convert_from(named_process_instance_id, 'UTF8') AS named FROM ${table} ORDER BY command_id`);
    assert.deepEqual(named, [{ id: "delivered", named: "whole" }, { id: "nobody", named: null }, { id: "unsure", named: null }, { id: "untold", named: null }]);
  });

  test("neither a Message nor the recovery goes through the others, however many there are", async () => {
    // The Signals were sent after all seeded Messages, so a list that went by the time alone would pass them one by one.
    const [answered, open, signals] = [100_000, 10_000, 50_000];
    for (const [from, to, ended, kind] of [
      [1, answered, true, "message"], [answered + 1, answered + open, false, "message"], [answered + open + 1, answered + open + signals, true, "signal"],
    ] as const) {
      await seedInPortions({ first: from, last: to }, async (first, last) => {
        await runtime.query({
          text: `
            INSERT INTO ${table} (kind, command_id, actor_id, sent_at_epoch_ms, asks_at_epoch_ms, content_sha256, engine_sha256, name, receivers, value_names_json, result_json, answered_at_epoch_ms)
            SELECT $4::text, convert_to('seeded ' || number, 'UTF8'), 'shop'::bytea, 1700000000000 + number, 1700000030000 + number, repeat('ab', 32), repeat('12', 32), 'paid'::bytea, CASE WHEN $4 = 'message' THEN 'waiting' END, '{}',
              CASE WHEN $3 THEN '{"kind":"noReceiver"}' END, CASE WHEN $3 THEN 1700000001000 + number END
            FROM generate_series($1::bigint, $2::bigint) AS number
          `,
          values: [first, last, ended, kind],
        });
      });
    }
    await runtime.query({ text: `ANALYZE ${table}` });
    assert.deepEqual(await ask(`SELECT count(*)::integer AS rows, count(answered_at_epoch_ms)::integer AS answered FROM ${table} GROUP BY kind ORDER BY kind`),
      [{ rows: answered + open, answered }, { rows: signals, answered: signals }]);

    const asked: PostgresqlQuery[] = [];
    const watched = new PostgresqlSentMessageRepository({
      query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { asked.push(query); return await runtime.query<Row>(query); },
    });
    const one = await watched.take(message("one more"));
    assert.equal(one.result, null);
    await watched.answer("one more", one.contentSha256, { kind: "noReceiver" });
    assert.equal(asked.length, 2, "a Message costs two statements");
    await watched.find("one more");
    assert.equal((await watched.takeDue(50)).length, 50);
    const sendings = asked.length;
    const page = await watched.newest(50, null);
    assert.equal((await watched.newest(50, page.next)).sent.length, 50);
    await watched.newest(50, { sentAtEpochMs: 1_700_000_000_000 + 50_000, commandId: "seeded 50000" });
    for (const [index, query] of asked.entries()) {
      const { rows } = await runtime.query<{ "QUERY PLAN": unknown }>({ ...query, text: `EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) ${query.text}` });
      const plan = JSON.stringify(rows[0]?.["QUERY PLAN"]);
      assert.doesNotMatch(plan, /"Seq Scan"/u, query.text);
      assert.doesNotMatch(plan, /"Actual Rows":(?:[1-9]\d{3,})/u, query.text);
      if (index < sendings) continue;
      const blocks = Number(/"Shared Hit Blocks":(\d+),"Shared Read Blocks":(\d+)/u.exec(plan)?.slice(1).reduce((sum, each) => sum + Number(each), 0));
      assert.ok(blocks <= 100, `a page of the list goes through ${String(blocks)} blocks: ${query.text}`);
      assert.doesNotMatch(plan, /"Node Type":"Sort"/u, query.text);
    }
  });
}
