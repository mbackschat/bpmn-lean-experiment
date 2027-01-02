/** When the page of an instance asks recovery for a new reading, and that nobody waits for the asking. */
import assert from "node:assert/strict";
import { test } from "node:test";
import { setImmediate as turn } from "node:timers/promises";

import type { PostgresqlQuery } from "@bpmn-lean/platform-postgresql-runtime";
import { isReadingWanted, PostgresqlExecutionProjectionReader, PostgresqlReadingWishes } from "@bpmn-lean/platform-operate";
import type { InstanceOfRead } from "@bpmn-lean/platform-operate";

import { registration } from "./execution-publication-fixture.ts";

const maxAgeMs = 30_000;
/** An open instance that was read 40 seconds ago and never wished for. */
const old: InstanceOfRead = {
  observation: "active", status: "healthy", isUnknownToEngine: false, confirmedAtEpochMs: 60_000, wishedAtEpochMs: null, nowEpochMs: 100_000,
};

test("a reading is wished for where the page has none that is current, or soon will have none", () => {
  const wanted = (changed: Partial<InstanceOfRead>, isAnswered = false) => isReadingWanted({ ...old, ...changed }, isAnswered, maxAgeMs);
  assert.deepEqual({
    old: wanted({}),
    unread: wanted({ status: null, confirmedAtEpochMs: null }),
    "not whole": wanted({ confirmedAtEpochMs: null }),
    "engine did not answer": wanted({ status: "unavailable" }),
    "observation indeterminate": wanted({ observation: "indeterminate" }),
    "answered, past half of the age": wanted({ confirmedAtEpochMs: 84_999 }, true),
    "answered and young": wanted({ confirmedAtEpochMs: 85_000 }, true),
    closed: wanted({ observation: "closed" }),
    released: wanted({ status: "released" }),
    "ended outside": wanted({ status: "endedOutside" }),
    gap: wanted({ status: "gap" }),
    "unknown to the engine": wanted({ isUnknownToEngine: true }),
    "wished for": wanted({ wishedAtEpochMs: 60_001 }),
    "wished for, unread": wanted({ confirmedAtEpochMs: null, wishedAtEpochMs: 60_001 }),
    "wish fulfilled": wanted({ wishedAtEpochMs: 60_000 }),
    "wish passed": wanted({ confirmedAtEpochMs: 1, wishedAtEpochMs: 40_000 }),
  }, {
    old: true, unread: true, "not whole": true, "engine did not answer": true, "observation indeterminate": true,
    "answered, past half of the age": true, "answered and young": false,
    closed: false, released: false, "ended outside": false, gap: false, "unknown to the engine": false,
    "wished for": false, "wished for, unread": false, "wish fulfilled": true, "wish passed": true,
  });
});

test("the page wishes for what it could not show by the time of its own statement, but not for what is damaged or absent", async () => {
  const { instance, locator } = registration;
  const unread = {
    now_epoch_ms: "1000", population_head: "1", registration_count: "1", lost_records: "0", registration_ordinal: "1", population_ordinal: "1",
    process_instance_id: Buffer.from(instance.processInstanceId), process_id: Buffer.from(instance.definition.processId), definition_version: "1",
    source_sha256: instance.definition.source.sha256, public_identity_json: JSON.stringify(instance), process_locator: Buffer.from(locator),
    observation: "active", is_unknown_to_engine: false, wished_at_epoch_ms: null, identity_json: null, status: null, head_revision: null,
    producer_head_revision: null, current_json: null, confirmed_at_epoch_ms: null, current_process_status: null, current_stopped: null,
    execution_gaps: [], export_size: ["0", "0", "0"], export_records: "0", occurrence_identity_json: null, occurrence_status: null, occurrence_head_revision: null,
    occurrence_producer_head_revision: null, occurrence_open_count: "0", lies_around: null,
    from_revision: null, through_revision: null, command_id: null, batch_json: null, revision: null, batch_from_revision: null, record_json: null,
  };
  for (const [name, changed, kind, asked] of [
    ["unread", {}, "unavailable", [[instance.processInstanceId, 1_000]]],
    ["closed", { observation: "closed" }, "unavailable", []],
    ["wished for", { wished_at_epoch_ms: "999" }, "unavailable", []],
    ["damaged", { definition_version: "2" }, "unavailable", []],
    ["absent", { registration_ordinal: null }, "notFound", []],
  ] as const) {
    const wishes: unknown[] = [];
    const reader = new PostgresqlExecutionProjectionReader({
      runtime: { query: async () => ({ rows: [{ ...unread, ...changed }] }) } as never, maxAgeMs,
      wishes: { ask: (...wish) => { wishes.push(wish); } },
    });
    assert.deepEqual([(await reader.page(instance.processInstanceId, { afterRevision: 0 })).kind, wishes], [kind, asked], name);
    wishes.length = 0;
    assert.deepEqual([(await reader.export(instance.processInstanceId)).kind, wishes], [kind, asked], `${name}, exported`);
  }
});

/** A database that answers each statement only when told so. */
function slowDatabase() {
  const asked: { query: PostgresqlQuery; answer: () => void; fail: (error: unknown) => void }[] = [];
  const failures: unknown[] = [];
  const wishes = new PostgresqlReadingWishes({
    runtime: { query: (query: PostgresqlQuery) => new Promise((resolve, reject) => { asked.push({ query, answer: () => { resolve({ rows: [], rowCount: 0 } as never); }, fail: reject }); }) },
    reportFailure: (error) => { failures.push(error); },
  });
  const ids = (index: number) => (asked[index]!.query.values![0] as Buffer[]).map(String);
  return { asked, failures, wishes, ids };
}

test("one statement is under way at a time, and what is asked for meanwhile is written together after it", async () => {
  const { asked, failures, wishes, ids } = slowDatabase();
  wishes.ask("a", 1);
  for (const [id, at] of [["b", 2], ["a", 3], ["b", 4]] as const) wishes.ask(id, at);
  await turn();
  assert.deepEqual([asked.length, ids(0)], [1, ["a"]]);
  asked[0]!.answer();
  await turn();
  assert.deepEqual([asked.length, asked[1]!.query.values], [2, undefined], "the passed ones are deleted");
  asked[1]!.answer();
  await turn();
  assert.deepEqual([asked.length, ids(2), asked[2]!.query.values![1]], [3, ["b", "a"], [4, 3]]);
  asked[2]!.answer();
  await turn();
  asked[3]!.answer();
  await turn();
  assert.deepEqual([asked.length, failures], [4, []]);
});

test("a write that fails is reported and forgotten, and one more than 1,000 instances wait for it", async () => {
  const { asked, failures, wishes, ids } = slowDatabase();
  wishes.ask("first", 1);
  for (let index = 0; index < 1_001; index += 1) wishes.ask(`waiting-${String(index)}`, 2);
  wishes.ask("waiting-0", 3);
  const failure = new Error("no answer");
  asked[0]!.fail(failure);
  await turn();
  assert.deepEqual([failures, asked.length, ids(1).length, (asked[1]!.query.values![1] as number[])[0]], [[failure], 2, 1_000, 3]);
});

test("closing waits for the statement under way and lets no other begin", async () => {
  const { asked, failures, wishes } = slowDatabase();
  wishes.ask("a", 1);
  wishes.ask("b", 1);
  let isClosed = false;
  const closing = wishes.close().then(() => { isClosed = true; });
  wishes.ask("c", 1);
  await turn();
  assert.equal(isClosed, false);
  asked[0]!.answer();
  await turn();
  asked[1]!.answer();
  await closing;
  assert.deepEqual([asked.length, failures], [2, []]);
});
