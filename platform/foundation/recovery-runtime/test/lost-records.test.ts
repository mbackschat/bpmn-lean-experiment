import assert from "node:assert/strict";
import { test } from "node:test";

import type { PostgresqlQuery } from "@bpmn-lean/platform-postgresql-runtime";
import { LostRecords } from "@bpmn-lean/platform-recovery-runtime";

/** 25 registrations there ever were, counted ten at a time. `meanwhile` happens before each statement, whose number it gets. */
function counting(meanwhile: (statement: number, store: Readonly<{ remove: (ordinal: number, isSettled: boolean) => void }>) => void = () => undefined) {
  const registered = new Set(Array.from({ length: 25 }, (_, index) => index + 1));
  let [settled, statements, now] = [0, 0, 0];
  const store = {
    remove: (ordinal: number, isSettled: boolean) => {
      assert.ok(registered.delete(ordinal));
      if (isSettled) settled += 1;
    },
  };
  const query = async ({ text, values }: PostgresqlQuery) => {
    statements += 1;
    meanwhile(statements, store);
    if (!text.includes("population_ordinal")) return { rows: [{ population_head: "25", settled_losses: String(settled) }], rowCount: 1 };
    const [from, through] = values as readonly [number, number];
    return { rows: [{ registered: String([...registered].filter((ordinal) => ordinal > from && ordinal <= through).length) }], rowCount: 1 };
  };
  const lost = new LostRecords({ runtime: { query } as never, registrations: "registrations", control: "control", countedAtOnce: 10, now: () => now });
  return { lost, store, pass: (ms: number) => { now += ms; }, statements: () => statements };
}

test("the lost records are counted in parts, for everybody at once and again after ten minutes, and none that was deleted on purpose", async () => {
  const { lost, store, pass, statements } = counting();
  assert.deepEqual(await Promise.all([lost.read(), lost.read()]), [0, 0]);
  assert.equal(statements(), 4, "the head and three parts");
  store.remove(3, false);
  store.remove(25, false);
  store.remove(14, true);
  pass(599_999);
  assert.equal(await lost.read(), 0);
  assert.equal(statements(), 4);
  pass(1);
  assert.equal(await lost.read(), 0, "nobody waits for a later count");
  await new Promise(setImmediate);
  assert.equal(await lost.read(), 2);
  assert.equal(statements(), 9);
});

test("whatever is deleted on purpose while the records are counted, none is told as lost for it", async () => {
  for (let statement = 1; statement <= 5; statement += 1) {
    for (const ordinal of [1, 12, 25]) {
      const { lost } = counting((number, store) => {
        // One is lost before, so that the last statement is sent at all.
        if (number === 1) store.remove(7, false);
        if (number === statement) store.remove(ordinal, true);
      });
      const told = await lost.read();
      assert.ok(told <= 1, `${String(ordinal)} before statement ${String(statement)}`);
    }
  }
});

test("a count that fails is made again by the next look, and the last one stands until then", async () => {
  let fails = true;
  const { lost, store, pass } = counting(() => { if (fails) throw new Error("the database is away"); });
  await assert.rejects(lost.read(), /away/u);
  fails = false;
  assert.equal(await lost.read(), 0);
  store.remove(3, false);
  pass(600_000);
  fails = true;
  assert.equal(await lost.read(), 0);
  await new Promise(setImmediate);
  fails = false;
  assert.equal(await lost.read(), 0);
  await new Promise(setImmediate);
  assert.equal(await lost.read(), 1);
});
