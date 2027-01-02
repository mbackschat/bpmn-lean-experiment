import assert from "node:assert/strict";
import { EventEmitter } from "node:events";
import { test } from "node:test";

import { createPostgresqlRuntimeWithPool, mostKeptPlans } from "../dist/postgresql-runtime.js";

test("rolls back a failed READ COMMITTED transaction and always releases its session", async () => {
  const events: string[] = [];
  const runtime = createPostgresqlRuntimeWithPool({
    connect: async () => ({
      query: async (text) => {
        events.push(text);
        return { rows: [], rowCount: null };
      },
      release: () => events.push("RELEASE"),
      on: () => undefined,
      off: () => undefined,
    }),
    end: async () => undefined,
  });

  await assert.rejects(
    runtime.transaction(async (session) => {
      await session.query({ text: "SELECT work" });
      throw new Error("work failed");
    }),
    /work failed/u,
  );
  assert.deepEqual(events, [
    "BEGIN ISOLATION LEVEL READ COMMITTED",
    "SELECT work",
    "ROLLBACK",
    "RELEASE",
  ]);
});

test("rejects a database clock value that is not an exact safe integer", async () => {
  const runtime = createPostgresqlRuntimeWithPool({
    connect: async () => ({
      query: async () => ({
        rows: [{ epoch_ms: "123-invalid" }],
        rowCount: 1,
      }),
      release: () => undefined,
      on: () => undefined,
      off: () => undefined,
    }),
    end: async () => undefined,
  });

  await assert.rejects(
    runtime.databaseClockEpochMs(),
    /did not return a safe epoch millisecond/u,
  );
});

test("a connection that left a query without an answer is asked nothing more and thrown away, and one whose query was refused is kept", async () => {
  const refused = Object.assign(new Error("duplicate key"), { code: "23505" });
  const timeout = new Error("Query read timeout");
  const broken = Object.assign(new Error("write EPIPE"), { code: "EPIPE" });
  const readOnly = Object.assign(new Error("cannot execute INSERT in a read-only transaction"), { code: "25006" });
  const outdated = Object.assign(new Error("cached plan must not change result type"), { code: "0A000" });
  const ended = Object.assign(new Error("terminating connection due to administrator command"), { code: "57P01" });
  for (const [failure, asked, thrownAway] of [
    [refused, ["BEGIN", "SELECT", "ROLLBACK"], undefined], [timeout, ["BEGIN", "SELECT"], timeout], [broken, ["BEGIN", "SELECT"], broken],
    [ended, ["BEGIN", "SELECT"], ended],
    [readOnly, ["BEGIN", "SELECT"], readOnly],
    [outdated, ["BEGIN", "SELECT"], outdated],
  ] as const) {
    const texts: string[] = [];
    const released: unknown[] = [];
    const client = Object.assign(new EventEmitter(), {
      query: async (text: string) => {
        texts.push(text.split(" ")[0]!);
        if (text.startsWith("SELECT")) throw failure;
        return { rows: [], rowCount: null };
      },
      release: (error?: Error) => { released.push(error); },
    });
    const runtime = createPostgresqlRuntimeWithPool({
      connect: async () => client, end: async () => undefined,
    });
    await assert.rejects(runtime.transaction(async (session) => { await session.query({ text: "SELECT work" }); }), (error) => error === failure);
    assert.deepEqual([texts, released], [asked, [thrownAway]], failure.message);
    await assert.rejects(runtime.query({ text: "SELECT work" }), (error) => error === failure);
    assert.deepEqual([texts.slice(asked.length), released], [["SELECT"], [thrownAway, thrownAway]], `${failure.message}, by itself`);
  }
});

test("a connection that is cut while a transaction does other work fails the transaction with the cause, and not the process", async () => {
  const cut = Object.assign(new Error("terminating connection due to idle-in-transaction timeout"), { code: "25P03" });
  const client = Object.assign(new EventEmitter(), {
    ended: false,
    released: 0,
    query: async () => {
      if (client.ended) throw new Error("Client has encountered a connection error and is not queryable");
      return { rows: [], rowCount: null };
    },
    release: () => { client.released += 1; },
  });
  const runtime = createPostgresqlRuntimeWithPool({
    connect: async () => client, end: async () => undefined,
  });
  await assert.rejects(runtime.transaction(async (session) => {
    await session.query({ text: "SELECT work" });
    client.ended = true;
    // The driver tells an error between two queries as an event, which ends a process where nobody listens.
    client.emit("error", cut);
    client.emit("error", new Error("Connection terminated unexpectedly"));
    await session.query({ text: "SELECT more" });
  }), (error: unknown) => error === cut);
  assert.equal(client.released, 1);
  assert.equal(client.listenerCount("error"), 0, "the pool listens to it again");
});

test("a statement with one text keeps its plan under one name, and what has no plan, needs a new one or holds several statements does not", async () => {
  const { runtime, asked } = named({ keepsPlans: true });
  await runtime.transaction(async (session) => {
    await session.query({ text: "SET LOCAL lock_timeout = 1" });
    await session.query({ text: "SELECT $1", values: [1] });
    await session.query({ text: "\n  UPDATE one SET two = $1", values: [1] });
    await session.query({ text: "SELECT $1", values: [2] });
    await session.query({ text: "SELECT 3", plannedAnew: true });
    await session.query({ text: "DELETE FROM one; DELETE FROM two" });
  });
  await runtime.query({ text: "SELECT $1", values: [3] });
  const [first, second] = [asked[2]!.name, asked[3]!.name];
  assert.ok(first !== undefined && second !== undefined && first !== second);
  assert.deepEqual(asked.map(({ name, values }) => [name, values]), [
    [undefined, []], [undefined, []], [first, [1]], [second, [1]], [first, [2]], [undefined, []], [undefined, []], [undefined, []], [first, [3]],
  ]);
});

test("no plan is kept where it was not asked for", async () => {
  const { runtime, asked } = named({});
  await runtime.query({ text: "SELECT $1", values: [1] });
  assert.deepEqual(asked, [{ name: undefined, text: "SELECT $1", values: [1] }]);
});

test("texts beyond the limit are planned anew, so that one that changes each time cannot fill the database's memory, and those before it stay kept", async () => {
  const { runtime, asked } = named({ keepsPlans: true });
  for (let number = 0; number <= mostKeptPlans; number += 1) await runtime.query({ text: `SELECT ${String(number)}` });
  await runtime.query({ text: "SELECT 0" });
  assert.equal(new Set(asked.slice(0, mostKeptPlans).map(({ name }) => name)).size, mostKeptPlans);
  assert.deepEqual(asked.slice(mostKeptPlans).map(({ name }) => name), [undefined, asked[0]!.name]);
});

/** A connection that answers everything and remembers under which name it was asked. */
function named(options: Readonly<{ keepsPlans?: boolean }>) {
  const asked: { name: string | undefined; text: string; values: unknown[] }[] = [];
  const runtime = createPostgresqlRuntimeWithPool({
    connect: async () => ({
      query: async (text, values = [], name) => { asked.push({ name, text, values }); return { rows: [], rowCount: null }; },
      release: () => undefined, on: () => undefined, off: () => undefined,
    }),
    end: async () => undefined,
  }, options);
  return { runtime, asked };
}
