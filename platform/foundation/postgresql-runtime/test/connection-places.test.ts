import assert from "node:assert/strict";
import { test } from "node:test";
import { setTimeout as pause } from "node:timers/promises";

import { ConnectionUse, connectionsFor, NoConnectionFreeError } from "../dist/connection-places.js";
import { createPostgresqlRuntimeWithPool } from "../dist/postgresql-runtime.js";
import { SharedReading } from "../dist/shared-reading.js";

/** A database with as many connections as are asked for, each of whose answers comes when the test says so. */
function silentDatabase(waitMs = 5_000, connect: () => Promise<void> = async () => undefined) {
  const asked: string[] = [];
  const answers = new Map<string, () => void>();
  let taken = 0;
  const runtime = createPostgresqlRuntimeWithPool({
    connect: async () => {
      await connect();
      taken += 1;
      return {
        query: async (text) => {
          asked.push(text);
          await new Promise<void>((resolve) => { answers.set(text, resolve); });
          return { rows: [], rowCount: 0 };
        },
        release: () => { taken -= 1; }, on: () => undefined, off: () => undefined,
      };
    },
    end: async () => undefined,
  }, { readingPlaces: { looks: 2, sharedReadings: 1 }, connectionTimeoutMs: waitMs });
  return {
    runtime, asked, taken: () => taken,
    ask: (use: ConnectionUse, text: string) => connectionsFor(use, async () => await runtime.query({ text })),
    answer: async (text: string) => { answers.get(text)!(); await pause(0); },
  };
}

test("looks have so many connections at the same time, the next one in turn, and an action never waits for them", async () => {
  const { ask, asked, answer } = silentDatabase();
  const looks = ["look 1", "look 2", "look 3", "look 4"].map(async (text) => await ask(ConnectionUse.Look, text));
  await pause(0);
  assert.deepEqual(asked, ["look 1", "look 2"]);
  const actions = ["action 1", "action 2", "action 3"].map(async (text) => await ask(ConnectionUse.Action, text));
  await pause(0);
  assert.deepEqual(asked.slice(2), ["action 1", "action 2", "action 3"]);
  for (const text of ["look 2", "look 3", "look 1", "look 4", "action 1", "action 2", "action 3"]) await answer(text);
  await Promise.all([...looks, ...actions]);
  assert.deepEqual(asked.slice(5), ["look 3", "look 4"]);
});

test("who does not say what a connection is for counts as a look, so that no new way of reading has more", async () => {
  const { runtime, ask, asked, answer } = silentDatabase();
  const others = [runtime.query({ text: "look 1" }), runtime.transaction(async (session) => await session.query({ text: "look 2" }))];
  await pause(0);
  await answer("BEGIN ISOLATION LEVEL READ COMMITTED");
  const late = ask(ConnectionUse.Look, "look 3");
  await pause(0);
  assert.deepEqual(asked, ["look 1", "BEGIN ISOLATION LEVEL READ COMMITTED", "look 2"]);
  for (const text of ["look 1", "look 2", "COMMIT", "look 3"]) await answer(text);
  await Promise.all([...others, late]);
});

test("what one look reads for everybody has a connection of its own, whichever look begins it", async () => {
  const { runtime, ask, asked, answer } = silentDatabase();
  const shared = new SharedReading(async () => (await runtime.query({ text: "for everybody" })).rowCount, 1_000);
  const slow = [ask(ConnectionUse.Look, "look 1"), ask(ConnectionUse.Look, "look 2")];
  const look = connectionsFor(ConnectionUse.Look, async () => await shared.look());
  await pause(0);
  assert.deepEqual(asked, ["look 1", "look 2", "for everybody"]);
  for (const text of ["for everybody", "look 1", "look 2"]) await answer(text);
  assert.deepEqual([(await look).value, (await Promise.all(slow)).length], [0, 2]);
});

test("a look that got no connection in time is told so, and its place in the line goes to the next one", { timeout: 5_000 }, async () => {
  const { ask, asked, answer } = silentDatabase(30);
  const slow = [ask(ConnectionUse.Look, "look 1"), ask(ConnectionUse.Look, "look 2")];
  await assert.rejects(ask(ConnectionUse.Look, "look 3"), (error) => error instanceof NoConnectionFreeError && /30 ms/u.test(error.message));
  const next = ask(ConnectionUse.Look, "look 4");
  await answer("look 1");
  await pause(0);
  assert.deepEqual(asked, ["look 1", "look 2", "look 4"]);
  for (const text of ["look 2", "look 4"]) await answer(text);
  await Promise.all([...slow, next]);
});

test("a look waits no longer than that either where actions have all connections, and one that comes later is given back", { timeout: 5_000 }, async () => {
  let give = (): void => undefined;
  const given = new Promise<void>((resolve) => { give = resolve; });
  const { ask, asked, taken } = silentDatabase(30, async () => { await given; });
  await assert.rejects(ask(ConnectionUse.Look, "look 1"), NoConnectionFreeError);
  give();
  await pause(0);
  assert.deepEqual([asked, taken()], [[], 0]);
});

test("a connection that could not be made, and a look that fails, give their place back", async () => {
  let isDown = true;
  const { ask, asked, answer } = silentDatabase(5_000, async () => { if (isDown) throw new Error("the database is down"); });
  for (let times = 0; times < 5; times += 1) await assert.rejects(ask(ConnectionUse.Look, "look"), /is down/u);
  isDown = false;
  const look = ask(ConnectionUse.Look, "look");
  await pause(0);
  await answer("look");
  await look;
  assert.deepEqual(asked, ["look"]);
});

test("a look that asks for a second connection while it holds one does not wait for itself", async () => {
  const { runtime, asked, answer } = silentDatabase();
  const nested = ["1", "2"].map(async (number) => await connectionsFor(ConnectionUse.Look, async () => await runtime.withDedicatedSession(async () => await runtime.query({ text: `within ${number}` }))));
  await pause(0);
  assert.deepEqual(asked, ["within 1", "within 2"]);
  for (const text of asked) await answer(text);
  await Promise.all(nested);
});

test("without places every connection is there for everything", async () => {
  const asked: string[] = [];
  const runtime = createPostgresqlRuntimeWithPool({
    connect: async () => ({ query: async (text) => { asked.push(text); return await new Promise(() => undefined); }, release: () => undefined, on: () => undefined, off: () => undefined }),
    end: async () => undefined,
  });
  for (let number = 0; number < 20; number += 1) void runtime.query({ text: "SELECT" });
  await pause(0);
  assert.equal(asked.length, 20);
});
