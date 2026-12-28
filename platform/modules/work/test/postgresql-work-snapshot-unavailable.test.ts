import assert from "node:assert/strict";
import { test } from "node:test";

import {
  WorkSnapshotUnavailableError,
  PostgresqlWorkSnapshotReader,
} from "@bpmn-lean/platform-work";

test("tells a snapshot the database does not offer from one that cannot be read", async () => {
  const read = async (rows: readonly unknown[]) =>
    await new PostgresqlWorkSnapshotReader({
      runtime: { query: async () => ({ rows }) } as never,
      maxAgeMs: 1_000,
      maxProcesses: 10,
      maxTasks: 10,
    }).read();
  for (const [rows, caused] of [[[], false], [[{ valid: false }], false], [[{ valid: true }], true]] as const) {
    await assert.rejects(read(rows), (error: unknown) => {
      assert.ok(error instanceof WorkSnapshotUnavailableError);
      assert.equal(error.cause !== undefined, caused);
      return true;
    });
  }
});

test("names the ceiling that keeps the list back, but not while the engine answers nobody or the entries are not sure", async () => {
  const within = { valid: false, sound: true, engine_answers: true, open_registration_count: "10", task_count: "10" };
  const instances = { counted: "openInstances", limit: 10 };
  for (const [over, ceiling, damaged] of [
    [{}, null, false],
    [{ open_registration_count: "11" }, instances, false],
    [{ open_registration_count: "11", sound: false }, instances, false],
    [{ open_registration_count: "11", sound: null, task_count: null }, instances, false],
    [{ open_registration_count: "11", sound: false, engine_answers: false }, null, false],
    [{ task_count: "11" }, { counted: "entries", limit: 10 }, false],
    [{ task_count: "11", sound: false }, null, false],
    [{ open_registration_count: "many" }, null, true],
  ] as const) {
    const reader = new PostgresqlWorkSnapshotReader({
      runtime: { query: async () => ({ rows: [{ ...within, ...over }] }) } as never,
      maxAgeMs: 1_000, maxProcesses: 10, maxTasks: 10,
    });
    await assert.rejects(reader.read(), (error: unknown) => {
      assert.ok(error instanceof WorkSnapshotUnavailableError);
      assert.deepEqual([error.ceiling, error.cause !== undefined], [ceiling, damaged], JSON.stringify(over));
      return true;
    });
  }
});
