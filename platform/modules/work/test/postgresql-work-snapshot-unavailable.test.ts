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
