import assert from "node:assert/strict";
import { test } from "node:test";

import {
  IncidentSnapshotUnavailableError,
  PostgresqlIncidentSnapshotReader,
} from "@bpmn-lean/platform-operate";

test("tells a snapshot the database does not offer from one that cannot be read", async () => {
  const read = async (rows: readonly unknown[]) =>
    await new PostgresqlIncidentSnapshotReader({
      runtime: { query: async () => ({ rows }) } as never,
      maxAgeMs: 1_000,
      maxIncidentsPerProcess: 10, shownEntries: 10, reportUnread: () => assert.fail("no instance is told of"),
    }).read();
  for (const [rows, caused] of [[[], false], [[{ served_generation: null }], false], [[{ served_generation: "1" }], true]] as const) {
    await assert.rejects(read(rows), (error: unknown) => {
      assert.ok(error instanceof IncidentSnapshotUnavailableError);
      assert.equal(error.cause !== undefined, caused);
      return true;
    });
  }
});
