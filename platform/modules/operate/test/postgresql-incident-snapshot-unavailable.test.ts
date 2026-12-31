import assert from "node:assert/strict";
import { test } from "node:test";

import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import {
  IncidentSnapshotUnavailableError,
  PostgresqlIncidentSnapshotReader,
} from "@bpmn-lean/platform-operate";

test("tells a snapshot the database does not offer from one that cannot be read", async () => {
  const reported: string[] = [];
  const read = async (rows: readonly unknown[]) =>
    await new PostgresqlIncidentSnapshotReader({
      runtime: { query: async () => ({ rows }) } as never,
      maxAgeMs: 1_000,
      maxIncidentsPerProcess: 10, shownEntries: 10, reportUnread: ({ diagnosis }) => { reported.push(diagnosis); },
    }).read();
  for (const [rows, caused] of [[[], false], [[{ has_begun: false }], false], [[{ has_begun: true }], true]] as const) {
    await assert.rejects(read(rows), (error: unknown) => {
      assert.ok(error instanceof IncidentSnapshotUnavailableError);
      assert.equal(error.cause !== undefined, caused);
      return true;
    });
  }
  assert.deepEqual(reported, [FailureDiagnosis.NothingReadYet], "only a database that no Worker has begun with");
});
