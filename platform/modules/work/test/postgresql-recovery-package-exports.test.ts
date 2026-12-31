import assert from "node:assert/strict";
import { test } from "node:test";

import {
  ExactCurrentWorkTaskReader,
  PostgresqlOpenTasks,
  PostgresqlWorkAuditRecoveryStep,
  PostgresqlWorkSnapshotReader,
  PostgresqlWorkSnapshotService,
} from "@bpmn-lean/platform-work";

test("exports the shared Work recovery composition boundary", () => {
  assert.equal(typeof ExactCurrentWorkTaskReader, "function");
  assert.equal(typeof PostgresqlWorkAuditRecoveryStep, "function");
  assert.equal(typeof PostgresqlOpenTasks, "function");
  assert.equal(typeof PostgresqlWorkSnapshotReader, "function");
  assert.equal(typeof PostgresqlWorkSnapshotService, "function");
});
