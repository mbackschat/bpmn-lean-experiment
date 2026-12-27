import assert from "node:assert/strict";
import { test } from "node:test";

import {
  platformPostgresqlSuites,
  platformPostgresqlSuiteTimeoutMs,
  runEverySuite,
} from "./run-platform-postgresql-suites.ts";

test("isolates all ten reuse-only PostgreSQL package suites behind one bounded driver", () => {
  assert.equal(platformPostgresqlSuiteTimeoutMs, 60_000);
  assert.deepEqual(
    platformPostgresqlSuites.map(({ packageName }) => packageName),
    [
      "@bpmn-lean/platform-postgresql-runtime",
      "@bpmn-lean/platform-artifact-store",
      "@bpmn-lean/platform-definitions",
      "@bpmn-lean/platform-operate",
      "@bpmn-lean/platform-work",
      "@bpmn-lean/platform-audit",
      "@bpmn-lean/platform-recovery-runtime",
      "@bpmn-lean/platform-postgresql-migrate",
      "@bpmn-lean/platform-recovery-worker",
      "@bpmn-lean/platform-server",
    ],
  );
  assert.equal(new Set(platformPostgresqlSuites.map(({ label }) => label)).size, 10);
});

test("runs every suite behind a failed one and then fails with all of their reasons", async () => {
  const ran: string[] = [];
  await assert.rejects(runEverySuite(["first", "second", "third"], async (suite) => {
    ran.push(suite);
    if (suite !== "second") throw new Error(`${suite} failed`);
  }), /^Error: first failed\nthird failed$/u);
  assert.deepEqual(ran, ["first", "second", "third"]);
  await runEverySuite(["first"], async () => undefined);
});
