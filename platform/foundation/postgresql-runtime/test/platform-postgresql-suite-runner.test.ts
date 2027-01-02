import assert from "node:assert/strict";
import { test } from "node:test";

import {
  platformPostgresqlSuiteBudgetMs,
  platformPostgresqlSuites,
  platformPostgresqlSuiteTimeoutMs,
  runEverySuite,
  suiteBudgetWarning,
} from "./run-platform-postgresql-suites.ts";

test("isolates all twelve reuse-only PostgreSQL suites behind one bounded driver", () => {
  assert.deepEqual(
    platformPostgresqlSuites.map(({ packageName, script }) => script === undefined ? packageName : `${packageName} ${script}`),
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
      "@bpmn-lean/platform-recovery-worker test:postgresql:readings:built",
      "@bpmn-lean/platform-recovery-worker test:postgresql:lists:built",
      "@bpmn-lean/platform-server",
    ],
  );
  assert.equal(new Set(platformPostgresqlSuites.map(({ label }) => label)).size, 12);
});

test("a suite past its 60 seconds is told as a missed time budget, and one past half again as much is ended", () => {
  assert.deepEqual([platformPostgresqlSuiteBudgetMs, platformPostgresqlSuiteTimeoutMs], [60_000, 90_000]);
  assert.equal(suiteBudgetWarning("operate", 60_000), null);
  assert.equal(suiteBudgetWarning("operate", 61_234), "::warning title=time budget::PostgreSQL suite operate took 61.2 s of its 60 s");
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
