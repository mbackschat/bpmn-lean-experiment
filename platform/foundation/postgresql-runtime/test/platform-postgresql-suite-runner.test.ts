import assert from "node:assert/strict";
import { readdir, readFile } from "node:fs/promises";
import { test } from "node:test";

import {
  platformPostgresqlParts,
  platformPostgresqlSuiteBudgetMs,
  platformPostgresqlSuites,
  platformPostgresqlSuitesOf,
  platformPostgresqlSuiteTimeoutMs,
  runEverySuite,
  suiteBudgetWarning,
} from "./run-platform-postgresql-suites.ts";

test("isolates all thirteen reuse-only PostgreSQL suites behind one bounded driver", () => {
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
      "@bpmn-lean/platform-recovery-worker test:postgresql:plans:built",
      "@bpmn-lean/platform-server",
    ],
  );
  assert.equal(new Set(platformPostgresqlSuites.map(({ label }) => label)).size, 13);
});

// The check that every test file is run by some script pairs each package with each script named in the runner, so it takes one that only another package enters for run.
test("every database script of a package of the platform is entered as a suite of its own", async () => {
  const platform = new URL("../../../", import.meta.url);
  const scripts: string[] = [];
  for (const layer of ["apps", "foundation", "modules"]) {
    for (const folder of await readdir(new URL(`${layer}/`, platform))) {
      const manifest = await readFile(new URL(`${layer}/${folder}/package.json`, platform), "utf8").catch(() => null);
      if (manifest === null) continue;
      const { name, scripts: own = {} } = JSON.parse(manifest) as Readonly<{ name: string; scripts?: Readonly<Record<string, string>> }>;
      scripts.push(...Object.keys(own).filter((script) => /^test:postgresql(?::.+)?:built$/u.test(script)).map((script) => `${name} ${script}`));
    }
  }
  assert.deepEqual(scripts.sort(), platformPostgresqlSuites.map(({ packageName, script }) => `${packageName} ${script ?? "test:postgresql:built"}`).sort());
});

test("the jobs of the hosted workflow together run every suite once, and a run without a part runs them all", async () => {
  const workflow = await readFile(new URL("../../../../.github/workflows/platform-postgresql-quality.yml", import.meta.url), "utf8");
  const jobs = /^ {8}part: \[([^\]]+)\]$/mu.exec(workflow)?.[1]?.split(", ") ?? [];
  assert.deepEqual(jobs, platformPostgresqlParts);
  assert.match(workflow, /POSTGRESQL_PART: \$\{\{ matrix\.part \}\}\n\s+run: \.\/scripts\/pnpm\.sh run test:pre-push:platform-postgresql\n/u);

  const labels = platformPostgresqlSuites.map(({ label }) => label);
  const inJobs = jobs.map((part) => platformPostgresqlSuitesOf(part).map(({ label }) => label));
  assert.ok(inJobs.every((suites) => suites.length > 0), "each job runs suites");
  assert.deepEqual(inJobs.flat().sort(), [...labels].sort());
  assert.deepEqual(platformPostgresqlSuitesOf(undefined), platformPostgresqlSuites);
  for (const unknown of ["", "stores", "modules,recovery"]) assert.throws(() => platformPostgresqlSuitesOf(unknown), /POSTGRESQL_PART must be modules or recovery/u);
});

test("the tests of a whole installation run in one job, behind what its suites built", async () => {
  const workflow = await readFile(new URL("../../../../.github/workflows/platform-postgresql-quality.yml", import.meta.url), "utf8");
  const quality = workflow.slice(workflow.indexOf("  postgresql-quality:\n"), workflow.indexOf("  changes-in-the-lists:\n"));
  const steps = quality.split(/^ {6}- name: /mu).slice(1);
  const ofAPart = steps.filter((step) => step.includes("matrix.part =="));
  assert.deepEqual(
    ofAPart.map((step) => /run test:([a-z-]+):hosted:built\n/u.exec(step)?.[1]),
    ["restore", "backup-guide", "calls", "sign-in"],
  );
  // A part of another name would leave its step out of every job, and the run green.
  for (const step of ofAPart) assert.match(step, /^ {8}if: \$\{\{ !cancelled\(\) && matrix\.part == 'recovery' \}\}$/mu);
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
