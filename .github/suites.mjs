// Runs the PostgreSQL suites that are named, each to its end and with a database of its own as the lane does, and names the result of each. It ends with 1 if one failed.
import { spawn } from "node:child_process";
import { createRequire } from "node:module";
import { platformPostgresqlSuites, platformPostgresqlSuiteBudgetMs, platformPostgresqlSuiteTimeoutMs } from "../platform/foundation/postgresql-runtime/test/run-platform-postgresql-suites.ts";

const pg = createRequire(new URL("../platform/foundation/postgresql-runtime/package.json", import.meta.url))("pg");
const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const admin = new pg.Client({ connectionString: baseUrl });
await admin.connect();
const asked = new Set(process.argv.slice(2));
const suites = platformPostgresqlSuites.filter(({ label }) => asked.has(label));
if (suites.length !== asked.size) throw new Error("a suite that does not exist");
let failed = 0;
for (const { label, packageName, script } of suites) {
  const name = `bpmn_trial_${label}`;
  await admin.query(`CREATE DATABASE "${name}"`);
  const url = Object.assign(new URL(baseUrl), { pathname: `/${name}` }).toString();
  const began = performance.now();
  const told = { pass: "?", fail: "?" };
  const end = await new Promise((resolve) => {
    const child = spawn("./scripts/pnpm.sh", ["--filter", packageName, "run", script ?? "test:postgresql:built"], { env: { ...process.env, BPMN_TEST_POSTGRES_URL: url }, stdio: ["ignore", "pipe", "inherit"] });
    const deadline = setTimeout(() => { child.kill("SIGTERM"); }, platformPostgresqlSuiteTimeoutMs);
    let tail = "";
    child.stdout.on("data", (data) => {
      process.stdout.write(data);
      tail = (tail + data.toString()).slice(-200_000);
      for (const key of ["pass", "fail"]) told[key] = [...tail.matchAll(new RegExp(`ℹ ${key} (\\d+)`, "gu"))].at(-1)?.[1] ?? told[key];
    });
    child.once("error", (error) => { clearTimeout(deadline); resolve(String(error)); });
    child.once("close", (code, signal) => { clearTimeout(deadline); resolve(signal ?? code); });
  });
  if (end !== 0) failed += 1;
  console.log(`READING suite ${label}: ${end === 0 ? "GREEN" : `RED (${String(end)})`}, ${told.pass} passed, ${told.fail} failed, ${((performance.now() - began) / 1_000).toFixed(1)} s of its ${String(platformPostgresqlSuiteBudgetMs / 1_000)} s`);
  await admin.query(`DROP DATABASE "${name}" WITH (FORCE)`);
}
await admin.end();
console.log(`READING suites: ${String(suites.length)} ran, ${String(failed)} red (0 is wanted)`);
process.exitCode = failed === 0 ? 0 : 1;
