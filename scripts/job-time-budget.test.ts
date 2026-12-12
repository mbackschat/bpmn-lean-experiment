/**
 * ENGINEERING-POLICY's job time budget: each hosted job stays below about 70% of its `timeout-minutes`, and past that it
 * is split by owned contract, never given a larger limit. `verify_runtime` ran at 90-99% of its 20 minutes unnoticed
 * until 2026-12-06 (Verify runs 47607848918-47616223239), so every job records its start first and checks its time
 * last. Past 70% the check warns and the root cause is resolved, but never fails the job (owner, 2026-12-12): only half
 * again over a bound breaks a build, which for 70% lies past the job's own `timeout-minutes`, the limit that stops it. The check is inline rather than a repository script because `cib-evidence-branch.yml` checks out an earlier
 * commit and two jobs check out nothing; this test keeps the copies identical.
 */
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const workflowDirectory = path.join(root, ".github", "workflows");

const stamp = `      - name: Record the job's start
        run: echo "JOB_STARTED_AT=$(date +%s)" >> "$GITHUB_ENV"
`;
const checkRun = `elapsed=$(( $(date +%s) - JOB_STARTED_AT ))
echo "the job took \${elapsed} s of its \${LIMIT_MINUTES}-minute limit"
test $(( elapsed * 10 )) -le $(( LIMIT_MINUTES * 60 * 7 )) || echo "::warning title=time budget::past 70% of its limit: resolve the root cause, split the job by owned contract, never raise the limit"`;
const check = (limit: string): string => `      - name: Warn past 70% of the job's limit
        env:
          LIMIT_MINUTES: ${limit}
        run: |
${checkRun.split("\n").map((line) => `          ${line}`).join("\n")}
`;

type Job = Readonly<{ workflow: string; name: string; block: string }>;

function jobs(): Job[] {
  return readdirSync(workflowDirectory).filter((file) => file.endsWith(".yml")).sort().flatMap((workflow) => {
    const text = readFileSync(path.join(workflowDirectory, workflow), "utf8");
    const body = text.slice(text.indexOf("\njobs:\n") + "\njobs:\n".length);
    return body.split(/^(?=  [\w-]+:\n)/mu).flatMap((block) => {
      const name = /^ {2}([\w-]+):\n/u.exec(block)?.[1];
      return name === undefined ? [] : [{ workflow, name, block: block.replace(/\n(?: {2}#[^\n]*\n|\n)*$/u, "\n") }];
    });
  });
}

test("every hosted job records its start first and warns past 70% of its own limit last", () => {
  const all = jobs();
  assert.ok(all.length >= 20, "the workflows were read");
  for (const { workflow, name, block } of all) {
    const limit = /^ {4}timeout-minutes: (.+)$/mu.exec(block)?.[1];
    assert.ok(limit !== undefined, `${workflow} ${name} states its limit`);
    const steps = block.slice(block.indexOf("    steps:\n") + "    steps:\n".length);
    assert.ok(steps.startsWith(stamp), `${workflow} ${name} records its start in its first step`);
    assert.ok(steps.endsWith(check(limit)), `${workflow} ${name} ends with the 70% warning against its own limit ${limit}`);
  }
});

test("the check is silent at 70% of the limit and warns past it without failing", () => {
  const run = (elapsedSeconds: number): string => execFileSync("sh", ["-c", checkRun], {
    env: { ...process.env, JOB_STARTED_AT: String(Math.floor(Date.now() / 1000) - elapsedSeconds), LIMIT_MINUTES: "20" },
    encoding: "utf8",
  });
  assert.doesNotMatch(run(830), /::warning::/u, "830 s of a 20-minute limit is below 70%");
  assert.match(run(860), /::warning title=time budget::past 70% of its limit/u, "860 s of a 20-minute limit is past 70%");
});
