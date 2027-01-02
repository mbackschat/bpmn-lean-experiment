/**
 * The time-budget warnings standing on a branch: those the latest completed run of each hosted workflow raised. A time
 * budget missed by less than half again its value warns instead of failing the build (owner, 2026-12-12), so CLAUDE.md's
 * session start reads them with this script, the root resolves each cause, and a track or milestone closes only when it
 * reports none. Annotations are read from GitHub through the `gh` CLI.
 *
 * Usage: `node scripts/time-budget-warnings.ts [branch]`, the current branch by default; exits 1 when a warning stands.
 * Scope: reads GitHub run metadata only; writes nothing.
 */
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";

import { timeBudgetTitle } from "./kernel-build-budget.ts";

export type RunSummary = Readonly<{ databaseId: number; workflowName: string; status: string; conclusion: string; createdAt: string }>;
export type Annotation = Readonly<{ title: string | null; message: string }>;

/**
 * The latest completed run of each workflow, `runs` given newest first as `gh run list` lists them. A cancelled run
 * stands for nothing: a newer push superseded it, so the workflow's previous completed run still holds its reading.
 */
export function latestCompletedRuns(runs: readonly RunSummary[]): RunSummary[] {
  const latest = new Map<string, RunSummary>();
  for (const run of runs) {
    if (run.status !== "completed" || run.conclusion === "cancelled" || latest.has(run.workflowName)) continue;
    latest.set(run.workflowName, run);
  }
  return [...latest.values()];
}

/** The messages of `annotations` that are time-budget warnings. */
export function timeBudgetMessages(annotations: readonly Annotation[]): string[] {
  return annotations.filter((annotation) => annotation.title === timeBudgetTitle).map((annotation) => annotation.message);
}

function gh(args: readonly string[]): string {
  return execFileSync("gh", [...args], { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
}

function standingWarnings(branch: string): string[] {
  const repository = gh(["repo", "view", "--json", "nameWithOwner", "--jq", ".nameWithOwner"]).trim();
  const runs = JSON.parse(gh(["run", "list", "--branch", branch, "--limit", "100", "--json", "databaseId,workflowName,status,conclusion,createdAt"])) as RunSummary[];
  return latestCompletedRuns(runs).flatMap((run) => {
    const jobs = JSON.parse(gh(["run", "view", String(run.databaseId), "--json", "jobs", "--jq", "[.jobs[] | {id: .databaseId, name}]"])) as { id: number; name: string }[];
    return jobs.flatMap((job) => {
      const annotations = JSON.parse(gh(["api", `repos/${repository}/check-runs/${job.id}/annotations`])) as Annotation[];
      return timeBudgetMessages(annotations).map((message) => `${run.workflowName} run ${run.databaseId} (${run.createdAt}), ${job.name}: ${message}`);
    });
  });
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const branch = process.argv[2] ?? execFileSync("git", ["branch", "--show-current"], { encoding: "utf8" }).trim();
  const warnings = standingWarnings(branch);
  console.log(warnings.length === 0 ? `no time-budget warning stands on ${branch}` : warnings.join("\n"));
  process.exitCode = warnings.length === 0 ? 0 : 1;
}
