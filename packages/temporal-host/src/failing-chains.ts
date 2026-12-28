/**
 * The instances whose Workflow Task fails again and again: a Worker takes the step each time and never completes it. Nothing in
 * the engine knows of them, since a Workflow cannot tell that its own step fails, and such a Run answers no Query from its third
 * failure on. The server knows: from five failures in a row on it sets a mark on the Run, and it takes the mark back with the
 * next success (Server 1.31.2, `service/history/workflow/workflow_task_state_machine.go`, `failWorkflowTask`; the number is
 * `system.numConsecutiveWorkflowTaskProblemsToTriggerSearchAttribute`, and 0 turns the mark off). The attempt a description
 * names is no such count: it begins at 1 again with every Event that arrives meanwhile.
 *
 * A step that waits for a Worker is never told here: only a task that a Worker took can fail or run out.
 */
import type { Client } from "@temporalio/client";

import { workflowType } from "./host-contract.js";
import type { JsonValue } from "./port.js";
import { runHistoryBackwards } from "./run-history.js";

/** How the attempts of a step end, by the first of them: a Worker reports no later one, which runs out instead. */
export enum FailingReason {
  Failed = "failed",
  /** The Worker that took the step gave no result in time: it died, or the step takes too long. */
  NotFinished = "notFinished",
  /** The release that runs now computes other steps than the history of the Run holds. */
  OtherRelease = "otherRelease",
}

/** One such instance. `memo` is its Run's, which tells whose instance it is. */
export interface FailingChain {
  readonly workflowId: string;
  readonly memo: Readonly<Record<string, JsonValue>> | null;
  readonly reason: FailingReason;
  /** Since when the step waits to be carried out, `null` where that is not known. */
  readonly sinceMs: number | null;
}

/** At most `failingChainsShown` of them, and whether there are more. */
export interface FailingChains {
  readonly chains: readonly FailingChain[];
  readonly more: boolean;
}

/** A release that breaks one instance mostly breaks many, and each one told costs a reading of its history. */
export const failingChainsShown = 50;

/** How many Events back the beginning of a failing step is looked for. */
const eventsBack = 40;

const mark = "TemporalReportedProblems";
const taskFailed = "category=WorkflowTaskFailed";
const taskTimedOut = "category=WorkflowTaskTimedOut";
const nonDeterministic = "cause=WorkflowTaskFailedCauseNonDeterministicError";

/** What the search attributes of a Run say of its Workflow Task, `null` while the server counts no five failures in a row. */
export function failingReason(searchAttributes: Readonly<Record<string, unknown>>): FailingReason | null {
  const problems = searchAttributes[mark];
  if (!Array.isArray(problems) || problems.length === 0) return null;
  if (problems.includes(taskTimedOut)) return FailingReason.NotFinished;
  return problems.includes(nonDeterministic) ? FailingReason.OtherRelease : FailingReason.Failed;
}

/**
 * The running instances on `taskQueue` that the server marked. One request finds them, however many instances run; it reads the
 * server's visibility store, which follows a Run by seconds.
 */
export async function readFailingChains(client: Client, taskQueue: string): Promise<FailingChains> {
  const query = `TaskQueue = "${taskQueue.replaceAll(/["\\]/gu, "\\$&")}" AND WorkflowType = "${workflowType}" AND ExecutionStatus = "Running" AND ` +
    `${mark} IN ("${taskFailed}", "${taskTimedOut}")`;
  const found = [];
  for await (const run of client.workflow.list({ query, pageSize: failingChainsShown + 1 })) {
    found.push(run);
    if (found.length > failingChainsShown) break;
  }
  const chains = await Promise.all(found.slice(0, failingChainsShown).map(async ({ workflowId, runId, memo, searchAttributes }): Promise<FailingChain> => ({
    workflowId, memo: (memo ?? null) as FailingChain["memo"], reason: failingReason(searchAttributes) ?? FailingReason.Failed,
    sinceMs: await failingSinceMs(client, workflowId, runId),
  })));
  return { chains, more: found.length > failingChainsShown };
}

/**
 * When the Run's Workflow Task that has not been completed was first scheduled. Only the kind and time of an Event are read, never
 * what it holds. A reading that fails costs the time alone: that the step fails is known without it.
 */
async function failingSinceMs(client: Client, workflowId: string, runId: string): Promise<number | null> {
  let sinceMs: number | null = null;
  let read = 0;
  try {
    for await (const event of runHistoryBackwards(client, workflowId, runId, { left: null, leave: () => undefined })) {
      if (event.workflowTaskCompletedEventAttributes) return sinceMs;
      const { seconds, nanos } = event.eventTime ?? {};
      if (event.workflowTaskScheduledEventAttributes && seconds != null) sinceMs = seconds.toNumber() * 1_000 + Math.floor((nanos ?? 0) / 1_000_000);
      read += 1;
      if (read === eventsBack) return null;
    }
    return sinceMs;
  } catch {
    return null;
  }
}
