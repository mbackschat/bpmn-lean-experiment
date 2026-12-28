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

import { FailingReason, failingChainsShown, type FailingChain, type FailingChains } from "./failing-step.js";
import { workflowType } from "./host-contract.js";
import { runHistoryBackwards } from "./run-history.js";
import { sendingBefore } from "./send-limit.js";

/** How many Events back the beginning of a failing step is looked for. */
const eventsBack = 40;

/**
 * What an answer costs at most: ten seconds for the list and five for all histories together, half of what an HTTP request may
 * wait, and, repeats aside, one request for the list with ten pages for each of the fifty histories, five of them at a time.
 * Whatever is not answered by then is given up, and nothing more is sent for it.
 */
const listMs = 10_000;
const historiesMs = 5_000;
const historiesAtOnce = 5;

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
 * server's visibility store, which follows a Run by seconds: one that went on meanwhile is left out by its history. Throws when the
 * list does not come in time, since no list says nothing; a history that does not come costs its instance only the time.
 */
export async function readFailingChains(client: Client, taskQueue: string): Promise<FailingChains> {
  const query = `TaskQueue = "${taskQueue.replaceAll(/["\\]/gu, "\\$&")}" AND WorkflowType = "${workflowType}" AND ExecutionStatus = "Running" AND ` +
    `${mark} IN ("${taskFailed}", "${taskTimedOut}")`;
  const found = await sendingBefore(Date.now() + listMs, async () => {
    const runs = [];
    for await (const run of client.workflow.list({ query, pageSize: failingChainsShown + 1 })) {
      runs.push(run);
      if (runs.length > failingChainsShown) break;
    }
    return runs;
  });
  const shown = found.slice(0, failingChainsShown);
  const chains: (FailingChain | null)[] = shown.map(() => null);
  const unread = shown.entries();
  await sendingBefore(Date.now() + historiesMs, () => Promise.all(Array.from({ length: historiesAtOnce }, async () => {
    for (const [index, { workflowId, runId, memo, searchAttributes }] of unread) {
      const step = await failingStep(client, workflowId, runId);
      if (step === "went on") continue;
      chains[index] = { workflowId, memo: (memo ?? null) as FailingChain["memo"], reason: failingReason(searchAttributes) ?? FailingReason.Failed, ...step };
    }
  })));
  return { chains: chains.filter((chain) => chain !== null), more: found.length > failingChainsShown };
}

/**
 * When the Run's Workflow Task that has not been completed was first scheduled, or that the last one was completed and none
 * scheduled since: the server writes the scheduling of a task at the latest when it fails for the first time. Only the kind and
 * time of an Event are read, never what it holds. A reading that fails costs the time alone: the mark says that the step fails.
 */
async function failingStep(client: Client, workflowId: string, runId: string): Promise<Readonly<{ sinceMs: number | null }> | "went on"> {
  let sinceMs: number | null = null;
  let scheduled = false;
  let read = 0;
  try {
    for await (const event of runHistoryBackwards(client, workflowId, runId, { left: null, leave: () => undefined })) {
      if (event.workflowTaskCompletedEventAttributes) return scheduled ? { sinceMs } : "went on";
      const { seconds, nanos } = event.eventTime ?? {};
      if (event.workflowTaskScheduledEventAttributes) {
        scheduled = true;
        if (seconds != null) sinceMs = seconds.toNumber() * 1_000 + Math.floor((nanos ?? 0) / 1_000_000);
      }
      read += 1;
      if (read === eventsBack) return { sinceMs: null };
    }
    return { sinceMs };
  } catch {
    return { sinceMs: null };
  }
}
