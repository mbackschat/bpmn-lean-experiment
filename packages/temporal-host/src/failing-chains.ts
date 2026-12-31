/**
 * The instances and the population's own Workflows whose Workflow Task fails again and again: a Worker takes the step each time
 * and never completes it. Nothing in the engine knows of them, since a Workflow cannot tell that its own step fails, and such a
 * Run answers no Query from its third failure on. The server knows: from five failures in a row on it sets a mark on the Run,
 * and it takes the mark back with the next success (Server 1.31.2, `service/history/workflow/workflow_task_state_machine.go`,
 * `failWorkflowTask`; the number is `system.numConsecutiveWorkflowTaskProblemsToTriggerSearchAttribute`, and 0 turns the mark
 * off). The attempt a description names is no such count: it begins at 1 again with every Event that arrives meanwhile.
 *
 * A step that waits for a Worker is never told here: only a task that a Worker took can fail or run out. Nor is a Workflow that
 * is only asked by Query, as a deployment always and a shard before it is written to: a failed Query is no failed task.
 */
import type { Client, WorkflowExecutionInfo } from "@temporalio/client";

import { FailingReason, PopulationPart, failingChainsShown, type FailingChains } from "./failing-step.js";
import { workflowType } from "./host-contract.js";
import { deploymentWorkflowType, keyShardWorkflowType, populationIngressWorkflowType, registryShardWorkflowType, timerDriverWorkflowType, timerFiringWorkflowType } from "./population-contract.js";
import { wasGivenBack } from "./rebuild-gate.js";
import { runHistoryBackwards } from "./run-history.js";
import { sendingBefore } from "./send-limit.js";
import { onTaskQueue } from "./task-queue-query.js";

/** How many Events back the beginning of a failing step is looked for. */
const eventsBack = 40;

/**
 * What an answer costs at most: ten seconds for the lists and five for all histories together, half of what an HTTP request may
 * wait, and, repeats aside, three requests for the lists with ten pages for each history: of fifty instances and of fifty
 * Workflows of the population, five of either at a time. Whatever is not answered by then is given up, and nothing more is sent for it.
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

/** The population's Workflow types that are told. Its two kinds of record are not: whoever needs one reads its first Event, which takes no Worker. */
export const partOf: Readonly<Record<string, PopulationPart>> = {
  [populationIngressWorkflowType]: PopulationPart.Ingress,
  [registryShardWorkflowType]: PopulationPart.RegistryShard,
  [keyShardWorkflowType]: PopulationPart.KeyShard,
  [deploymentWorkflowType]: PopulationPart.Deployment,
  [timerFiringWorkflowType]: PopulationPart.TimerStart,
  [timerDriverWorkflowType]: PopulationPart.TimerStart,
};

/**
 * The running instances on `taskQueue` that the server marked, and the population's own Workflows there. One request finds the
 * instances, however many run, and two the others, of which the ingress has its own: a release that breaks hundreds of shards
 * must not push it off the list. They read the server's visibility store, which follows a Run by seconds: one that went on
 * meanwhile is left out by its history. Throws when a list does not come in time, since no list says nothing; a history that does
 * not come costs its Workflow only the time.
 */
export async function readFailingChains(client: Client, taskQueue: string): Promise<FailingChains> {
  const [instances, ingress, others] = await sendingBefore(Date.now() + listMs, () => Promise.all([
    marked(client, taskQueue, [workflowType]),
    marked(client, taskQueue, [populationIngressWorkflowType]),
    marked(client, taskQueue, Object.keys(partOf).filter((type) => type !== populationIngressWorkflowType)),
  ]));
  const [chains, population] = await sendingBefore(Date.now() + historiesMs, () =>
    Promise.all([standing(client, instances), standing(client, [...ingress, ...others])]));
  return {
    chains: chains.told.map(({ run: { workflowId, memo }, ...step }) => ({ workflowId, memo: (memo ?? null) as FailingChains["chains"][number]["memo"], ...step })),
    more: chains.more,
    population: { parts: population.told.map(({ run, ...step }) => ({ part: partOf[run.type]!, ...step })), more: population.more },
  };
}

type Marked = Pick<WorkflowExecutionInfo, "workflowId" | "runId" | "type" | "memo" | "searchAttributes">;

/** The running Workflows of `types` on `taskQueue` that the server marked, one more than are told at most. */
async function marked(client: Client, taskQueue: string, types: readonly string[]): Promise<readonly Marked[]> {
  const query = onTaskQueue(taskQueue, `WorkflowType IN (${String(types.map((type) => `"${type}"`))})`,
    'ExecutionStatus = "Running"', `${mark} IN ("${taskFailed}", "${taskTimedOut}")`);
  const runs: Marked[] = [];
  for await (const run of client.workflow.list({ query, pageSize: failingChainsShown + 1 })) {
    if (run.taskQueue !== taskQueue) continue;
    runs.push(run);
    if (runs.length > failingChainsShown) break;
  }
  return runs;
}

/** What is told of `found`, without those that went on since. */
async function standing(client: Client, found: readonly Marked[]) {
  const shown = found.slice(0, failingChainsShown);
  const told: ({ readonly run: Marked; readonly reason: FailingReason; readonly sinceMs: number | null } | null)[] = shown.map(() => null);
  const unread = shown.entries();
  await Promise.all(Array.from({ length: historiesAtOnce }, async () => {
    for (const [index, run] of unread) {
      const step = await failingStep(client, run.workflowId, run.runId);
      if (step === "went on") continue;
      const reason = failingReason(run.searchAttributes) ?? FailingReason.Failed;
      told[index] = { run, reason: reason === FailingReason.Failed && step.givenBack ? FailingReason.NotFinished : reason, sinceMs: step.sinceMs };
    }
  }));
  return { told: told.filter((one) => one !== null), more: found.length > failingChainsShown };
}

/**
 * When the Run's Workflow Task that has not been completed was first scheduled, or that the last one was completed and none
 * scheduled since: the server writes the scheduling of a task at the latest when it fails for the first time. Of an Event its kind,
 * its time and the type of a Task's failure are read, never what it holds of the instance. `givenBack` says that the engine Worker
 * alone failed the task, before the instance had its turn to be rebuilt (`rebuild-gate.ts`): the mark tells no difference, and calls
 * one that ran out in the same line not finished. A reading that fails costs both alone: the mark says that the step fails.
 */
async function failingStep(client: Client, workflowId: string, runId: string): Promise<Readonly<{ sinceMs: number | null; givenBack: boolean }> | "went on"> {
  let sinceMs: number | null = null;
  let scheduled = false;
  let read = 0;
  const failures: boolean[] = [];
  const unknown = { sinceMs: null, givenBack: false };
  const step = () => ({ sinceMs, givenBack: failures.length > 0 && failures.every((own) => own) });
  try {
    for await (const event of runHistoryBackwards(client, workflowId, runId, { left: null, leave: () => undefined })) {
      if (event.workflowTaskCompletedEventAttributes) return scheduled ? step() : "went on";
      const { seconds, nanos } = event.eventTime ?? {};
      if (event.workflowTaskScheduledEventAttributes) {
        scheduled = true;
        if (seconds != null) sinceMs = seconds.toNumber() * 1_000 + Math.floor((nanos ?? 0) / 1_000_000);
      }
      const failed = event.workflowTaskFailedEventAttributes;
      if (failed) failures.push(wasGivenBack(failed.failure));
      read += 1;
      if (read === eventsBack) return unknown;
    }
    return step();
  } catch {
    return unknown;
  }
}
