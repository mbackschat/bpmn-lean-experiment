/**
 * The firing Workflow of a Timer start ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)):
 * a Schedule's single action starts it at the occurrence's due second, and its only work is to submit the population
 * command `timerStart` for that occurrence, under its own Workflow ID as the command identity, and to wait for its
 * answer. The ingress answers with the kernel's verdict and, on commit, starts the instance under the kernel-derived
 * identity; the firing returns that answer and decides nothing itself.
 *
 * The long wait is the Workflow's, never an Activity's: many Schedules fire at one instant, and each Activity that waited
 * would hold one of the Worker's slots. The Activity that submits still waits for the ingress to take the command, so it has
 * the queue of those that do (`WaitingActivity`).
 */
import { continueAsNew, proxyActivities, sleep, workflowInfo } from "@temporalio/workflow";

import { waitingQueue } from "./handler-queue.js";
import type { CommandAnswer, PopulationActivities, TimerFiringArgs } from "./population-contract.js";

/** Retried while the ingress is not reached or could not take the command; a refusal it repeats fails the firing (`fireTimerStart`). */
const submitter = (): Pick<PopulationActivities, "fireTimerStart"> => proxyActivities<Pick<PopulationActivities, "fireTimerStart">>({
  startToCloseTimeout: "1m",
  taskQueue: waitingQueue(workflowInfo().taskQueue),
  retry: { initialInterval: "1s", backoffCoefficient: 2, maximumInterval: "1m" },
});

/** The longest pause between two reads, a third of the time an unread answer stays readable (`populationCapacity.answerUnreadMs`). */
const longestReadMs = 10_000;

const { readTimerStart: read } = proxyActivities<Pick<PopulationActivities, "readTimerStart">>({
  startToCloseTimeout: longestReadMs,
  retry: { initialInterval: "1s", backoffCoefficient: 2, maximumInterval: longestReadMs },
});

export async function fireTimerStart(args: TimerFiringArgs): Promise<CommandAnswer> {
  const request = { ...args, commandId: workflowInfo().workflowId };
  let outcome = await submitter().fireTimerStart(request);
  for (let reads = 1, pauseMs = 1_000; outcome.kind === "pending"; reads += 1, pauseMs = Math.min(longestReadMs, pauseMs * 1.5)) {
    // The next Run submits the same command, which the ingress answers as the one it holds.
    if (workflowInfo().continueAsNewSuggested) return continueAsNew<typeof fireTimerStart>(args);
    await sleep(pauseMs);
    outcome = await read({ ...request, reads });
  }
  return outcome.answer;
}
