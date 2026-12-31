/**
 * The driver Workflow of a Timer start ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress), Timer
 * drivers row): it carries out what `timer-driver.ts` decides, sleeps until a date is due and has the population start it.
 *
 * It may sleep for a year, and whatever release runs then replays its history. So this module reaches no kernel and computes
 * no date: Activities do both, and their answers stand in the history. What binds the history of a sleeping driver is this
 * module and `timer-driver.ts`, and what they exchange with others: the names of its three Activities, of its Update and of its
 * Query, the forms of their requests and answers (`TimerLookRequest`, `TimerDates`, `TimerVerdict`, `TimerOrder`), and the arguments
 * a Run was started with (`TimerDriverArgs`, with the whole `TimerDriver` and the `HostConfig`).
 */
import { condition, continueAsNew, isCancellation, proxyActivities, setHandler, sleep, workflowInfo } from "@temporalio/workflow";

import { refusableRetry, transportRetry } from "./activity-retry.js";
import { waitingQueue } from "./handler-queue.js";
import type { PopulationActivities, TimerAsked, TimerDriverArgs } from "./population-contract.js";
import { TimerVerdictKind, type TimerVerdict } from "./port.js";
import { timerOrderUpdate, timerViewQuery } from "./protocol.js";
import {
  TimerStepKind, answered, asked, commandOf, looked, nextStep, ordered, viewOf,
  type TimerDate, type TimerDates, type TimerDriverView, type TimerLook,
} from "./timer-driver.js";

const submitter = (): Pick<PopulationActivities, "askForTimerDate"> => proxyActivities<Pick<PopulationActivities, "askForTimerDate">>({
  startToCloseTimeout: "1m",
  taskQueue: waitingQueue(workflowInfo().taskQueue),
  retry: refusableRetry,
});

/** The longest pause between two reads, a third of the time an unread answer stays readable (`populationCapacity.answerUnreadMs`). */
const longestReadMs = 10_000;

const { readTimerDate } = proxyActivities<Pick<PopulationActivities, "readTimerDate">>({
  startToCloseTimeout: longestReadMs,
  retry: { ...refusableRetry, maximumInterval: longestReadMs },
});

const { lookForTimerDate } = proxyActivities<Pick<PopulationActivities, "lookForTimerDate">>({ startToCloseTimeout: "1m", retry: transportRetry });

/** The pause after a look that an operator failed: the driver looks again, since without a date it would do nothing any more. */
const failedLookMs = 60_000;

export async function driveTimer(args: TimerDriverArgs): Promise<TimerDriverView> {
  const { population, deploymentId, startEvent, config } = args;
  const name = { population, deploymentId, startEvent };
  let { driver } = args;
  /** What the server suggested as something came last (`workflow-host.ts`, `mustEnd`). */
  let mustEnd = false;
  setHandler(timerOrderUpdate, (order) => {
    mustEnd = workflowInfo().continueAsNewSuggested;
    const next = ordered(driver, order, Date.now());
    if (next !== null) driver = next;
    return { taken: next !== null, view: viewOf(driver) };
  });
  setHandler(timerViewQuery, () => viewOf(driver));

  /** Waits for `ms`, or without a time until something happens: an order ends either, and so does the word to begin a new Run. */
  const rest = async (ms?: number): Promise<void> => {
    const { revision } = driver;
    const over = (): boolean => driver.revision !== revision || mustEnd;
    mustEnd = workflowInfo().continueAsNewSuggested;
    if (ms === undefined) await condition(over);
    else await condition(over, ms);
  };

  /** The verdict on `date`, `null` when the next Run asks for it anew, which is the same command. */
  const verdictOn = async (date: TimerDate): Promise<TimerVerdict | null> => {
    const request = { ...name, config, dueMs: date.dueMs, commandId: commandOf(date) };
    try {
      let outcome: TimerAsked = await submitter().askForTimerDate(request);
      for (let reads = 1, pauseMs = 1_000; outcome.kind === "pending"; reads += 1, pauseMs = Math.min(longestReadMs, pauseMs * 1.5)) {
        if (workflowInfo().continueAsNewSuggested) return null;
        // An order must not shorten the pause: each read counts towards the check whether the ingress still runs.
        await sleep(pauseMs);
        outcome = await readTimerDate({ ...request, reads });
      }
      return outcome;
    } catch (error) {
      if (isCancellation(error)) throw error;
      return { kind: TimerVerdictKind.AnswerLost };
    }
  };

  const datesAt = async (look: TimerLook): Promise<TimerDates | null> => {
    try {
      return await lookForTimerDate({ ...name, look });
    } catch (error) {
      if (isCancellation(error)) throw error;
      return null;
    }
  };

  for (;;) {
    if (workflowInfo().continueAsNewSuggested) return continueAsNew<typeof driveTimer>({ ...args, driver });
    const step = nextStep(driver, Date.now());
    switch (step.kind) {
      case TimerStepKind.End:
        return viewOf(driver);
      case TimerStepKind.Rest:
        await rest();
        break;
      case TimerStepKind.Look: {
        const found = await datesAt(step.look);
        if (found === null) await rest(failedLookMs);
        else driver = looked(driver, step.look, found);
        break;
      }
      case TimerStepKind.Sleep:
        await rest(step.ms);
        break;
      case TimerStepKind.Ask: {
        driver = asked(driver, step.date);
        const verdict = await verdictOn(step.date);
        if (verdict !== null) driver = answered(driver, verdict, Date.now());
        break;
      }
    }
  }
}
