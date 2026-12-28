/** The due dates of a registered deployment's Timer start as a driver looks for them (`TimerLook`), pure. */
import { timerFiringWorkflowId } from "./population-address.js";
import type { PopulationPort, Wire } from "./port.js";
import { scheduleActionAtMs } from "./schedules.js";
import { together, type PassedDates, type TimerDates, type TimerLook, type TimerName, type TimerSpan } from "./timer-driver.js";

/** The most dates one look counts, so that a cron of a second costs no more after a year than after an hour. */
export const datesCounted = 1_000;

type Dates = Pick<PopulationPort<unknown, unknown, unknown>, "nextTimerOccurrence" | "timerStartIndex">;

/** The kernel's refusal of a start Event that is no root Timer start of its deployment. */
const noStartCode = "no-start-event";

export function timerDates(port: Dates, summary: Wire, name: TimerName, { afterMs, leftOut }: TimerLook): TimerDates {
  if (port.timerStartIndex(summary, name.startEvent) === null) return { lacks: noStartCode };
  const after = (epochMs: number | null): number | null => port.nextTimerOccurrence(summary, name.startEvent, epochMs);
  let passed: PassedDates | null = null;
  for (const span of leftOut) {
    const more = passedDates(after, span, datesCounted - (passed?.count ?? 0));
    if (more !== null) passed = passed === null ? more : together(passed, more);
  }
  const dueMs = after(passed === null ? afterMs : Math.max(afterMs ?? 0, passed.lastDueMs));
  return { next: dueMs === null ? null : { dueMs, commandId: timerCommandId(name, dueMs) }, passed };
}

/**
 * The identity of the command that starts the date `dueMs`: the one Temporal gives the firing Workflow of a one-shot
 * Schedule for the same date, so the two are one command and the second gets the first one's answer.
 */
export function timerCommandId({ population, deploymentId, startEvent }: TimerName, dueMs: number): string {
  const actionAt = new Date(scheduleActionAtMs(dueMs)).toISOString().replace(".000Z", "Z");
  return `${timerFiringWorkflowId(population, deploymentId, startEvent, dueMs)}-${actionAt}`;
}

/** The dates of a span, `null` for none; no more than `most` are counted, and the last is exact, however many there are. */
function passedDates(after: (epochMs: number | null) => number | null, { afterMs, upToMs }: TimerSpan, most: number): PassedDates | null {
  let count = 0;
  let firstDueMs: number | null = null;
  let lastDueMs = 0;
  for (let due = after(afterMs); due !== null && due <= upToMs; due = after(due)) {
    if (count === most) return { count, atLeast: true, firstDueMs: firstDueMs ?? due, lastDueMs: lastBefore(after, due, upToMs) };
    count += 1;
    firstDueMs ??= due;
    lastDueMs = due;
  }
  return firstDueMs === null ? null : { count, atLeast: false, firstDueMs, lastDueMs };
}

/** The last date not after `upToMs`, of which `knownMs` is one. */
function lastBefore(after: (epochMs: number) => number | null, knownMs: number, upToMs: number): number {
  let lastDueMs = knownMs;
  // The next date after an instant grows with the instant, so half of what is left is ruled out each time.
  for (let [low, high] = [knownMs, upToMs]; low < high;) {
    const middle = low + Math.floor((high - low) / 2);
    const due = after(middle);
    if (due !== null && due <= upToMs) [lastDueMs, low] = [due, due];
    else high = middle;
  }
  return lastDueMs;
}
