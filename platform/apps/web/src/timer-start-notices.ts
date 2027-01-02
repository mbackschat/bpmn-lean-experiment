/** What the page Operations, Timers, tells of the last change, and what a reading by itself makes of it and of the list. */
import type { PublicTimerStart, TimerStartListResponse } from "@bpmn-lean/platform-contracts";

import { changedText, timerName } from "./timer-start-texts.ts";

export type TimerNotice = Readonly<{ tone: "status" | "success" | "error"; message: string }>;

/** A change as the platform answered it, kept for as long as the engine has not confirmed it. */
export type TimerChange = Readonly<{ timer: PublicTimerStart; alsoHeld: readonly number[] }>;

export function changeNotice({ timer, alsoHeld }: TimerChange): TimerNotice {
  return { tone: timer.pending ? "status" : "success", message: changedText(timer, alsoHeld) };
}

/**
 * What a later reading tells of a change. A timer that left the list or was changed again no longer shows what became of this one, and
 * one that is missing from a list that has `more` may have done neither.
 */
export function noticeOfReading({ timer, alsoHeld }: TimerChange, { timerStarts, more }: TimerStartListResponse): TimerNotice {
  const now = timerStarts.find((other) => timerName(other) === timerName(timer));
  if (now === undefined && more) {
    return { tone: "status", message: `The list does not show every timer, and not that of ${timerName(timer)}, so what became of the change is not known here.` };
  }
  return now?.revision === timer.revision ? changeNotice({ timer: now, alsoHeld })
    : { tone: "status", message: `The timer of ${timerName(timer)} has changed again since. The list shows the timers as they are now.` };
}

/** The timers read again in the order in which they are shown, since a row that moves loses the focus; in their own once others came or went. */
export function inShownOrder(shown: readonly PublicTimerStart[], read: readonly PublicTimerStart[]): readonly PublicTimerStart[] {
  const byName = new Map(read.map((timer) => [timerName(timer), timer]));
  const kept = shown.map((timer) => byName.get(timerName(timer))).filter((timer) => timer !== undefined);
  return kept.length === read.length && shown.length === read.length ? kept : read;
}
