/**
 * Which Timers of a Run wait though their date has passed, and in what order they go. The two rules:
 *
 * A Timer that was overdue when it was set, and whose firing throws a Signal, waits until the Signals its instance threw
 * before are settled. After an outage an instance fires every date its Timers missed, and it hands Signals on faster than
 * the population ingress takes them: they would fill the queue there, and the commands of all others would wait behind them.
 * Whether a Timer is overdue is judged once, when it is set. A Timer set in time throws in time, however many Signals are
 * under way; judged as it fires, one that had to wait for anything would come to be overdue by its waiting.
 *
 * A Timer whose firing would take away the open wait of a Timer due before it waits behind that one (`timersBefore`), no
 * matter when either was set. Else a later date would decide the way at an Event-Based Gateway, or a deadline end the
 * reminders of its task that are still being made up. What takes nothing away waits for no other date.
 *
 * Only an earlier Timer is waited for, and of two due at the same instant the one whose wait was opened first, so no two
 * wait for each other. The next Run finds all of it again from the open waits, so nothing crosses into it.
 */
import { WorkKind, awaited, hostWork, type Arrival, type ArrivalKind, type TimerArm } from "./host-machine.js";
import type { Holds } from "./held-steps.js";
import type { HostView } from "./port.js";

export type TimerArrival = Extract<Arrival, { readonly kind: ArrivalKind.Timer }>;

/**
 * What a Timer waits for: that the instance owes no Signal, and that the Timers of `behind`, by their keys, are over. The
 * next date of a repeating Timer is a further one, so a deadline is judged again for each date that it comes after.
 */
export interface WaitsFor {
  readonly settlement: boolean;
  readonly behind: readonly string[];
}

export interface WaitingTimers {
  /** For each Timer as it is set. */
  readonly set: (arm: TimerArm, nowMs: number) => void;
  readonly isOverdue: (key: string) => boolean;
  readonly waits: (arrival: TimerArrival, waitsFor: WaitsFor) => void;
  /** The one due first of those that wait for nothing any more, `null` for none. The caller judges it anew. */
  readonly ready: (view: HostView, holds: Holds, owes: boolean) => TimerArrival | null;
  /** `arrival` waits no more. */
  readonly goes: (arrival: TimerArrival) => void;
  /** Forgets every Timer that is not among `live`, the ones the host still owns. */
  readonly keep: (live: { readonly has: (key: string) => boolean }) => void;
}

/**
 * The Timers that `view` waits for, by the order they are to fire in: by date, and of one instant as their waits were
 * opened, which is the order of `openWaits`. A held step is left out: it fires only once a person releases it, and a
 * deadline must not wait for that. So must be whatever comes to wait for room in a full Run (`run-room.ts`): the deadline
 * that withdraws the call which holds the Run up would wait for it, and it for the call.
 */
function inTurn(view: HostView, holds: Holds): readonly string[] {
  return view.openWaits.flatMap((wait) => {
    const work = hostWork(wait);
    return work?.kind === WorkKind.Timer && !holds.open.some((hold) => hold.work.key === work.key) ? [work] : [];
  }).sort((left, right) => left.dueMs - right.dueMs).map(({ key }) => key);
}

/** The Timers `view` waits for that are to fire before that of `key`. */
export function timersBefore(view: HostView, holds: Holds, key: string): readonly string[] {
  const turns = inTurn(view, holds);
  return turns.slice(0, Math.max(0, turns.indexOf(key)));
}

/** Those of `timers` that `after` waits for no more. */
export function takenAway(timers: readonly string[], after: HostView): readonly string[] {
  return timers.filter((key) => awaited(after, { key }) === null);
}

export function waitingTimers(): WaitingTimers {
  let overdue: ReadonlySet<string> = new Set();
  let waiting: readonly { readonly arrival: TimerArrival; readonly waitsFor: WaitsFor }[] = [];
  return {
    set: ({ key, deadlineMs }, nowMs) => { if (deadlineMs < nowMs) overdue = new Set([...overdue, key]); },
    isOverdue: (key) => overdue.has(key),
    waits: (arrival, waitsFor) => { waiting = [...waiting, { arrival, waitsFor }]; },
    ready: (view, holds, owes) => {
      if (waiting.length === 0) return null;
      const turns = inTurn(view, holds);
      const free = waiting.filter(({ waitsFor }) => !(waitsFor.settlement && owes) && !waitsFor.behind.some((key) => turns.includes(key)));
      const first = turns.find((key) => free.some(({ arrival }) => arrival.key === key));
      return free.find(({ arrival }) => arrival.key === first)?.arrival ?? null;
    },
    goes: ({ key }) => { waiting = waiting.filter(({ arrival }) => arrival.key !== key); },
    keep: (live) => {
      overdue = new Set([...overdue].filter((key) => live.has(key)));
      waiting = waiting.filter(({ arrival }) => live.has(arrival.key));
    },
  };
}
