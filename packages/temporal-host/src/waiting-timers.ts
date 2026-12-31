/**
 * How a Run catches up. After an outage an instance fires every date its Timers missed, and it hands Signals on faster than
 * the population ingress takes them: they would fill the queue there, and the commands of all others would wait behind them.
 * So a Timer that was overdue when it was set, and whose firing throws a Signal, waits until the Signals its instance threw
 * before are settled (`workflow-host.ts`): the queue holds one of them. No date is left out.
 *
 * Whether a Timer is overdue is judged once, when it is set. A Timer set in time fires in time, however many Signals are
 * under way; judged as it fires, one that had to wait for anything would come to be overdue by its waiting. The next Run sets
 * every Timer again and judges it anew, so nothing of this crosses into it.
 */
import { nextArrival, type Arrival, type ArrivalKind, type TimerArm } from "./host-machine.js";

export type TimerArrival = Extract<Arrival, { readonly kind: ArrivalKind.Timer }>;

export interface WaitingTimers {
  /** For each Timer as it is set. */
  readonly set: (arm: TimerArm, nowMs: number) => void;
  readonly isOverdue: (key: string) => boolean;
  readonly waits: (arrival: TimerArrival) => void;
  readonly some: () => boolean;
  /** The one that is due first, which waits no more; `null` for none. */
  readonly next: () => TimerArrival | null;
  /** Forgets every Timer that is not among `live`, the ones the host still owns. */
  readonly keep: (live: { readonly has: (key: string) => boolean }) => void;
}

export function waitingTimers(): WaitingTimers {
  let overdue: ReadonlySet<string> = new Set();
  let waiting: TimerArrival[] = [];
  return {
    set: ({ key, deadlineMs }, nowMs) => { if (deadlineMs < nowMs) overdue = new Set([...overdue, key]); },
    isOverdue: (key) => overdue.has(key),
    waits: (arrival) => { waiting.push(arrival); },
    some: () => waiting.length > 0,
    next: () => waiting.splice(nextArrival(waiting), 1)[0] ?? null,
    keep: (live) => {
      overdue = new Set([...overdue].filter((key) => live.has(key)));
      waiting = waiting.filter(({ key }) => live.has(key));
    },
  };
}
