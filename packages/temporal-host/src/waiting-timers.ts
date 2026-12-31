/**
 * Which Timers of a Run wait though their date has passed, and in what order they go. The three rules:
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
 * wait for each other.
 *
 * A Timer that a nearly full Run has no room for (`run-room.ts`) waits for the next Run and holds nobody up, and one that ends
 * the wait for an Activity goes at once in such a Run, whatever is due before it. Else the deadline that withdraws a silent
 * service would wait for the reminders before it, and they for the service. The price: the reminders left are lost with
 * their step. Each is judged once in the Run, since a judgement weighs too.
 *
 * The next Run finds all of it again from the open waits, so nothing crosses into it.
 */
import { WorkKind, awaited, hostWork, type Arrival, type ArrivalKind, type TimerArm } from "./host-machine.js";
import type { Holds } from "./held-steps.js";
import type { HostView } from "./port.js";

export type TimerArrival = Extract<Arrival, { readonly kind: ArrivalKind.Timer }>;

/**
 * What a Timer waits for: `room`, which only the next Run has, that the instance owes no Signal, and that the Timers of `behind`,
 * by their keys, are over. The next date of a repeating Timer is a further one, so a deadline is judged again for each date
 * that it comes after.
 */
export interface WaitsFor {
  readonly room: boolean;
  readonly settlement: boolean;
  readonly behind: readonly string[];
}

export interface WaitingTimers {
  /** For each Timer as it is set, `late` where the Run has passed its first mark. */
  readonly set: (arm: TimerArm, nowMs: number, late: boolean) => void;
  readonly isOverdue: (key: string) => boolean;
  readonly isLate: (key: string) => boolean;
  /** The Timers `view` waits for that are to fire before that of `key`. */
  readonly before: (view: HostView, holds: Holds, key: string) => readonly string[];
  readonly waits: (arrival: TimerArrival, waitsFor: WaitsFor) => void;
  /** What the Timer of `key` waits for, of `behind` those that are still to fire before it, in their order, or `null` for one that does not wait. */
  readonly waitsFor: (view: HostView, holds: Holds, key: string) => WaitsFor | null;
  /** The date of the Timer that is to fire first, `null` for none. */
  readonly nextDueMs: (view: HostView, holds: Holds) => number | null;
  /** The one due first of those that wait for nothing any more, `null` for none. The caller judges it anew. */
  readonly ready: (view: HostView, holds: Holds, owes: boolean) => TimerArrival | null;
  /** `arrival` waits no more. */
  readonly goes: (arrival: TimerArrival) => void;
  /** Forgets every Timer that is not among `live`, the ones the host still owns. */
  readonly keep: (live: { readonly has: (key: string) => boolean }) => void;
}

/**
 * The Timers that `view` waits for, by the order they are to fire in: by date, and of one instant as their waits were
 * opened, which is the order of `openWaits`. Those that `rest` are left out, a held step, which fires only once a person
 * releases it, and one that waits for the next Run: no deadline must wait for either.
 */
function inTurn(view: HostView, rest: ReadonlySet<string>): readonly { readonly key: string; readonly dueMs: number }[] {
  return view.openWaits.flatMap((wait) => {
    const work = hostWork(wait);
    return work?.kind === WorkKind.Timer && !rest.has(work.key) ? [work] : [];
  }).sort((left, right) => left.dueMs - right.dueMs);
}

/** Those of `timers` that `after` waits for no more. */
export function takenAway(timers: readonly string[], after: HostView): readonly string[] {
  return timers.filter((key) => awaited(after, { key }) === null);
}

export function waitingTimers(): WaitingTimers {
  let overdue: ReadonlySet<string> = new Set();
  let late: ReadonlySet<string> = new Set();
  let waiting: readonly { readonly arrival: TimerArrival; readonly waitsFor: WaitsFor }[] = [];
  const timersOf = (view: HostView, holds: Holds) =>
    inTurn(view, new Set([...holds.open.map(({ work }) => work.key), ...waiting.flatMap(({ arrival, waitsFor }) => waitsFor.room ? [arrival.key] : [])]));
  const turnsOf = (view: HostView, holds: Holds): readonly string[] => timersOf(view, holds).map(({ key }) => key);
  return {
    set: ({ key, deadlineMs }, nowMs, isLate) => {
      if (deadlineMs < nowMs) overdue = new Set([...overdue, key]);
      if (isLate) late = new Set([...late, key]);
    },
    isOverdue: (key) => overdue.has(key),
    isLate: (key) => late.has(key),
    before: (view, holds, key) => {
      const turns = turnsOf(view, holds);
      return turns.slice(0, Math.max(0, turns.indexOf(key)));
    },
    waits: (arrival, waitsFor) => { waiting = [...waiting, { arrival, waitsFor }]; },
    waitsFor: (view, holds, key) => {
      const found = waiting.find(({ arrival }) => arrival.key === key);
      return found === undefined ? null : { ...found.waitsFor, behind: turnsOf(view, holds).filter((turn) => found.waitsFor.behind.includes(turn)) };
    },
    nextDueMs: (view, holds) => timersOf(view, holds)[0]?.dueMs ?? null,
    ready: (view, holds, owes) => {
      if (waiting.length === 0) return null;
      // Without those that wait for room.
      const turns = turnsOf(view, holds);
      const free = waiting.filter(({ waitsFor }) => !(waitsFor.settlement && owes) && !waitsFor.behind.some((key) => turns.includes(key)));
      const first = turns.find((key) => free.some(({ arrival }) => arrival.key === key));
      return free.find(({ arrival }) => arrival.key === first)?.arrival ?? null;
    },
    goes: ({ key }) => { waiting = waiting.filter(({ arrival }) => arrival.key !== key); },
    keep: (live) => {
      overdue = new Set([...overdue].filter((key) => live.has(key)));
      late = new Set([...late].filter((key) => live.has(key)));
      waiting = waiting.filter(({ arrival }) => live.has(arrival.key));
    },
  };
}
