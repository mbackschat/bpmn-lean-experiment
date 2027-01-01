/**
 * Which Timers of a Run wait for another one, for the Signals of their instance or for the next Run though their date has passed. How
 * soon the others go stands in `due-steps.ts`. The three rules:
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
 * A Timer that a nearly full Run has no room for (`run-room.ts`) waits for the next Run and holds nobody up, and one that is
 * found in such a Run to end the wait for an Activity goes at once, before the reminders due earlier. Else the deadline that
 * withdraws a silent service would wait for them, and they for the service. The price: the reminders left are lost with their
 * step. One judged before the Run was so full waits on for what it was found to wait for.
 *
 * It never passes a Timer due before it that would take it away (`takerOf`): of "hand over after 20 days" and "cancel after
 * 30" the second is no way out of the instance once the first is due, however full the Run. Both wait then. To fire the
 * first instead would let a deadline that leads back to its own step fill the Run. A Timer is judged again only where one
 * was opened since that it could take away, since a judgement weighs too.
 *
 * The next Run finds all of it again from the open waits, so nothing crosses into it.
 */
import { ArrivalKind, WorkKind, awaited, hostWork, type Arrival, type TimerArm } from "./host-machine.js";
import type { Holds } from "./held-steps.js";
import type { HostView, WaitView } from "./port.js";

export type TimerArrival = Extract<Arrival, { readonly kind: ArrivalKind.Timer }>;

/**
 * What a Timer waits for: `room`, which only the next Run has, that the instance owes no Signal, that the Timers of `behind`,
 * by their keys, are over, and that the earlier one that would take it away, `takenBy`, is over or held. The next date of a
 * repeating Timer is a further one, so a deadline is judged again for each date that it comes after.
 */
export interface WaitsFor {
  readonly room: boolean;
  readonly settlement: boolean;
  readonly behind: readonly string[];
  readonly takenBy: string | null;
}

/** What the firing of a Timer was found to do: the Timers open then, and those of them that it takes away. */
interface Look {
  readonly open: ReadonlySet<string>;
  readonly takes: ReadonlySet<string>;
}

export interface WaitingTimers {
  /** For each Timer as it is set, `late` where the Run has passed its first mark. */
  readonly set: (arm: TimerArm, nowMs: number, late: boolean) => void;
  readonly isOverdue: (key: string) => boolean;
  readonly isLate: (key: string) => boolean;
  /** The Timers `view` waits for that are to fire before that of `key`, without those that hold nobody up. */
  readonly before: (view: HostView, holds: Holds, key: string) => readonly string[];
  readonly waits: (arrival: TimerArrival, waitsFor: WaitsFor) => void;
  /** Keeps what the Timer of `key` was judged to do in `view`: `after` it these waits are open. */
  readonly looked: (key: string, view: HostView, after: HostView) => void;
  /**
   * The Timer due before that of `key` which would take it away, `null` for none. One that is held, or taken away itself by one before
   * it, is none. `judge` says what `view` is after a Timer that was not judged beside that of `key` yet, `null` for one that fails.
   */
  readonly takerOf: (view: HostView, holds: Holds, key: string, judge: (earlier: TimerArrival, wait: WaitView) => HostView | null) => string | null;
  /** What the Timer of `key` waits for, of `behind` those that are still to fire before it, in their order, or `null` for one that does not wait. */
  readonly waitsFor: (view: HostView, holds: Holds, key: string) => WaitsFor | null;
  /** Whether the step of `key` is open and ends without a person, another step or the next Run. */
  readonly ends: (view: HostView, holds: Holds, key: string) => boolean;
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
export function inTurn(view: HostView, rest: ReadonlySet<string>): readonly { readonly key: string; readonly dueMs: number; readonly wait: WaitView }[] {
  return view.openWaits.flatMap((wait) => {
    const work = hostWork(wait);
    return work?.kind === WorkKind.Timer && !rest.has(work.key) ? [{ key: work.key, dueMs: work.dueMs, wait }] : [];
  }).sort((left, right) => left.dueMs - right.dueMs);
}

const heldKeys = (holds: Holds): ReadonlySet<string> => new Set(holds.open.map(({ work }) => work.key));

function lookOf(view: HostView, after: HostView | null): Look {
  const open = inTurn(view, new Set()).map(({ key }) => key);
  return { open: new Set(open), takes: new Set(after === null ? [] : takenAway(open, after)) };
}

/** Those of `timers` that `after` waits for no more. */
export function takenAway(timers: readonly string[], after: HostView): readonly string[] {
  return timers.filter((key) => awaited(after, { key }) === null);
}

/** `aside` tells the keys of the Timers that wait for a place the limit refused them (`due-steps.ts`). They hold nobody up, as the held ones. */
export function waitingTimers(aside: () => ReadonlySet<string> = () => new Set()): WaitingTimers {
  let overdue: ReadonlySet<string> = new Set();
  let late: ReadonlySet<string> = new Set();
  let waiting: readonly { readonly arrival: TimerArrival; readonly waitsFor: WaitsFor }[] = [];
  let looks: ReadonlyMap<string, Look> = new Map();
  const without = (holds: Holds): ReadonlySet<string> => new Set([...heldKeys(holds), ...aside()]);
  /** Whether the Timer that would take `waitsFor`'s away is still to fire. */
  const isTaken = (view: HostView, holds: Holds, { takenBy }: WaitsFor): boolean =>
    takenBy !== null && awaited(view, { key: takenBy }) !== null && !without(holds).has(takenBy);
  const timersOf = (view: HostView, holds: Holds) => inTurn(view, new Set([...without(holds),
    ...waiting.flatMap(({ arrival, waitsFor }) => waitsFor.room || isTaken(view, holds, waitsFor) ? [arrival.key] : [])]));
  const turnsOf = (view: HostView, holds: Holds): readonly string[] => timersOf(view, holds).map(({ key }) => key);
  const waitsFor = (view: HostView, holds: Holds, key: string): WaitsFor | null => {
    const found = waiting.find(({ arrival }) => arrival.key === key);
    return found === undefined ? null : { ...found.waitsFor, behind: turnsOf(view, holds).filter((turn) => found.waitsFor.behind.includes(turn)),
      takenBy: isTaken(view, holds, found.waitsFor) ? found.waitsFor.takenBy : null };
  };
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
    looked: (key, view, after) => { looks = new Map([...looks, [key, lookOf(view, after)]]); },
    takerOf: (view, holds, key, judge) => {
      const line = inTurn(view, without(holds));
      const gone = new Set<string>();
      for (const earlier of line.slice(0, Math.max(0, line.findIndex((timer) => timer.key === key)))) {
        if (gone.has(earlier.key)) continue;
        const known = looks.get(earlier.key);
        const look = known?.open.has(key) === true ? known
          : lookOf(view, judge({ kind: ArrivalKind.Timer, key: earlier.key, timer: earlier.wait.id, deadlineMs: earlier.dueMs }, earlier.wait));
        looks = new Map([...looks, [earlier.key, look]]);
        if (look.takes.has(key)) return earlier.key;
        for (const taken of look.takes) gone.add(taken);
      }
      return null;
    },
    waitsFor,
    ends: (view, holds, key) => {
      const its = waitsFor(view, holds, key);
      return awaited(view, { key }) !== null && !heldKeys(holds).has(key) && (its === null || !its.room && its.takenBy === null && its.behind.length === 0);
    },
    nextDueMs: (view, holds) => timersOf(view, holds)[0]?.dueMs ?? null,
    ready: (view, holds, owes) => {
      if (waiting.length === 0) return null;
      // Without those that wait for room, and those that an earlier one would take away.
      const turns = turnsOf(view, holds);
      const free = waiting.filter(({ waitsFor }) => !(waitsFor.settlement && owes) && !waitsFor.behind.some((key) => turns.includes(key)));
      const first = turns.find((key) => free.some(({ arrival }) => arrival.key === key));
      return free.find(({ arrival }) => arrival.key === first)?.arrival ?? null;
    },
    goes: ({ key }) => { waiting = waiting.filter(({ arrival }) => arrival.key !== key); },
    keep: (live) => {
      overdue = new Set([...overdue].filter((key) => live.has(key)));
      late = new Set([...late].filter((key) => live.has(key)));
      looks = new Map([...looks].filter(([key]) => live.has(key)));
      waiting = waiting.filter(({ arrival }) => live.has(arrival.key));
    },
  };
}
