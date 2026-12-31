/**
 * Which of the steps that are due goes now: missed dates of Timers and the jobs of asynchronous continuations. The host takes them
 * from this list in the Workflow Task that finds them, since the server fires a Timer that is due already only about a second later
 * (`history.timerProcessorMaxTimeShift`, 1 s; Server 1.31.2, measured 2026-12-31). That second was also everybody else's turn and the
 * brake of every loop, so the list has both:
 *
 * A round takes each step that stood on the list at its start once, in the order of their dates; what they open is for the next round.
 * One list by date would let a person's next step, which is due now, wait for every missed date.
 *
 * What is due only as it opens, as an automatic step is, has rounds of its own, and as long as both have steps to go they take turns, one
 * each. So a person's next steps do not wait for the round of sixty reminders, and the missed dates lose no more than every other firing
 * to them, however many inputs come. Which of two may not pass the other is decided as one is judged (`waiting-timers.ts`): a step that
 * would end the reminders of a task still waits for those due before it.
 *
 * A turn is a second of Workflow time, with room for a few firings and a bounded weight. Every Timer counts, also one that Temporal
 * fired: after an outage all of a Run fire in one Workflow Task. A round may so take several turns.
 *
 * A step that went within the last minute goes again in the same turn only for a later date that was past when the turn began. Missed
 * dates are such; a step that leads back to itself is not, whether or not its loop asks a service or another instance. It waits until
 * the turn is over. A loop goes so no faster than one step a second, but for one of more than 60 steps, of which each is forgotten
 * before it comes round. The next Run forgets it too.
 *
 * What is due while an Update waits for its answer goes only once that answer stands in Event History, whoever sent it: a person, another
 * instance or the starter. Else a step that fails its Task each time would take back the input, against which a model has its save
 * points, or leave the sender without a word. The same holds for a Timer that waited (`waiting-timers.ts`) and is free as an Update
 * comes. It holds for no step that was due before the Update came, and for nothing that Temporal itself hands over beside the answer:
 * a service's answer or a Timer that fired.
 *
 * All of it is decided as something comes that Event History holds, never by asking a clock or the Workflow Task in a condition: the
 * server drops the Task of a refused Update, and a replay would miss what was decided there.
 */
import { ArrivalKind, type TimerArm } from "./host-machine.js";
import type { HostView } from "./port.js";
import { inTurn, type TimerArrival } from "./waiting-timers.js";

export const turnMs = 1_000;
/**
 * Not `chainCapacity.pendingTimers`: a Worker has up to 100 Workflow Tasks under way (`workflowPolls`) on one thread, which takes them one
 * after another, and each has 30 s from the moment the server hands it over. After an outage a hundred instances may ask for a full turn at
 * the same time, and everybody else's input waits behind them. With a hundred instances of 40 Timers on GitHub's machines the longest Task
 * took 10.8 s at 12 firings, 24.2 s at 25, and at 64 it took 29.0 s and two ran out (hosted run 53050287023, 2026-12-31).
 */
export const turnFirings = 12;
/** At 0.35 to 0.39 s for each MiB (`run-weight.ts`), and twice that on GitHub's machines, as long as `turnFirings`. A heavier step goes alone. */
export const turnWeightBytes = 128 * 1024;
const remembersMs = 60_000;

/** When something came: the time and the Workflow Task (`historyLength`), and what the Run weighs. */
export interface Moment {
  readonly nowMs: number;
  readonly task: number;
  readonly weightBytes: number;
}

/** An Update that the Run took, with the Workflow Task that answered it, `null` before. */
interface Taken { answeredIn: number | null }

interface Entry {
  readonly arm: TimerArm;
  /** The Updates whose answers are to stand in Event History before it goes. */
  readonly behind: readonly Taken[];
  /** Whether it waits until the turn is over. */
  readonly braked: boolean;
  /** Whether it was due only as it opened. */
  readonly fresh: boolean;
}

export interface DueSteps {
  /** Something came that Event History holds and that is no Update. It begins a turn if the last one is over. */
  readonly goesOn: (at: Moment) => void;
  /** An Update came; the function returned tells of its answer. */
  readonly updateTaken: () => (at: Moment) => void;
  /** Puts a step on the list that is due, `fresh` where it was due only as it opened. */
  readonly set: (arm: TimerArm, at: Moment, fresh: boolean) => void;
  /** Whether `arrival`, which waited and may go now, is to go behind an Update's answer. It is put on the list then. */
  readonly follows: (arrival: TimerArrival, at: Moment) => boolean;
  /** Whether the turn has room for `arrival`, which then counts. Else it is put on the list. */
  readonly takes: (arrival: TimerArrival, weightBytes: number) => boolean;
  /** `arrival` fired. */
  readonly went: (arrival: TimerArrival, nowMs: number) => void;
  /** Whether the turn has room. */
  readonly hasRoom: (weightBytes: number) => boolean;
  /** Whether `next` has a step. */
  readonly mayGo: (weightBytes: number) => boolean;
  /** Takes the next step from the list. */
  readonly next: (view: HostView, weightBytes: number) => TimerArrival | null;
  /** Whether a step waits for its turn or its place, for which a Timer is to bring the host back; `others` do without being on the list. */
  readonly waits: (weightBytes: number, others: boolean) => boolean;
  /** In how many milliseconds that Timer is to fire. */
  readonly ringInMs: (at: Moment) => number;
  /** Forgets every step that is not among `live`, the ones the host still owns. */
  readonly keep: (live: { readonly has: (key: string) => boolean }) => void;
}

export function dueSteps(): DueSteps {
  let entries: ReadonlyMap<string, Entry> = new Map();
  /** What is left of the round of the missed dates and of that of the fresh steps, by the keys. */
  let rounds: Readonly<Record<"missed" | "fresh", readonly string[]>> = { missed: [], fresh: [] };
  let freshWent = false;
  let turn = { beganMs: Number.NEGATIVE_INFINITY, firings: 0, weightBytes: 0 };
  let updates: readonly Taken[] = [];
  /** For each element that went lately the date it went for, and when. */
  let lately: ReadonlyMap<string, { readonly dateMs: number; readonly atMs: number }> = new Map();

  const hasRoom = (weightBytes: number): boolean => turn.firings < turnFirings && weightBytes - turn.weightBytes < turnWeightBytes;
  const isFree = (entry: Entry): boolean => entry.behind.length === 0 && !entry.braked;
  /** The Updates of which Event History does not hold the answer in the Workflow Task `task`. */
  const owed = (task: number): readonly Taken[] => updates.filter(({ answeredIn }) => answeredIn === null || answeredIn === task);
  const put = ({ key, timer, deadlineMs }: TimerArm, behind: readonly Taken[], braked = false, fresh = false): void => {
    entries = new Map([...entries, [key, { arm: { key, timer, deadlineMs }, behind, braked, fresh }]]);
  };
  /** A Workflow's clock may move back, which ends a turn too, or it could last for hours. */
  const isOver = (nowMs: number): boolean => nowMs < turn.beganMs || nowMs - turn.beganMs >= turnMs;
  return {
    goesOn: ({ nowMs, task, weightBytes }) => {
      updates = owed(task);
      entries = new Map(Array.from(entries, ([key, entry]) => [key, { ...entry, behind: entry.behind.filter((update) => updates.includes(update)) }]));
      if (!isOver(nowMs)) return;
      turn = { beganMs: nowMs, firings: 0, weightBytes };
      entries = new Map(Array.from(entries, ([key, entry]) => [key, { ...entry, braked: false }]));
      lately = new Map([...lately].filter(([, { atMs }]) => Math.abs(nowMs - atMs) < remembersMs));
    },
    updateTaken: () => {
      const update: Taken = { answeredIn: null };
      updates = [...updates, update];
      return ({ task }) => {
        update.answeredIn = task;
        updates = owed(task);
      };
    },
    set: (arm, { nowMs, task }, fresh) => {
      const last = lately.get(arm.timer.elementId);
      const comesAgain = last !== undefined && Math.abs(nowMs - last.atMs) < remembersMs;
      const braked = comesAgain && !(arm.deadlineMs > last.dateMs && arm.deadlineMs < turn.beganMs);
      put(arm, owed(task), braked, fresh);
    },
    follows: (arrival, { task }) => {
      const behind = owed(task);
      if (behind.length > 0) put(arrival, behind);
      return behind.length > 0;
    },
    takes: (arrival, weightBytes) => {
      if (hasRoom(weightBytes)) {
        turn = { ...turn, firings: turn.firings + 1 };
        return true;
      }
      put(arrival, []);
      return false;
    },
    went: ({ timer, deadlineMs }, nowMs) => { lately = new Map([...lately, [timer.elementId, { dateMs: deadlineMs, atMs: nowMs }]]); },
    hasRoom,
    mayGo: (weightBytes) => hasRoom(weightBytes) && [...entries.values()].some(isFree),
    next: (view, weightBytes) => {
      if (!hasRoom(weightBytes)) return null;
      const free = inTurn(view, new Set()).flatMap(({ key }) => {
        const entry = entries.get(key);
        return entry !== undefined && isFree(entry) ? [{ key, ...entry }] : [];
      });
      const fresh = free.some((entry) => entry.fresh) && !(freshWent && free.some((entry) => !entry.fresh));
      const line = free.filter((entry) => entry.fresh === fresh);
      const which = fresh ? "fresh" : "missed";
      const left = line.filter(({ key }) => rounds[which].includes(key));
      const [first, ...others] = left.length > 0 ? left : line;
      if (first === undefined) return null;
      freshWent = fresh;
      rounds = { ...rounds, [which]: others.map(({ key }) => key) };
      entries = new Map([...entries].filter(([key]) => key !== first.key));
      return { kind: ArrivalKind.Timer, ...first.arm };
    },
    waits: (weightBytes, others) => hasRoom(weightBytes) ? entries.size > 0 && ![...entries.values()].some(isFree) : entries.size > 0 || others,
    ringInMs: ({ nowMs, weightBytes }) =>
      isOver(nowMs) || hasRoom(weightBytes) && [...entries.values()].some(({ braked }) => !braked) ? 0 : turnMs - (nowMs - turn.beganMs),
    keep: (live) => { entries = new Map([...entries].filter(([key]) => live.has(key))); },
  };
}
