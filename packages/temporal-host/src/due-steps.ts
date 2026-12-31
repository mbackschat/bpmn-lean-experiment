/**
 * Which of the steps that are due goes now: missed dates of Timers and the jobs of asynchronous continuations. The host takes them
 * from this list in the Workflow Task that finds them, since the server fires a Timer that is due already only about a second later
 * (`history.timerProcessorMaxTimeShift`, 1 s; Server 1.31.2, measured 2026-12-31). That second was also everybody else's turn and the
 * brake of every loop, so the list has both:
 *
 * Whatever comes onto the list goes to its end, what is found at one time in the order in which the waits opened. So each date takes what
 * the ones before it opened one step further. One list by date would let a person's next step, which is due now, wait for every missed
 * date, and what the dates open as well, until there are more Timers than `chainCapacity.pendingTimers`.
 *
 * There are two such lists. A step belongs to an input where automatic steps and services alone lead from that input to it, and else to
 * the date of a Timer; an input is a start, a command, a delivery or a release. As long as both have steps to go they take turns, one
 * each. So a person's next steps do not wait for sixty reminders, and the dates lose no more than every other firing to them, however many
 * inputs come. What a date leads through is on the list of the dates, since it would be opened faster than it ends if it took turns with
 * them. A Run does not know whose the steps are that it finds open, and counts them to the dates: to the inputs, they would pile up over
 * several Runs.
 *
 * Which of two may not pass the other is decided as one is judged (`waiting-timers.ts`): a step that would end the reminders of a task
 * still waits for those due before it.
 *
 * A turn is a second of Workflow time, with room for a few firings and a bounded weight. Every Timer counts, also one that Temporal
 * fired: after an outage all of a Run fire in one Workflow Task.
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
import { ArrivalKind, type Arrival, type TimerArm } from "./host-machine.js";
import type { TimerArrival } from "./waiting-timers.js";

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
}

export interface DueSteps {
  /** Something came that Event History holds and that is no Update. It begins a turn if the last one is over. */
  readonly goesOn: (at: Moment) => void;
  /** An Update came; the function returned tells of its answer. */
  readonly updateTaken: () => (at: Moment) => void;
  /** A step committed at `nowMs`, of an input unless `settles` runs it for a date. */
  readonly committed: (nowMs: number) => void;
  /** The work of all that committed is planned now, `effects` for the first time. */
  readonly plans: (effects: readonly string[]) => void;
  /** An input let go on what `key` stands for. */
  readonly released: (key: string) => void;
  /** Puts a step on the list that is due. */
  readonly set: (arm: TimerArm, at: Moment) => void;
  /** Whether `arrival`, which waited and may go now, is to go behind an Update's answer. It is put on the list then. */
  readonly follows: (arrival: TimerArrival, at: Moment) => boolean;
  /** Whether the turn has room for `arrival`, which then counts. Else it is put on the list. */
  readonly takes: (arrival: TimerArrival, weightBytes: number) => boolean;
  /** Runs `step`, which deals with `arrival`: what it opens belongs to whom `arrival` belonged. */
  readonly settles: (arrival: Arrival, nowMs: number, step: () => void) => void;
  /** Whether the turn has room. */
  readonly hasRoom: (weightBytes: number) => boolean;
  /** Whether `next` has a step. */
  readonly mayGo: (weightBytes: number) => boolean;
  /** Takes the next step from the list. */
  readonly next: (weightBytes: number) => TimerArrival | null;
  /** Whether a step waits for its turn or its place, for which a Timer is to bring the host back; `others` do without being on the list. */
  readonly waits: (weightBytes: number, others: boolean) => boolean;
  /** In how many milliseconds that Timer is to fire. */
  readonly ringInMs: (at: Moment) => number;
  /** Forgets every step that is not among `live`, the ones the host still owns. */
  readonly keep: (live: { readonly has: (key: string) => boolean }) => void;
}

export function dueSteps(): DueSteps {
  /** In the order in which they came. */
  let entries: ReadonlyMap<string, Entry> = new Map();
  /** The keys of the Timers and effects that belong to an input. */
  let ofInputs: ReadonlySet<string> = new Set();
  /** Whether the step under way belongs to a date. */
  let forDate = false;
  /** When the first step of an input committed that the work was not planned for yet, and what this was at the last plan: a wait due before is a date's. */
  let inputMs = Number.POSITIVE_INFINITY;
  let openedMs = Number.POSITIVE_INFINITY;
  let inputWent = false;
  let turn = { beganMs: Number.NEGATIVE_INFINITY, firings: 0, weightBytes: 0 };
  let updates: readonly Taken[] = [];
  /** For each element that went lately the date it went for, and when. */
  let lately: ReadonlyMap<string, { readonly dateMs: number; readonly atMs: number }> = new Map();

  const hasRoom = (weightBytes: number): boolean => turn.firings < turnFirings && weightBytes - turn.weightBytes < turnWeightBytes;
  const isFree = (entry: Entry): boolean => entry.behind.length === 0 && !entry.braked;
  /** The Updates of which Event History does not hold the answer in the Workflow Task `task`. */
  const owed = (task: number): readonly Taken[] => updates.filter(({ answeredIn }) => answeredIn === null || answeredIn === task);
  const put = ({ key, timer, deadlineMs }: TimerArm, behind: readonly Taken[], braked = false): void => {
    entries = new Map([...entries, [key, { arm: { key, timer, deadlineMs }, behind, braked }]]);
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
    committed: (nowMs) => { if (!forDate) inputMs = Math.min(inputMs, nowMs); },
    plans: (effects) => {
      openedMs = inputMs;
      inputMs = Number.POSITIVE_INFINITY;
      if (openedMs !== Number.POSITIVE_INFINITY) ofInputs = new Set([...ofInputs, ...effects]);
    },
    released: (key) => { ofInputs = new Set([...ofInputs, key]); },
    set: (arm, { nowMs, task }) => {
      if (arm.deadlineMs >= openedMs) ofInputs = new Set([...ofInputs, arm.key]);
      const last = lately.get(arm.timer.elementId);
      const comesAgain = last !== undefined && Math.abs(nowMs - last.atMs) < remembersMs;
      const braked = comesAgain && !(arm.deadlineMs > last.dateMs && arm.deadlineMs < turn.beganMs);
      put(arm, owed(task), braked);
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
    settles: (arrival, nowMs, step) => {
      forDate = !ofInputs.has(arrival.key);
      step();
      forDate = false;
      if (arrival.kind === ArrivalKind.Timer) lately = new Map([...lately, [arrival.timer.elementId, { dateMs: arrival.deadlineMs, atMs: nowMs }]]);
    },
    hasRoom,
    mayGo: (weightBytes) => hasRoom(weightBytes) && [...entries.values()].some(isFree),
    next: (weightBytes) => {
      if (!hasRoom(weightBytes)) return null;
      const free = [...entries.values()].filter(isFree);
      const ofInput = free.find(({ arm }) => ofInputs.has(arm.key));
      const ofDate = free.find(({ arm }) => !ofInputs.has(arm.key));
      const first = inputWent ? ofDate ?? ofInput : ofInput ?? ofDate;
      if (first === undefined) return null;
      inputWent = first === ofInput;
      entries = new Map([...entries].filter(([key]) => key !== first.arm.key));
      return { kind: ArrivalKind.Timer, ...first.arm };
    },
    waits: (weightBytes, others) => hasRoom(weightBytes) ? entries.size > 0 && ![...entries.values()].some(isFree) : entries.size > 0 || others,
    ringInMs: ({ nowMs, weightBytes }) =>
      isOver(nowMs) || hasRoom(weightBytes) && [...entries.values()].some(({ braked }) => !braked) ? 0 : turnMs - (nowMs - turn.beganMs),
    keep: (live) => {
      entries = new Map([...entries].filter(([key]) => live.has(key)));
      ofInputs = new Set([...ofInputs].filter((key) => live.has(key)));
    },
  };
}
