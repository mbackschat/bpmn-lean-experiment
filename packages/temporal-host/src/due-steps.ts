/**
 * Which of the steps that are due goes now: missed dates of Timers and the jobs of asynchronous continuations. The host takes them
 * from this list in the Workflow Task that finds them, since the server fires a Timer that is due already only about a second later
 * (`history.timerProcessorMaxTimeShift`, 1 s; Server 1.31.2, measured 2026-12-31). That second was also everybody else's turn and the
 * brake of every loop, so the list has both:
 *
 * Whatever comes onto the list goes to its end, what is found at one time in the order in which the waits opened, and what a new Run finds
 * of the last one by date (`reconcile` in `workflow-host.ts`). So each date takes what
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
 * A step of a date that would leave more Timers open than there were, and more than the limit without `keptFree`, waits for all that is due
 * already, or else for the Timer that ends next; then the one with the earliest date goes. Without it dates would be made up for faster
 * than what they open can end, until the host holds the one that meets the limit. What a firing opens the host does not foretell: it
 * reads it off the candidate that it judges in any case. While there is a place left the waiting is a precaution: a step waits once, for
 * what ends within `precautionMs`, and no longer than it is late already. One that the limit would refuse waits on, as long as something
 * ends within `endsWithinMs`, since it would be held else. The steps of an element of which one waited wait unasked until then, as each
 * question weighs as much as a firing; the others are asked, so that a deadline among them goes.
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
import { CapacityBound, capacityCode, chainCapacity } from "./capacity.js";
import { ArrivalKind, type Arrival, type TimerArm } from "./host-machine.js";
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
/** Of the places for Timers those that the dates leave to what people do meanwhile, whose input is refused where there is none. */
const keptFree = 8;
const precautionMs = 60_000;
const endsWithinMs = 3_600_000;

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

/** What judging a step found: the view after it, or the code it is refused with. */
export type Verdict = { readonly committed: true; readonly view: HostView } | { readonly committed: false; readonly code: string };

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
  /**
   * Whether `arrival`, which `judged` says the outcome of in `view`, waits until another step has ended, so that there is a place for
   * what it opens. It is put on the list then.
   */
  readonly rests: (arrival: TimerArrival, view: HostView, judged: Verdict, nowMs: number) => boolean;
  /** The key of the step that the one of `key` waits for like that, `null` for none. */
  readonly restsBehind: (key: string) => string | null;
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

/** `ends` says whether the step of a key is open and goes without waiting for another one. */
export function dueSteps(ends: (key: string) => boolean): DueSteps {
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

  /** The keys of the steps that waited for a place, the elements of all such in this Run, and the key they wait for. */
  let rested: ReadonlySet<string> = new Set();
  let crowding: ReadonlySet<string> = new Set();
  let awaitedEnd: string | null = null;

  /** Whether the step of `key` is on the list and of an element whose steps wait. None waits for such a one, or they would wait for each other. */
  const isCrowding = (key: string): boolean => crowding.has(entries.get(key)?.arm.timer.elementId ?? "");
  const isShut = (key: string): boolean => awaitedEnd !== null && isCrowding(key) && !isCrowding(awaitedEnd) && ends(awaitedEnd);
  const hasRoom = (weightBytes: number): boolean => turn.firings < turnFirings && weightBytes - turn.weightBytes < turnWeightBytes;
  const isFree = (entry: Entry): boolean => entry.behind.length === 0 && !entry.braked && !isShut(entry.arm.key);
  /** Those that a Timer has to bring the host back for: the others go once a step has ended. */
  const ringing = (): readonly Entry[] => [...entries.values()].filter(({ arm }) => !isShut(arm.key));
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
    rests: (arrival, view, judged, nowMs) => {
      if (ofInputs.has(arrival.key) || !judged.committed && judged.code !== capacityCode(CapacityBound.PendingTimers)) return false;
      const open = inTurn(view, new Set());
      if (judged.committed) {
        const after = inTurn(judged.view, new Set()).length;
        if (after <= open.length || after <= chainCapacity.pendingTimers - keptFree || rested.has(arrival.key)) return false;
      }
      const byMs = nowMs + (judged.committed ? Math.min(precautionMs, Math.max(0, nowMs - arrival.deadlineMs)) : endsWithinMs);
      // One that repeats ends no wait for good: its next date takes the place.
      const ending = open.filter(({ key, dueMs, wait }) => key !== arrival.key && dueMs <= byMs && wait.period === undefined && !isCrowding(key) && ends(key));
      // All that is due goes first, or each date would be judged twice.
      const next = ending.findLast(({ dueMs }) => dueMs <= nowMs) ?? ending[0];
      if (next === undefined) return false;
      rested = new Set([...rested, arrival.key]);
      crowding = new Set([...crowding, arrival.timer.elementId]);
      awaitedEnd = next.key;
      put(arrival, []);
      return true;
    },
    restsBehind: (key) => entries.has(key) && isShut(key) ? awaitedEnd : null,
    hasRoom,
    mayGo: (weightBytes) => hasRoom(weightBytes) && [...entries.values()].some(isFree),
    next: (weightBytes) => {
      if (!hasRoom(weightBytes)) return null;
      const free = [...entries.values()].filter(isFree);
      const ofInput = free.find(({ arm }) => ofInputs.has(arm.key));
      const ofDates = free.filter(({ arm }) => !ofInputs.has(arm.key));
      const ofDate = ofDates.filter(({ arm }) => rested.has(arm.key)).sort((one, other) => one.arm.deadlineMs - other.arm.deadlineMs)[0] ?? ofDates[0];
      const first = inputWent ? ofDate ?? ofInput : ofInput ?? ofDate;
      if (first === undefined) return null;
      inputWent = first === ofInput;
      entries = new Map([...entries].filter(([key]) => key !== first.arm.key));
      return { kind: ArrivalKind.Timer, ...first.arm };
    },
    waits: (weightBytes, others) => {
      const due = ringing();
      return hasRoom(weightBytes) ? due.length > 0 && !due.some(isFree) : due.length > 0 || others;
    },
    ringInMs: ({ nowMs, weightBytes }) =>
      isOver(nowMs) || hasRoom(weightBytes) && ringing().some(({ braked }) => !braked) ? 0 : turnMs - (nowMs - turn.beganMs),
    keep: (live) => {
      entries = new Map([...entries].filter(([key]) => live.has(key)));
      ofInputs = new Set([...ofInputs].filter((key) => live.has(key)));
      rested = new Set([...rested].filter((key) => live.has(key)));
    },
  };
}
