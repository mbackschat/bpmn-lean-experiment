/**
 * Which of the steps that an input leads to go without a Timer of Temporal, and when. The server fires a Timer that is due already only
 * about a second later (`history.timerProcessorMaxTimeShift`, 1 s; Server 1.31.2, measured 2026-12-31), so that a person waited a second
 * for each automatic step behind a completion. The host takes those steps from this list instead, in the order in which they opened.
 *
 * A step belongs to an input where automatic steps and services alone lead from that input to it; an input is a start, a command, a
 * delivery or a release. Every other step is the date of a Timer, and Temporal fires it. So missed dates keep that second, which lets
 * what one date opens end before the next goes: taken from a list they fill the places for Timers (`chainCapacity.pendingTimers`) faster
 * than those come free, which refuses a person's input and brings dates out of their order (stand-in for Temporal, 2027-01-01). A Run does
 * not know whose the steps are that it finds open, and leaves them to Temporal too.
 *
 * The second was also the brake of every loop and everybody else's turn, so the list has both. A turn is a second of Workflow time. What is
 * on the list as it begins goes in it, as Temporal would fire it by then. What opens during the turn goes in the same one while there is
 * room, unless its element went within the last minute, as it does in a loop. So no step waits longer here than for a Timer of its own,
 * and a loop goes no faster than one step a second, but for one of more than 60 steps, of which each is forgotten before it comes round.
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
import { chainCapacity } from "./capacity.js";
import { ArrivalKind, type Arrival, type TimerArm } from "./host-machine.js";
import type { TimerArrival } from "./waiting-timers.js";

export const turnMs = 1_000;
/**
 * The room of a turn for what opens in it, beside as many steps as there are places for Timers: what these bytes weigh takes 0.4 s on GitHub's
 * machines, twice the 0.35 to 0.39 s for each MiB of `run-weight.ts`. Of a row of steps Temporal has one in a Workflow Task, and here
 * one Task has as many as fit. A Worker takes the Tasks of all its instances one after another, and each has 30 s: a Signal to a hundred
 * instances that each fill a turn so takes about 40 s (calculated), and some of their Tasks run out and are taken again.
 */
export const turnWeightBytes = 512 * 1024;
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
  /** The turn in which it came. */
  readonly turn: number;
  /** Whether its element went lately. */
  readonly comesAgain: boolean;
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
  /** Whether `arm` is due and belongs to an input. It is put on the list then, and else it needs a Timer. */
  readonly takes: (arm: TimerArm, at: Moment) => boolean;
  /** Whether `arrival`, which waited and may go now, is to go behind an Update's answer. It is put on the list then. */
  readonly follows: (arrival: TimerArrival, at: Moment) => boolean;
  /** Runs `step`, which deals with `arrival`: what it opens belongs to whom `arrival` belonged. */
  readonly settles: (arrival: Arrival, nowMs: number, step: () => void) => void;
  /** Whether `next` has a step. */
  readonly mayGo: (weightBytes: number) => boolean;
  /** Takes the next step from the list. */
  readonly next: (weightBytes: number) => TimerArrival | null;
  /** In how many milliseconds a Timer is to bring the host back for the steps that may not go yet, `null` for none. */
  readonly ringInMs: (at: Moment) => number | null;
  /** Forgets every step that is not among `live`, the ones the host still owns. */
  readonly keep: (live: { readonly has: (key: string) => boolean }) => void;
}

export function dueSteps(): DueSteps {
  /** In the order in which they came. */
  let entries: ReadonlyMap<string, Entry> = new Map();
  /** The keys of the steps and effects that belong to an input. */
  let ofInputs: ReadonlySet<string> = new Set();
  /** Whether the step under way belongs to a date. */
  let forDate = false;
  /** When the first step of an input committed that the work was not planned for yet, and what this was at the last plan: a wait due before is a date's. */
  let inputMs = Number.POSITIVE_INFINITY;
  let openedMs = Number.POSITIVE_INFINITY;
  let turn = { number: 0, beganMs: Number.NEGATIVE_INFINITY, firings: 0, weightBytes: 0 };
  let updates: readonly Taken[] = [];
  /** For each element of which a step went from the list lately, when. */
  let lately: ReadonlyMap<string, number> = new Map();

  const isOfTurn = ({ turn: came, comesAgain }: Entry, weightBytes: number): boolean => came < turn.number ||
    !comesAgain && turn.firings < chainCapacity.pendingTimers && weightBytes - turn.weightBytes < turnWeightBytes;
  const free = (weightBytes: number): Entry | undefined => [...entries.values()].find((entry) => entry.behind.length === 0 && isOfTurn(entry, weightBytes));
  /** The Updates of which Event History does not hold the answer in the Workflow Task `task`. */
  const owed = (task: number): readonly Taken[] => updates.filter(({ answeredIn }) => answeredIn === null || answeredIn === task);
  const put = ({ key, timer, deadlineMs }: TimerArm, behind: readonly Taken[], comesAgain = false): void => {
    entries = new Map([...entries, [key, { arm: { key, timer, deadlineMs }, behind, turn: turn.number, comesAgain }]]);
  };
  /** A Workflow's clock may move back, which ends a turn too, or it could last for hours. */
  const isOver = (nowMs: number): boolean => nowMs < turn.beganMs || nowMs - turn.beganMs >= turnMs;
  return {
    goesOn: ({ nowMs, task, weightBytes }) => {
      updates = owed(task);
      entries = new Map(Array.from(entries, ([key, entry]) => [key, { ...entry, behind: entry.behind.filter((update) => updates.includes(update)) }]));
      if (!isOver(nowMs)) return;
      turn = { number: turn.number + 1, beganMs: nowMs, firings: 0, weightBytes };
      lately = new Map([...lately].filter(([, atMs]) => Math.abs(nowMs - atMs) < remembersMs));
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
    takes: (arm, { nowMs, task }) => {
      if (arm.deadlineMs > nowMs || arm.deadlineMs < openedMs) return false;
      ofInputs = new Set([...ofInputs, arm.key]);
      const wentMs = lately.get(arm.timer.elementId);
      put(arm, owed(task), wentMs !== undefined && Math.abs(nowMs - wentMs) < remembersMs);
      return true;
    },
    follows: (arrival, { task }) => {
      const behind = owed(task);
      if (behind.length > 0) put(arrival, behind);
      return behind.length > 0;
    },
    settles: (arrival, nowMs, step) => {
      forDate = !ofInputs.has(arrival.key);
      step();
      if (!forDate && arrival.kind === ArrivalKind.Timer) lately = new Map([...lately, [arrival.timer.elementId, nowMs]]);
      forDate = false;
    },
    mayGo: (weightBytes) => free(weightBytes) !== undefined,
    next: (weightBytes) => {
      const first = free(weightBytes);
      if (first === undefined) return null;
      turn = { ...turn, firings: turn.firings + 1 };
      entries = new Map([...entries].filter(([key]) => key !== first.arm.key));
      return { kind: ArrivalKind.Timer, ...first.arm };
    },
    ringInMs: ({ nowMs, weightBytes }) => {
      if (entries.size === 0 || free(weightBytes) !== undefined) return null;
      return isOver(nowMs) || [...entries.values()].some((entry) => isOfTurn(entry, weightBytes)) ? 0 : turnMs - (nowMs - turn.beganMs);
    },
    keep: (live) => {
      entries = new Map([...entries].filter(([key]) => live.has(key)));
      ofInputs = new Set([...ofInputs].filter((key) => live.has(key)));
    },
  };
}
