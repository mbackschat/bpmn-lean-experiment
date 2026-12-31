/**
 * Which of the steps that are due goes now: missed dates of Timers and the jobs of asynchronous continuations. The host takes them
 * from this list in the Workflow Task that finds them, since the server fires a Timer that is due already only about a second later
 * (`history.timerProcessorMaxTimeShift`, 1 s; Server 1.31.2, measured 2026-12-31). That second was also everybody else's turn and the
 * brake of every loop, so the list has both:
 *
 * A round takes each step that stood on the list at its start once, in the order of their dates; what they open is for the next round.
 * One list by date would let a person's next step, which is due now, wait for every missed date.
 *
 * A turn is a second of Workflow time, with room for as many firings as a Run has Timers and for a bounded weight. Every Timer counts,
 * also one that Temporal fired: after an outage all of a Run fire in one Workflow Task, which has 30 seconds.
 *
 * A step that went within the last minute goes again in the same turn only for a later date that was past when the turn began. Missed
 * dates are such; a step that leads back to itself is not, whether or not its loop asks a service or another instance. It waits until
 * the turn is over. The minute lets a loop through many steps go no faster than one step a second. The next Run forgets it.
 *
 * What a person's or another instance's input opened goes in a later Workflow Task than the input. Else a step that fails its Task each
 * time would take the input back with it, against which a model has its save points. A start, a service's answer and a Timer stand in
 * Event History already.
 *
 * All of it is decided as something comes that Event History holds, never by asking a clock or the Workflow Task in a condition: the
 * server drops the Task of a refused Update, and a replay would miss what was decided there.
 */
import { ArrivalKind, type TimerArm } from "./host-machine.js";
import type { HostView } from "./port.js";
import { inTurn, type TimerArrival } from "./waiting-timers.js";

export const turnMs = 1_000;
/** As many as `chainCapacity.pendingTimers`, so that each step on the list has its place in every turn. */
export const turnFirings = 64;
/** A replay takes 0.35 to 0.39 s for it on a development computer (`run-weight.ts`). */
export const turnWeightBytes = 1024 * 1024;
const remembersMs = 60_000;

/** When something came: the time and the Workflow Task (`historyLength`), and what the Run weighs. */
export interface Moment {
  readonly nowMs: number;
  readonly task: number;
  readonly weightBytes: number;
}

interface Entry {
  readonly arm: TimerArm;
  /** The Workflow Task with whose input it may not go, `null` for one that may go. */
  readonly behind: number | null;
  /** Whether it waits until the turn is over. */
  readonly braked: boolean;
}

export interface DueSteps {
  /** Something came that Event History holds and that is no input. It begins a turn if the last one is over. */
  readonly goesOn: (at: Moment) => void;
  /** An input committed. */
  readonly inputTaken: (at: Moment) => void;
  /** Puts a step on the list that is due. */
  readonly set: (arm: TimerArm, at: Moment) => void;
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
  /** In how many milliseconds a Timer is to bring the host back, `null` if nothing waits for that; `others` do without being on the list. */
  readonly ringInMs: (at: Moment, others: boolean) => number | null;
  /** Forgets every step that is not among `live`, the ones the host still owns. */
  readonly keep: (live: { readonly has: (key: string) => boolean }) => void;
}

export function dueSteps(): DueSteps {
  let entries: ReadonlyMap<string, Entry> = new Map();
  /** What is left of the round, by the keys. */
  let round: readonly string[] = [];
  let turn = { beganMs: Number.NEGATIVE_INFINITY, firings: 0, weightBytes: 0 };
  let inputTask: number | null = null;
  /** For each element that went lately the date it went for, and when. */
  let lately: ReadonlyMap<string, { readonly dateMs: number; readonly atMs: number }> = new Map();

  const hasRoom = (weightBytes: number): boolean => turn.firings < turnFirings && weightBytes - turn.weightBytes < turnWeightBytes;
  const isFree = (entry: Entry | undefined): boolean => entry !== undefined && entry.behind === null && !entry.braked;
  /** A Workflow's clock may move back, which ends a turn too, or it could last for hours. */
  const isOver = (nowMs: number): boolean => nowMs < turn.beganMs || nowMs - turn.beganMs >= turnMs;
  return {
    goesOn: ({ nowMs, task, weightBytes }) => {
      // This Workflow Task is a later one than that of an earlier input, which Event History so holds.
      entries = new Map(Array.from(entries, ([key, entry]) => [key, entry.behind === task ? entry : { ...entry, behind: null }]));
      if (!isOver(nowMs)) return;
      turn = { beganMs: nowMs, firings: 0, weightBytes };
      entries = new Map(Array.from(entries, ([key, entry]) => [key, { ...entry, braked: false }]));
      lately = new Map([...lately].filter(([, { atMs }]) => Math.abs(nowMs - atMs) < remembersMs));
    },
    inputTaken: ({ task }) => { inputTask = task; },
    set: (arm, { nowMs, task }) => {
      const last = lately.get(arm.timer.elementId);
      const comesAgain = last !== undefined && Math.abs(nowMs - last.atMs) < remembersMs;
      const braked = comesAgain && !(arm.deadlineMs > last.dateMs && arm.deadlineMs < turn.beganMs);
      entries = new Map([...entries, [arm.key, { arm, behind: task === inputTask ? task : null, braked }]]);
    },
    takes: ({ key, timer, deadlineMs }, weightBytes) => {
      if (hasRoom(weightBytes)) {
        turn = { ...turn, firings: turn.firings + 1 };
        return true;
      }
      entries = new Map([...entries, [key, { arm: { key, timer, deadlineMs }, behind: null, braked: false }]]);
      return false;
    },
    went: ({ timer, deadlineMs }, nowMs) => { lately = new Map([...lately, [timer.elementId, { dateMs: deadlineMs, atMs: nowMs }]]); },
    hasRoom,
    mayGo: (weightBytes) => hasRoom(weightBytes) && [...entries.values()].some(isFree),
    next: (view, weightBytes) => {
      if (!hasRoom(weightBytes)) return null;
      round = round.filter((key) => entries.has(key));
      if (!round.some((key) => isFree(entries.get(key)))) round = inTurn(view, new Set()).map(({ key }) => key).filter((key) => isFree(entries.get(key)));
      const first = round.find((key) => isFree(entries.get(key)));
      const entry = first === undefined ? undefined : entries.get(first);
      if (entry === undefined) return null;
      round = round.filter((key) => key !== first);
      entries = new Map([...entries].filter(([key]) => key !== first));
      return { kind: ArrivalKind.Timer, ...entry.arm };
    },
    ringInMs: ({ nowMs, weightBytes }, others) => {
      const room = hasRoom(weightBytes);
      const waiting = [...entries.values()];
      if (room ? waiting.length === 0 || waiting.some(isFree) : waiting.length === 0 && !others) return null;
      if (room && waiting.some(({ behind, braked }) => behind !== null && !braked)) return 0;
      return isOver(nowMs) ? 0 : turnMs - (nowMs - turn.beganMs);
    },
    keep: (live) => { entries = new Map([...entries].filter(([key]) => live.has(key))); },
  };
}
