/**
 * What a Run tells of its steps that are due and wait (`WaitingSteps`), read of its present state alone: a Query changes nothing,
 * and it has no clock, since it is answered by that of the Run's last Workflow Task. So each step is told with its date, and
 * who reads the answer judges how late it is.
 */
import { WaitingCause, type HostSnapshot, type WaitingStep } from "./host-contract.js";
import type { Holds } from "./held-steps.js";
import { WorkKind, awaited, hostWork } from "./host-machine.js";
import type { HostView, OccurrenceId } from "./port.js";
import type { WaitingTimers } from "./waiting-timers.js";

/** How many steps, and how many calls, an answer names. */
const named = 64;
/** How long after the date of a step that waits for Signals a reading is asked for: `engine-api` tells a step once it is so late. */
const lookAfterMs = 60_000;

/** The service steps and Scripts that the Run does not start, by the keys of their work, each with its date. */
export type HeldBack = ReadonlyMap<string, number>;

/**
 * The service steps and Scripts of `view` that a Run which has to continue as new leaves to the next one: all but those that
 * `goesOn` names. One without a date of its own is due since the Run `before` first left it so. The repeat of a failed step has
 * the date of that repeat, which may lie ahead: nothing happens in the Run when it comes.
 */
export function heldBack(before: HeldBack, view: HostView, goesOn: (key: string) => boolean, nowMs: number): HeldBack {
  return new Map(view.openWaits.flatMap((wait) => {
    const work = hostWork(wait);
    return work?.kind !== WorkKind.Effect || goesOn(work.key) ? [] : [[work.key, work.dueMs ?? before.get(work.key) ?? nowMs] as const];
  }));
}

/** What of a Run says why its steps wait. */
export interface Waiting {
  readonly view: HostView;
  readonly holds: Holds;
  /** Whether the instance owes a Signal. */
  readonly owes: boolean;
  readonly timers: WaitingTimers;
  /** The key of the step that the one of a key waits for, so that there is a place for what it opens (`due-steps.ts`), `null` for none. */
  readonly restsBehind: (key: string) => string | null;
  /** Whether the Activity of a step's work is out, by the key of that work. */
  readonly isOut: (key: string) => boolean;
  readonly back: HeldBack;
}

/**
 * The members of the snapshot that tell of waiting steps, and in `heldBack` whether the work of a key is among the steps told.
 * Where no Activity is out nothing waits for one: such a Run is about to continue as new.
 */
export function toldWaiting({ view, holds, owes, timers, restsBehind, isOut, back }: Waiting): {
  readonly told: Pick<HostSnapshot, "waitingSteps" | "lookAgainAtMs">; readonly heldBack: (key: string) => boolean;
} {
  const works = view.openWaits.flatMap((wait) => {
    const work = hostWork(wait);
    return work === null ? [] : [{ occurrence: wait.id, work }];
  });
  const calls: readonly OccurrenceId[] = works.filter(({ work }) => work.kind === WorkKind.Effect && isOut(work.key)).map(({ occurrence }) => occurrence);
  const isHeldBack = (key: string): boolean => calls.length > 0 && back.has(key);
  const steps: readonly WaitingStep[] = works.flatMap(({ occurrence, work: { key, dueMs } }): readonly WaitingStep[] => {
    if (isHeldBack(key)) return [{ occurrence, dueMs: back.get(key)!, cause: WaitingCause.Calls }];
    const ending = restsBehind(key);
    const ends = ending === null ? null : awaited(view, { key: ending });
    const followsDueMs = ends === null ? null : hostWork(ends)?.dueMs ?? null;
    if (ends !== null && followsDueMs !== null && dueMs !== null) return [{ occurrence, dueMs, cause: WaitingCause.FreePlace, follows: ends.id, followsDueMs }];
    const waitsFor = timers.waitsFor(view, holds, key);
    if (waitsFor === null || dueMs === null) return [];
    const taker = waitsFor.takenBy === null ? null : awaited(view, { key: waitsFor.takenBy });
    if (taker !== null) return [{ occurrence, dueMs, cause: WaitingCause.EarlierDates, follows: taker.id }];
    if (waitsFor.room) return calls.length === 0 ? [] : [{ occurrence, dueMs, cause: WaitingCause.Calls }];
    const [first] = waitsFor.behind;
    const follows = first === undefined ? null : awaited(view, { key: first });
    if (follows !== null) return [{ occurrence, dueMs, cause: WaitingCause.EarlierDates, follows: follows.id }];
    return waitsFor.settlement && owes ? [{ occurrence, dueMs, cause: WaitingCause.EarlierSignals }] : [];
  }).sort((one, other) => one.dueMs - other.dueMs);
  const [first, ...rest] = steps.slice(0, named);
  const next = owes ? timers.nextDueMs(view, holds) : null;
  return { heldBack: isHeldBack, told: {
    ...(first === undefined ? {} : { waitingSteps: { steps: [first, ...rest], moreSteps: Math.max(0, steps.length - named),
      awaitedCalls: calls.slice(0, named), moreAwaitedCalls: Math.max(0, calls.length - named) } }),
    ...(next === null ? {} : { lookAgainAtMs: next + lookAfterMs }),
  } };
}
