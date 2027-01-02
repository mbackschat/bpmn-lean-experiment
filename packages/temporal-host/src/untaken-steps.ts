/**
 * The steps whose work no Worker has taken, and those whose service lets every call run out. Nothing in the engine knows of them: a Workflow is not told whether its Activity
 * was started, and nobody refuses a deployment whose handlers no Worker serves, so such a step waits without an error. Only
 * the server knows, and it is asked when somebody reads (`ProcessHost.describe`); state and history gain nothing. Nor is a
 * Workflow told of a call that ran out before the Activity is an hour old (`handler-errors.ts`).
 *
 * It says that nobody took the step, never that no Worker runs. The Task Queue's pollers would not say that either: a Worker
 * reserves a place for the task before it polls (`@temporalio/core-bridge` 1.27.0,
 * `sdk-core/crates/sdk-core/src/pollers/poll_buffer.rs`), so one whose places are all taken polls no more, while one that
 * died stays listed for five minutes (`matching.PollerHistoryTTL`, Temporal Server 1.31.2).
 */
import { scriptProtocol } from "@bpmn-lean/kernel";

import { loanTerms } from "./effect-slots.js";
import type { HandlerKey } from "./handler-contract.js";
import { handlerQueue } from "./handler-queue.js";
import { sameOccurrence } from "./held-steps.js";
import type { HostSnapshot } from "./host-contract.js";
import { WorkKind, hostWork, type EffectRun } from "./host-machine.js";
import type { WaitView } from "./port.js";
import { pausedBeforeMs } from "./retry-pauses.js";

/** How the server says that an Activity stands with the Workers. */
export enum PendingStand {
  /** In its queue, or in the pause before its next attempt, which `scheduledAtMs` then has still ahead. */
  Waiting = "waiting",
  Taken = "taken",
  /** Its cancellation is requested: the step ended, and nobody need take it. */
  Over = "over",
  /** Somebody paused it on the server, which hides whether a Worker would take it, or the state is none this host knows. */
  Unknown = "unknown",
}

/** One pending Activity that does a step's work, as the server describes it. */
export interface PendingStep {
  /** Unique within a Run. */
  readonly id: string;
  readonly activity: EffectRun["activity"];
  readonly taskQueue: string;
  readonly stand: PendingStand;
  /** From 1. */
  readonly attempt: number;
  /** When this attempt entered its queue, or will after a pause, by the server's clock. */
  readonly scheduledAtMs: number;
  /** Whether it is a Script whose attempt before this one got no process (`ScriptNotBegun`). */
  readonly notBegun: boolean;
  /** Whether its handler let the time of the attempt before this one pass (`handlerTimeoutType`). */
  readonly unanswered: boolean;
  /** Whether the Worker of the attempt before this one gave no sign of life any more: it ended, hung or was cut off, which the server does not tell apart. */
  readonly lost: boolean;
}

export enum UntakenReason {
  /** No Worker took it since it became due. What came before, such as a run that failed or was held, may have been taken. */
  NotTaken = "notTaken",
  /** An attempt was taken and ended without a result, as where its Worker died, and nobody took the next one. */
  NextAttemptNotTaken = "nextAttemptNotTaken",
  /** A Script that Workers took again and again, the last time without a process to evaluate it in. */
  NotBegun = "notBegun",
  /** Workers called its handler again and again, and the last call that ended got no answer in its time. */
  Unanswered = "unanswered",
  /** Workers took it again and again without a result, and the last one gave no sign of life any more. */
  WorkerLost = "workerLost",
}

/** A step of a model. `calledProcessId` is the called Process it belongs to, `null` for one of the instance's own Process. */
export interface UntakenElement {
  readonly elementId: string;
  readonly calledProcessId: string | null;
}

/** The untaken steps of one instance that wait for one handler for one reason. */
export interface UntakenSteps {
  /** `null` for Scripts, which every Worker of the engine evaluates. */
  readonly handler: HandlerKey | null;
  readonly reason: UntakenReason;
  /** At least one. A step without an Activity is not counted: a Run that drains starts none. */
  readonly steps: number;
  /** Since when the one that waits longest does. */
  readonly sinceMs: number;
  readonly elements: readonly UntakenElement[];
  /** Whether only some of the open steps of `elements` wait so: the server names an Activity's queue, not its step. */
  readonly among: boolean;
}

/** `known` is whether the server told of every pending Activity of a step how it stands; without that, `untaken` lacks some. */
export interface UntakenReading {
  readonly known: boolean;
  readonly untaken: readonly UntakenSteps[];
}

/**
 * How long a step waits before it counts: more than the longest pause between two attempts (`transportRetry`, one minute) and
 * than a release that replaces the Workers needs, which is a guess. Too late is better here than wrong.
 */
export const untakenAfterMs = 300_000;

/**
 * How many attempts of a handler's Activity must have ended before the last one's silence, or the loss of its Worker, counts. With the 30 seconds of a handler
 * that names no time that is three minutes, which a service that restarts seldom needs, and with up to eleven minutes for a call it
 * is within the hour after which attempts count from 1 again. A judgement of 2026-12-31. Where calls take longer, the slot that comes back tells.
 */
export const unansweredCalls = 5;

/** What the work of an effect waits for: a handler's queue, or the evaluation of Scripts, which is one line whatever its queue. */
const place = (activity: EffectRun["activity"], taskQueue: string): string => activity === "evaluateScript" ? activity : taskQueue;

/**
 * Since when `step` waits: this attempt for a Worker, or, where the one before got no process, the step itself for one. The
 * latter counts only the pauses between its attempts, which the server does not tell, so it is never too early.
 */
const waitsSinceMs = (step: PendingStep): number => step.notBegun ? pausedSinceMs(step) : step.scheduledAtMs;

/** A time at which the Activity of `step` surely stood already: the pauses before this attempt alone ago, since the server tells neither its beginning nor how long the attempts took. */
const pausedSinceMs = ({ attempt, scheduledAtMs }: PendingStep): number => scheduledAtMs - pausedBeforeMs(attempt);

/** The key of the called definition `wait` belongs to, which a wait of the instance's own Process does not name. */
function calledProcessId({ id, definition }: WaitView): string | null {
  if (definition === undefined || definition === null) return null;
  if (typeof definition === "object" && "key" in definition && typeof definition.key === "string") return definition.key;
  throw new TypeError(`the open wait of ${id.elementId} names a called definition without a key`);
}

/**
 * The untaken steps of the instance `snapshot` shows, at `nowMs` of the reader's clock. The server and the instance answer
 * one after the other, so a step may end or open between them: what waits by the answer `first` counts only if it waits
 * unchanged in the answer `again` gives after `snapshot`, for then its step was open in it. A later attempt has a time of its
 * own, so the Activity and its time tell whether it is the same wait. `again` answers `undefined` once
 * the chain runs no more, and is asked only when there is something to tell. An answer is `null` where it was incomplete.
 *
 * A step that gave its slot back waits anew or has no Activity, so there the instance's word counts (`HostSnapshot.slots`), but
 * for as many of the handler's steps as may have been taken by then. Where a Worker had the step to the last, the instance does not
 * know that it is untaken, and the server's word counts as for any other. Its new Activity counts attempts from 1 again, so the
 * instance also tells whether a Worker had it before. Where the server leaves open which steps of a handler wait, as many as
 * can be are told as such, since of one of them its handler may have acted.
 *
 * A step whose handler does not answer, or whose Workers are lost at each call, is told from the answers there are: what it says was so at the first of them, though the step
 * may have ended just after. Once it gave a slot back the instance's word counts, until nobody takes its new Activity any more.
 */
export async function readUntakenSteps(first: readonly PendingStep[] | null, { view, holds, slots: { givenBack } }: HostSnapshot, engineQueue: string, nowMs: number,
  again: () => Promise<readonly PendingStep[] | null | undefined>): Promise<UntakenReading> {
  if (first === null) return { known: false, untaken: [] };
  let known = first.every(({ stand }) => stand !== PendingStand.Unknown);
  const candidates = first.filter((step) => step.stand === PendingStand.Waiting && nowMs - waitsSinceMs(step) >= untakenAfterMs);
  const second = candidates.length === 0 && givenBack.every(({ sinceMs }) => sinceMs === null) ? first : await again();
  if (second === undefined) return { known: true, untaken: [] };
  if (second === null) return { known: false, untaken: [] };
  known &&= second.every(({ stand }) => stand !== PendingStand.Unknown);
  const waiting = new Map<string, PendingStep[]>();
  for (const step of candidates) {
    const now = second.find(({ id, scheduledAtMs }) => id === step.id && scheduledAtMs === step.scheduledAtMs);
    if (now?.stand !== PendingStand.Waiting) continue;
    const at = place(step.activity, step.taskQueue);
    waiting.set(at, [...waiting.get(at) ?? [], step]);
  }
  /** By queue, how many Activities a Worker had, or may have had, while the instance answered. */
  const taken = new Map<string, number>();
  // One that waits for a later attempt had a Worker for the one before, and is untaken only once this one has waited long too.
  const others = second.filter(({ stand, attempt, scheduledAtMs }) => stand !== PendingStand.Waiting || (attempt > 1 && nowMs - scheduledAtMs < untakenAfterMs));
  for (const step of [...others, ...first.filter(({ id, stand }) => !others.some((other) => other.id === id) &&
    (stand !== PendingStand.Waiting || !second.some((other) => other.id === id)))]) {
    const at = place(step.activity, step.taskQueue);
    taken.set(at, (taken.get(at) ?? 0) + 1);
  }
  /** By queue, the steps that gave a slot back; only the `certain` ones have that queue for sure. */
  const returned = new Map<string, { readonly sinceMs: number; readonly taken: boolean; readonly certain: boolean }[]>();
  /** By queue, the Activities whose handler was called often enough without an answer or lost its Worker, but for those that nobody takes any more. */
  const silent = new Map<string, PendingStep[]>();
  for (const step of second) {
    const begun = step.stand === PendingStand.Taken || step.stand === PendingStand.Waiting && nowMs - step.scheduledAtMs < untakenAfterMs;
    if (!begun || !(step.unanswered || step.lost) || step.attempt <= unansweredCalls || !first.some(({ id }) => id === step.id)) continue;
    silent.set(step.taskQueue, [...silent.get(step.taskQueue) ?? [], step]);
  }
  /** By queue, how many steps gave a slot back that a Worker had to the last, which only a handler that did not answer does. */
  const unanswered = new Map<string, number>();
  const open = new Map<string, { readonly handler: HandlerKey | null; readonly elements: UntakenElement[] }>();
  for (const wait of view?.openWaits ?? []) {
    const work = hostWork(wait);
    if (work?.kind !== WorkKind.Effect || work.dueMs !== null && work.dueMs > nowMs) continue;
    if (holds.some(({ occurrence }) => sameOccurrence(occurrence, wait.id))) continue;
    const { protocol, operation } = work.effect;
    const handler = { protocol, operation };
    const element: UntakenElement = { elementId: wait.id.elementId, calledProcessId: calledProcessId(wait) };
    const opens = (at: string, waitsFor: HandlerKey | null): void => {
      const others = open.get(at);
      if (others === undefined) open.set(at, { handler: waitsFor, elements: [element] });
      else others.elements.push(element);
    };
    const queue = place("executeEffect", handlerQueue(engineQueue, handler));
    opens(queue, handler);
    // Every Script has this protocol, and a Service Task may be bound to it too, so only its Activity tells which it is.
    const scripts = protocol === scriptProtocol ? place("evaluateScript", engineQueue) : null;
    if (scripts !== null) opens(scripts, null);
    const back = givenBack.find(({ occurrence }) => sameOccurrence(occurrence, wait.id));
    if (back === undefined) continue;
    // So such a step counts only where the server shows an Activity of it.
    const { sinceMs, taken: had } = back;
    if (sinceMs === null) unanswered.set(queue, (unanswered.get(queue) ?? 0) + 1);
    else for (const at of scripts === null ? [queue] : [queue, scripts]) returned.set(at, [...returned.get(at) ?? [], { sinceMs, taken: had, certain: scripts === null }]);
  }
  const untaken: UntakenSteps[] = [];
  for (const at of new Set([...waiting.keys(), ...returned.keys(), ...silent.keys(), ...unanswered.keys()])) {
    const steps = waiting.get(at) ?? [];
    const opened = open.get(at);
    // Each of them was open while the instance answered, so an instance that shows fewer contradicts the server. A silent one was perhaps not.
    if (opened === undefined || opened.elements.length < steps.length) {
      known &&= steps.length === 0;
      continue;
    }
    const elements = [...new Map(opened.elements.map((element) => [JSON.stringify([element.calledProcessId ?? "", element.elementId]), element]))]
      .sort(([left], [right]) => left < right ? -1 : 1).map(([, element]) => element);
    const notBegun = steps.filter(({ scheduledAtMs }) => nowMs - scheduledAtMs < untakenAfterMs).map(waitsSinceMs);
    const later = steps.filter(({ attempt, scheduledAtMs }) => attempt !== 1 && nowMs - scheduledAtMs >= untakenAfterMs).map(({ scheduledAtMs }) => scheduledAtMs);
    const back = (returned.get(at) ?? []).sort((one, other) => one.sinceMs - other.sinceMs);
    // Those that waited longest are taken to be the ones a Worker has or that count as a later attempt.
    const surely = back.filter(({ certain }) => certain).slice((taken.get(at) ?? 0) + later.length);
    const unmoved = steps.filter(({ attempt }) => attempt === 1).map(({ scheduledAtMs }) => scheduledAtMs).sort((one, other) => one - other);
    // Counted beside the others, since a step that nobody took would else disappear behind one that a Worker had to the last.
    const called = unmoved.splice(Math.max(0, unmoved.length - (unanswered.get(at) ?? 0)));
    const still = Math.max(unmoved.length, surely.length);
    // Those that waited shortest, so that the time told is not too early.
    const had = still === 0 ? [] : back.filter((step) => step.taken).map(({ sinceMs }) => sinceMs).slice(-still);
    const alone = unmoved.slice(had.length);
    const calledOften = (silent.get(at) ?? []).filter((step) => step.unanswered);
    const workerLost = (silent.get(at) ?? []).filter((step) => step.lost);
    // Each Activity that nobody takes any more may be that of such a step, which then has its line already, whatever ended the attempt before.
    const gaveBack = Math.max(0, (unanswered.get(at) ?? 0) - called.length - later.length - workerLost.length);
    const others = opened.elements.length - notBegun.length - later.length - called.length - still;
    const noAnswer = Math.min(Math.max(calledOften.length, gaveBack), others);
    const noAnswerSince = calledOften.map(pausedSinceMs);
    if (gaveBack > 0) {
      const there = second.filter((step) => place(step.activity, step.taskQueue) === at).map(pausedSinceMs);
      // Which Activity is that of the step is not told, and one that waits for a slot has none, so the time told is not too early.
      noAnswerSince.push((there.length < opened.elements.length ? nowMs : Math.max(...there)) - loanTerms.longMs);
    }
    for (const [reason, count, since] of [
      [UntakenReason.NotTaken, still - had.length, [...alone, ...surely.filter((step) => !step.taken).map(({ sinceMs }) => sinceMs)]],
      [UntakenReason.NextAttemptNotTaken, later.length + had.length + called.length, [...later, ...had, ...called]],
      [UntakenReason.NotBegun, notBegun.length, notBegun],
      [UntakenReason.Unanswered, noAnswer, noAnswerSince],
      [UntakenReason.WorkerLost, Math.min(workerLost.length, others - noAnswer), workerLost.map(pausedSinceMs)],
    ] as const) {
      if (count <= 0) continue;
      untaken.push({ handler: opened.handler, reason, steps: count, sinceMs: Math.min(...since),
        elements, among: elements.length > 1 && count < opened.elements.length });
    }
  }
  return { known, untaken: untaken.sort((left, right) => left.sinceMs - right.sinceMs) };
}
