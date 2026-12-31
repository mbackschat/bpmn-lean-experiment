import { useEffect, useState } from "react";
import { decodeProjectionFreshness } from "@bpmn-lean/platform-contracts";

import { readAgainAfterMs } from "./read-again.ts";

/** A moment by the two clocks of a browser: one that nobody sets, but that some browsers stop while the computer sleeps, and the one with the date. */
export type Instant = Readonly<{ steadyMs: number; dateMs: number }>;

export function thisInstant(): Instant {
  return { steadyMs: performance.now(), dateMs: Date.now() };
}

/**
 * How old an answer of the server was when it came. The server tells it by its own clock and with the age it permits, and the page only
 * counts on from there, so that a computer whose time is wrong all along shows no list as older or younger than it is.
 */
export type AnswerAge = Readonly<{
  /** Since when, by the server's clock, something in the answer may have changed. */
  oldestEpochMs: number;
  /** For how long after it came the answer was within the permitted age. */
  freshForMs: number;
  cameAt: Instant;
}>;

/** What a page keeps of an answer. The age is missing in local mode, whose server reads the engine itself for each answer. */
export type Aging<Answer> = Answer & Readonly<{ age?: AnswerAge }>;

/** `answer` with its age, where `headers` tell one. To be given `cameAt`, when the headers came and not the whole answer. */
export function withAge<Answer extends object>(answer: Answer, headers: Pick<Headers, "get">, cameAt: Instant): Aging<Answer> {
  const freshness = decodeProjectionFreshness(headers);
  if (freshness === null) return answer;
  const { observedAfterEpochMs, nowEpochMs, maxAgeMs } = freshness;
  return { ...answer, age: { oldestEpochMs: observedAfterEpochMs, freshForMs: maxAgeMs - (nowEpochMs - observedAfterEpochMs), cameAt } };
}

/** How often a page looks whether what it shows is too old by now. After the sleep of a computer it is told so late at most. */
const lookEveryMs = 1_000;

/** Since when what a page shows may have changed, from the moment on at which it is older than permitted, and `null` until then. */
export function useOldSince(age: AnswerAge | undefined): number | null {
  return useIsOver(age, leftMs) && age !== undefined ? age.oldestEpochMs : null;
}

/** Whether `epochMs` has passed by the computer's date, also where it passes while the page is open and nothing else changes. */
export function useHasPassed(epochMs: number | undefined): boolean {
  return useIsOver(epochMs, leftUntil);
}

/** The present by the computer's date, on a page that is drawn again as soon as the next of `dates` has passed. */
export function useNowAmong(dates: readonly number[]): number {
  const now = Date.now();
  const next = Math.min(...dates.filter((date) => date > now));
  useHasPassed(next === Number.POSITIVE_INFINITY ? undefined : next);
  return now;
}

/** Whether nothing is left of the time that `left` tells of `timed`. Once it is told as over it stays so. `left` must be the same function at every drawing. */
function useIsOver<Timed>(timed: Timed | undefined, left: (timed: Timed) => number): boolean {
  const [told, setTold] = useState<Timed | null>(null);
  useEffect(() => {
    if (timed === undefined) return;
    let timer: ReturnType<typeof setTimeout> | undefined;
    // One timer for the whole time would run on after a sleep as if there had been none, and it may fire before a coarse clock is there.
    const look = (): void => {
      const ms = left(timed);
      if (ms <= 0) setTold(() => timed);
      else timer = setTimeout(look, Math.min(ms, lookEveryMs));
    };
    look();
    return () => { clearTimeout(timer); };
  }, [timed, left]);
  return timed !== undefined && (told === timed || left(timed) <= 0);
}

function leftUntil(epochMs: number): number {
  return epochMs - Date.now();
}

/** Time for the next answer, which is to come before the shown one is too old. */
const answerWithinMs = 2_000;

/** `afterMs`, or less where the answer would be too old by then, so that a page that is answered shows nothing as old. */
export function readAgainWhileFresh(age: AnswerAge | undefined, afterMs: number): number {
  return age === undefined ? afterMs : Math.min(afterMs, Math.max(readAgainAfterMs.waiting, age.freshForMs - answerWithinMs));
}

/**
 * The clock that shows more time since the answer came is taken: the steady one stands still in some browsers while the computer sleeps, and
 * the one with the date can be set back. One that is set forward has the answer told as old too early, which is the safe side.
 */
function leftMs({ freshForMs, cameAt }: AnswerAge): number {
  const now = thisInstant();
  return Math.ceil(freshForMs - Math.max(now.steadyMs - cameAt.steadyMs, now.dateMs - cameAt.dateMs));
}
