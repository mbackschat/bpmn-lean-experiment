import { useEffect, useState } from "react";
import { decodeProjectionFreshness } from "@bpmn-lean/platform-contracts";

import { readAgainAfterMs } from "./read-again.ts";

/**
 * How old an answer of the server was when it came. The server tells it by its own clock and with the age it permits, and the page counts on
 * from there by one that nobody sets, so that a computer whose time is wrong shows no list as older or younger than it is.
 */
export type AnswerAge = Readonly<{
  /** Since when, by the server's clock, something in the answer may have changed. */
  oldestEpochMs: number;
  /** For how long after it came the answer was within the permitted age. */
  freshForMs: number;
  /** When it came, by `performance.now()`. */
  cameAtMs: number;
}>;

/** What a page keeps of an answer. The age is missing in local mode, whose server reads the engine itself for each answer. */
export type Aging<Answer> = Answer & Readonly<{ age?: AnswerAge }>;

/** `answer` with its age, where `headers` tell one. To be given `cameAtMs`, the time at which the headers came and not the whole answer. */
export function withAge<Answer extends object>(answer: Answer, headers: Pick<Headers, "get">, cameAtMs: number): Aging<Answer> {
  const freshness = decodeProjectionFreshness(headers);
  if (freshness === null) return answer;
  const { observedAfterEpochMs, nowEpochMs, maxAgeMs } = freshness;
  return { ...answer, age: { oldestEpochMs: observedAfterEpochMs, freshForMs: maxAgeMs - (nowEpochMs - observedAfterEpochMs), cameAtMs } };
}

/** Since when what a page shows may have changed, from the moment on at which it is older than permitted, and `null` until then. */
export function useOldSince(age: AnswerAge | undefined): number | null {
  const [, redraw] = useState<AnswerAge | null>(null);
  useEffect(() => {
    if (age === undefined || leftMs(age) <= 0) return;
    const timer = setTimeout(() => { redraw(age); }, leftMs(age));
    return () => { clearTimeout(timer); };
  }, [age]);
  return age === undefined || leftMs(age) > 0 ? null : age.oldestEpochMs;
}

/** Time for the next answer, which is to come before the shown one is too old. */
const answerWithinMs = 2_000;

/** `afterMs`, or less where the answer would be too old by then, so that a page that is answered shows nothing as old. */
export function readAgainWhileFresh(age: AnswerAge | undefined, afterMs: number): number {
  return age === undefined ? afterMs : Math.min(afterMs, Math.max(readAgainAfterMs.waiting, age.freshForMs - answerWithinMs));
}

function leftMs({ freshForMs, cameAtMs }: AnswerAge): number {
  return Math.ceil(cameAtMs + freshForMs - performance.now());
}
