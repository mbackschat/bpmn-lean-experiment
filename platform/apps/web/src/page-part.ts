import { useCallback, useRef, useState } from "react";

import { LatestRequest } from "./latest-request.ts";
import { oldAfterMs } from "./read-again.ts";
import { isRefusedReading } from "./refused-reading.ts";

/** The last answer, `"unknown"` where it did not come, `null` before the first one. */
export type PartView<Answer> = Answer | "unknown" | null;

const never = (): boolean => false;

/**
 * One part of a page that is read beside the others: no reading waits for another one or fails with it. `load` is for a page that is
 * opened or after an action. `loadAgain` is for a page that stands open: the first failure in a row leaves what is shown in its place,
 * and where `keepsShown` says so each further one as well, which `isAged` then tells. What was old when the reading began counts as if one
 * had failed before, and a refusal leaves nothing.
 */
export function usePagePart<Answer>(ask: () => Promise<Answer>, keepsShown: () => boolean = never) {
  const [view, setView] = useState<PartView<Answer>>(null);
  const [isAged, setIsAged] = useState(false);
  const requests = useRef(new LatestRequest());
  const hasFailed = useRef(false);
  const answeredAtMs = useRef<number | null>(null);
  const read = useCallback(async (keepsOnce: boolean): Promise<void> => {
    const generation = requests.current.begin();
    const isOld = answeredAtMs.current !== null && Date.now() - answeredAtMs.current > oldAfterMs;
    let next: PartView<Answer>;
    let isRefused = false;
    try {
      next = await ask();
    } catch (cause: unknown) {
      next = "unknown";
      isRefused = isRefusedReading(cause);
    }
    if (!requests.current.isCurrent(generation)) return;
    const isTold = hasFailed.current || isOld;
    const isKept = next === "unknown" && !isRefused && keepsOnce && (keepsShown() || !isTold);
    setIsAged(isKept && isTold);
    hasFailed.current = next === "unknown";
    if (next !== "unknown") answeredAtMs.current = Date.now();
    setView((shown) => isKept && shown !== null ? shown : next);
  }, [ask, keepsShown]);
  /** Shows an answer to another question about the part, which a reading that began before does not take away again. */
  const put = useCallback((answer: Answer): void => {
    requests.current.begin();
    hasFailed.current = false;
    answeredAtMs.current = Date.now();
    setIsAged(false);
    setView(answer);
  }, []);
  return {
    view,
    isAged,
    put,
    load: useCallback(async () => { await read(false); }, [read]),
    loadAgain: useCallback(async () => { await read(true); }, [read]),
  };
}
