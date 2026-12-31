import { useCallback, useRef, useState } from "react";

import { LatestRequest } from "./latest-request.ts";

/** The last answer, `"unknown"` where it did not come, `null` before the first one. */
export type PartView<Answer> = Answer | "unknown" | null;

const never = (): boolean => false;

/**
 * One part of a page that is read beside the others: no reading waits for another one or fails with it. `load` is for a page that is
 * opened or after an action. `loadAgain` is for a page that stands open: the first failure in a row leaves what is shown in its place,
 * and where `keepsShown` says so each further one as well, which `isAged` then tells.
 */
export function usePagePart<Answer>(ask: () => Promise<Answer>, keepsShown: () => boolean = never) {
  const [view, setView] = useState<PartView<Answer>>(null);
  const [isAged, setIsAged] = useState(false);
  const requests = useRef(new LatestRequest());
  const hasFailed = useRef(false);
  const read = useCallback(async (keepsOnce: boolean): Promise<void> => {
    const generation = requests.current.begin();
    let next: PartView<Answer>;
    try {
      next = await ask();
    } catch {
      next = "unknown";
    }
    if (!requests.current.isCurrent(generation)) return;
    const isKept = next === "unknown" && keepsOnce && (keepsShown() || !hasFailed.current);
    setIsAged(isKept && hasFailed.current);
    hasFailed.current = next === "unknown";
    setView((shown) => isKept && shown !== null ? shown : next);
  }, [ask, keepsShown]);
  /** Shows an answer to another question about the part, which a reading that began before does not take away again. */
  const put = useCallback((answer: Answer): void => {
    requests.current.begin();
    hasFailed.current = false;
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
