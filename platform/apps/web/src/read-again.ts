import { useCallback, useEffect, useRef, useState } from "react";

/** How long a page waits after an answer before it asks again: while an entry is awaited or old, and while nothing is. */
export const readAgainAfterMs = { waiting: 5_000, quiet: 30_000 } as const;

/** One failure can be a server that is just started anew. After so many in a row the page tells that it shows what is old. */
const failuresTold = 2;

/** What of a browser's document tells whether the person sees the page. */
type SeenPage = Pick<Document, "visibilityState" | "addEventListener" | "removeEventListener">;

/**
 * Reads again `afterMs` after each reading has ended, for as long as the person sees the page, and at once when the person comes back
 * to it from another tab. Two readings never run at the same time. The returned function ends it.
 */
export function readAgainWhileSeen(page: SeenPage, afterMs: number, read: () => Promise<void>): () => void {
  let timer: ReturnType<typeof setTimeout> | undefined;
  let [isReading, isOver] = [false, false];
  const wait = (): void => { timer = setTimeout(() => { void readNow(); }, afterMs); };
  const readNow = async (): Promise<void> => {
    clearTimeout(timer);
    // Whoever does not see the page causes no reading, and coming back begins the next one.
    if (isReading || page.visibilityState !== "visible") return;
    isReading = true;
    await read();
    isReading = false;
    if (!isOver) wait();
  };
  const look = (): void => { void readNow(); };
  page.addEventListener("visibilitychange", look);
  wait();
  return () => {
    isOver = true;
    clearTimeout(timer);
    page.removeEventListener("visibilitychange", look);
  };
}

/**
 * The one clock by which a list or a part of a page is read again. `read` fails where no answer came, and `readAtMs` is when the last one
 * did, `null` before any. `isFailing` says that the page must tell since when it could not be read: after two failures in a row, or after
 * one of `readNow`, which is for a person who asks. `failuresBefore` counts those of a page that begins this clock only once a reading of
 * its own has failed.
 */
export function useReadAgain({ isOn, afterMs, readAtMs, read, failuresBefore = 0 }: Readonly<{
  isOn: boolean; afterMs: number; readAtMs: number | null; read: () => Promise<unknown>; failuresBefore?: number;
}>): Readonly<{ isFailing: boolean; readNow: () => void }> {
  const latest = useRef(read);
  useEffect(() => { latest.current = read; }, [read]);
  const [failed, setFailed] = useState<Readonly<{ readAtMs: number | null; times: number }>>({ readAtMs, times: 0 });
  const attempt = useCallback(async (failureCounts: number): Promise<void> => {
    try {
      await latest.current();
    } catch {
      setFailed((earlier) => ({ readAtMs, times: failureCounts + (earlier.readAtMs === readAtMs ? earlier.times : 0) }));
    }
  }, [readAtMs]);
  useEffect(() => isOn ? readAgainWhileSeen(document, afterMs, async () => { await attempt(1); }) : undefined, [afterMs, attempt, isOn]);
  return {
    isFailing: failed.readAtMs === readAtMs && failed.times + failuresBefore >= failuresTold,
    readNow: useCallback(() => { void attempt(failuresTold); }, [attempt]),
  };
}
