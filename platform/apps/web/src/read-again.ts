import { useCallback, useEffect, useRef, useState } from "react";

/** How long a page waits after an answer before it asks again: while an entry is awaited or old, and while nothing is. */
export const readAgainAfterMs = { waiting: 5_000, quiet: 30_000 } as const;

/** One failure can be a server that is just started anew. After so many in a row the page tells that it shows what is old. */
const failuresTold = 2;

/** What is older than this when a reading begins was left alone for a while, and no person takes it for the present state unasked. */
export const oldAfterMs = 60_000;

/** What of a browser's document tells whether the person sees the page. */
type SeenPage = Pick<Document, "visibilityState" | "addEventListener" | "removeEventListener">;

/**
 * Reads again `afterMs` after each reading has ended, for as long as the person sees the page, and at once when the person comes back
 * to it from another tab, with `null` only then. Two readings never run at the same time. The returned function ends it.
 */
export function readAgainWhileSeen(page: SeenPage, afterMs: number | null, read: () => Promise<void>): () => void {
  let timer: ReturnType<typeof setTimeout> | undefined;
  let [isReading, isOver] = [false, false];
  const wait = (): void => { if (afterMs !== null) timer = setTimeout(() => { void readNow(); }, afterMs); };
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

/** Begins a reading of a query, which learns from `repeats` whether the clock asks. A reading that the query begins by itself is never one of the clock. */
export function beginReading<Result>(repeats: { current: boolean }, isRepeated: boolean, begin: () => Promise<Result>): Promise<Result> {
  repeats.current = isRepeated;
  try {
    return begin();
  } finally {
    repeats.current = false;
  }
}

/**
 * The one clock by which a list or a part of a page is read again. `read` fails where no answer came, and `readAtMs` is when the last one
 * did, `null` before any. It is told whether the clock asks (`isRepeated`) or a person. `isFailing` says that the page must tell since when it could not be read: after two failures in a row, or after
 * one of `readNow`, which is for a person who asks. `failuresBefore` counts those of a page that begins this clock only once a reading of
 * its own has failed.
 *
 * `isOld` says that what is shown was old (`oldAfterMs`) when a reading of it began, by this clock or by the page itself (`isReading`).
 * Then one failure is enough, and `isReadingOld` says that the page must tell its age already while it is read: a server that does
 * not answer is only given up after 45 seconds.
 */
export function useReadAgain({ isOn, afterMs, readAtMs, read, isReading = false, failuresBefore = 0 }: Readonly<{
  isOn: boolean; afterMs: number | null; readAtMs: number | null; read: (isRepeated: boolean) => Promise<unknown>; isReading?: boolean; failuresBefore?: number;
}>): Readonly<{ isFailing: boolean; isOld: boolean; isReadingOld: boolean; readNow: () => void }> {
  const latest = useRef(read);
  useEffect(() => { latest.current = read; }, [read]);
  const [failed, setFailed] = useState<Readonly<{ readAtMs: number | null; times: number }>>({ readAtMs, times: 0 });
  const [isAttempting, setIsAttempting] = useState(false);
  const [oldAtMs, setOldAtMs] = useState<number | null>(null);
  const isBeingRead = isReading || isAttempting;
  useEffect(() => {
    if (isBeingRead && readAtMs !== null && Date.now() - readAtMs > oldAfterMs) setOldAtMs(readAtMs);
  }, [isBeingRead, readAtMs]);
  const isOld = readAtMs !== null && oldAtMs === readAtMs;
  const attempt = useCallback(async (failureCounts: number, isRepeated: boolean): Promise<void> => {
    setIsAttempting(true);
    try {
      await latest.current(isRepeated);
    } catch {
      setFailed((earlier) => ({ readAtMs, times: failureCounts + (earlier.readAtMs === readAtMs ? earlier.times : 0) }));
    } finally {
      setIsAttempting(false);
    }
  }, [readAtMs]);
  useEffect(() => isOn ? readAgainWhileSeen(document, afterMs, async () => { await attempt(1, true); }) : undefined, [afterMs, attempt, isOn]);
  return {
    isFailing: (failed.readAtMs === readAtMs ? failed.times : 0) + failuresBefore >= (isOld ? 1 : failuresTold),
    isOld,
    isReadingOld: isOld && isBeingRead,
    readNow: useCallback(() => { void attempt(failuresTold, false); }, [attempt]),
  };
}
