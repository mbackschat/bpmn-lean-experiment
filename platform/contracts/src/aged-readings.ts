import { readOwn, requireExactKeys, requireNonnegativeSafeInteger, requireObject, requirePositiveSafeInteger } from "./decoder-primitives.js";

/**
 * How old a list is where some of it is older than the permitted age. Its entries are as they were then: one of them may be
 * over by now, and a newer one is missing. Present exactly when `processInstances` of the open ones were read longer ago.
 */
export type PublicAgedReadings = Readonly<{
  /** A number above `currentListSizes.countedInstances` says only that there are more, and not how many. */
  processInstances: number;
  /** All open instances the list covers, the ones it could not read among them. */
  ofProcessInstances: number;
  oldestEpochMs: number;
  /** The last time the platform read any instance at all, `null` while it still does so within the permitted age. */
  nothingReadSinceEpochMs: number | null;
}>;

/** `readings` are the times of the readings the list shows, and `lastReadingEpochMs` is that of the platform's last one of any instance. */
export function publicAgedReadings(
  readings: readonly number[],
  { openInstances, lastReadingEpochMs, nowEpochMs, maxAgeMs }: Readonly<{ openInstances: number; lastReadingEpochMs: number; nowEpochMs: number; maxAgeMs: number }>,
): PublicAgedReadings | null {
  const isAged = (epochMs: number) => nowEpochMs - epochMs > maxAgeMs;
  const aged = readings.filter(isAged);
  if (aged.length === 0) return null;
  return {
    processInstances: aged.length,
    ofProcessInstances: openInstances,
    oldestEpochMs: aged.reduce((oldest, epochMs) => Math.min(oldest, epochMs)),
    nothingReadSinceEpochMs: isAged(lastReadingEpochMs) ? lastReadingEpochMs : null,
  };
}

/** What a list needs to say how old it is at the moment that somebody gets it, which can be seconds after it was read. */
export type AgeOfReadings = Readonly<{
  openInstances: number;
  lastReadingEpochMs: number;
  /** The clock of the store when it answered, and that of this process (`performance.now`) from before it was asked, so that no time between the two is lost. */
  nowEpochMs: number;
  askedAtMs: number;
}>;

/** `publicAgedReadings` for whoever gets the list now. */
export function agedReadingsNow(readings: readonly number[], age: AgeOfReadings, maxAgeMs: number): PublicAgedReadings | null {
  return publicAgedReadings(readings, { openInstances: age.openInstances, lastReadingEpochMs: age.lastReadingEpochMs, nowEpochMs: nowOfReadings(age), maxAgeMs });
}

/** What time it is now by the clock of the store. */
export function nowOfReadings({ nowEpochMs, askedAtMs }: Pick<AgeOfReadings, "nowEpochMs" | "askedAtMs">): number {
  return nowEpochMs + Math.ceil(performance.now() - askedAtMs);
}

/**
 * Since when every open instance that a list was read of has been asked itself, `null` for a list of none. `asked` are the times of those
 * questions, which are older than the times of `publicAgedReadings`: an instance counts as read as long as the engine reports no change of it.
 */
export function everyInstanceAskedSince(asked: readonly number[]): number | null {
  return asked.length === 0 ? null : asked.reduce((oldest, epochMs) => Math.min(oldest, epochMs));
}

export function decodePublicAgedReadings(value: unknown, label: string): PublicAgedReadings {
  requireObject(value, label);
  requireExactKeys(value, label, ["nothingReadSinceEpochMs", "ofProcessInstances", "oldestEpochMs", "processInstances"]);
  const since = readOwn(value, "nothingReadSinceEpochMs");
  const decoded = {
    processInstances: requirePositiveSafeInteger(readOwn(value, "processInstances"), `${label}.processInstances`),
    ofProcessInstances: requirePositiveSafeInteger(readOwn(value, "ofProcessInstances"), `${label}.ofProcessInstances`),
    oldestEpochMs: requireNonnegativeSafeInteger(readOwn(value, "oldestEpochMs"), `${label}.oldestEpochMs`),
    nothingReadSinceEpochMs: since === null ? null : requireNonnegativeSafeInteger(since, `${label}.nothingReadSinceEpochMs`),
  };
  if (decoded.processInstances > decoded.ofProcessInstances ||
      (decoded.nothingReadSinceEpochMs !== null && decoded.nothingReadSinceEpochMs < decoded.oldestEpochMs)) {
    throw new TypeError(`${label} contradicts itself`);
  }
  return decoded;
}
