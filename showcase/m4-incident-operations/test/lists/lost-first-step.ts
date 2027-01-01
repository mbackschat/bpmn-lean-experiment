/**
 * When Temporal wrote that the first step of an instance began, where it then gave that step to no Worker: the next Event is the end of
 * the step's time. `null` where the Events of `eventTimes` tell anything else. A Worker that hangs leaves the same Events, so whoever
 * allows for them also asks that they come from one standstill (`areOfOneStandstill`).
 *
 * The cause is TD-011 in `docs/TEMPORAL-DEFECTS-LEDGER.md`: Temporal gives the record of a beginning one second, and one that is written
 * all the same while its database stands still counts as begun by somebody.
 */
export function lostFirstStepMs(events: readonly string[]): number | null {
  const [, , began, ended] = events.map((event) => event.split(" ") as [string, string]);
  if (began?.[1] !== "workflowTaskStarted" || ended?.[1] !== "workflowTaskTimedOut") return null;
  return Date.parse(began[0]);
}

/** The second that Temporal gives such a record, so that all of one standstill began within it. */
const standstillMs = 1_000;

export function areOfOneStandstill(begunMs: readonly number[]): boolean {
  return begunMs.length === 0 || Math.max(...begunMs) - Math.min(...begunMs) <= standstillMs;
}
