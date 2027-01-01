/** When the first step of an instance began and when its time ran out, in milliseconds since 1970. */
export type LostFirstStep = Readonly<{ beganMs: number; endedMs: number }>;

/**
 * The first step of an instance that no Worker completed in its time, where the second one was completed; `null` where the Events of
 * `eventTimes` tell anything else. Temporal can hand such a step to nobody (TD-011 in `docs/TEMPORAL-DEFECTS-LEDGER.md`), and a Worker
 * that hangs leaves the same Events: `workersWentOn` tells the two apart.
 */
export function lostFirstStep(events: readonly string[]): LostFirstStep | null {
  const [, , began, ended, , , completed] = events.map((event) => event.split(" ") as [string, string]);
  if (began?.[1] !== "workflowTaskStarted" || ended?.[1] !== "workflowTaskTimedOut" || completed?.[1] !== "workflowTaskCompleted") return null;
  return { beganMs: Date.parse(began[0]), endedMs: Date.parse(ended[0]) };
}

/** Whether a Worker took up a question while this step was lost: `askedMs` has when each one was asked that got its answer at once. */
export function workersWentOn({ beganMs, endedMs }: LostFirstStep, askedMs: readonly number[]): boolean {
  return askedMs.some((ms) => ms > beganMs && ms < endedMs);
}
