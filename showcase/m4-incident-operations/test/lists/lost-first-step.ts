/** When the first step of an instance began and when its time ran out, in milliseconds since 1970. */
export type LostFirstStep = Readonly<{ beganMs: number; endedMs: number }>;

/**
 * The first step of an instance that no Worker completed in its time, where the second one was completed; `null` where the Events of
 * `eventTimes` tell anything else. Temporal can hand such a step to nobody (TD-011 in `docs/TEMPORAL-DEFECTS-LEDGER.md`), and a Worker
 * that hangs leaves the same Events: `othersWentOn` tells the two apart.
 */
export function lostFirstStep(events: readonly string[]): LostFirstStep | null {
  const [, , began, ended, , , completed] = events.map((event) => event.split(" ") as [string, string]);
  if (began?.[1] !== "workflowTaskStarted" || ended?.[1] !== "workflowTaskTimedOut" || completed?.[1] !== "workflowTaskCompleted") return null;
  return { beganMs: Date.parse(began[0]), endedMs: Date.parse(ended[0]) };
}

/** Whether the Workers completed the steps of other instances while this one was lost, each of which answered a start at one of `answeredMs`. */
export function othersWentOn({ beganMs, endedMs }: LostFirstStep, answeredMs: readonly number[]): boolean {
  return answeredMs.some((ms) => ms > beganMs + startedBeforeMs && ms < endedMs);
}

/** An answer so soon after the beginning may be of a step that was completed before a hang. */
const startedBeforeMs = 2_000;
