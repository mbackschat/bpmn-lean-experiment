import { DefinitionScheduleStatus } from "@bpmn-lean/platform-contracts";
import type { DefinitionSchedule } from "@bpmn-lean/platform-contracts";

/** What an entry of the list is for its date. */
export const PlanPlace = {
  /** It has the date. */
  Counts: "counts",
  /** It was cancelled, and another entry has the date by now. */
  Earlier: "earlier",
  /** It was cancelled, and no entry has the date. */
  Freed: "freed",
} as const;

export type PlanPlace = typeof PlanPlace[keyof typeof PlanPlace];

/** Whether `schedule` keeps its date from being planned: one whose cancellation is not confirmed still does. */
export const holdsItsDate = ({ status }: DefinitionSchedule): boolean => status !== DefinitionScheduleStatus.Cancelled;

/**
 * The entries by date, the one that has its date before the cancelled ones of the same date, so that nobody takes the date for cancelled. Otherwise
 * they keep their order. The date is enough, since starts are planned only for a version with exactly one Timer start.
 */
export function plansByDate(schedules: ReadonlyArray<DefinitionSchedule>): ReadonlyArray<Readonly<{ schedule: DefinitionSchedule; place: PlanPlace }>> {
  const held = new Set(schedules.filter(holdsItsDate).map(({ dueAt }) => dueAt));
  return schedules.toSorted((left, right) =>
    Date.parse(left.dueAt) - Date.parse(right.dueAt) || Number(holdsItsDate(right)) - Number(holdsItsDate(left)),
  ).map((schedule) => ({
    schedule,
    place: holdsItsDate(schedule) ? PlanPlace.Counts : held.has(schedule.dueAt) ? PlanPlace.Earlier : PlanPlace.Freed,
  }));
}
