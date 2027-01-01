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
 * The entries by start event and date, the one that has its date before the cancelled ones of the same date, so that nobody takes the date for
 * cancelled. Otherwise they keep their order.
 */
export function plansByDate(schedules: ReadonlyArray<DefinitionSchedule>): ReadonlyArray<Readonly<{ schedule: DefinitionSchedule; place: PlanPlace }>> {
  const dateOf = ({ timerStart, dueAt }: DefinitionSchedule): string => JSON.stringify([timerStart.startEventId, dueAt]);
  const held = new Set(schedules.filter(holdsItsDate).map(dateOf));
  return schedules.toSorted((left, right) =>
    order(left.timerStart.startEventId, right.timerStart.startEventId) || Date.parse(left.dueAt) - Date.parse(right.dueAt) ||
    Number(holdsItsDate(right)) - Number(holdsItsDate(left)),
  ).map((schedule) => ({
    schedule,
    place: holdsItsDate(schedule) ? PlanPlace.Counts : held.has(dateOf(schedule)) ? PlanPlace.Earlier : PlanPlace.Freed,
  }));
}

const order = (left: string, right: string): number => left === right ? 0 : left < right ? -1 : 1;
