import type { WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";

import { missingKeyReasons } from "./business-key-search.ts";
import { countedText, stillCounts } from "./counted-text.ts";

/** What a page says of its search: the result first, and where nothing was found the reasons why a match might be missing. */
export type SearchResult = Readonly<{ sentence: string; reasons: readonly string[] }>;

type ListMarks = Pick<WorkTaskSnapshot, "unread" | "unrecordedInstances" | "lostRecords" | "lostRecordsNotCounted" | "aged">;

/** Over the entries that match and have no row among the others. The result names it, because the section can stand far below. */
export const unshownHeadings = { tasks: "Open tasks that cannot be shown here", incidents: "Open incidents that cannot be shown here" } as const;

export const keysUnsearched = "Business keys could not be searched just now.";
/** Whoever asks where an order is has its answer here as well, when no task of it is open. */
const withoutTask = "A Process instance without an open task is not in this list. It may have ended, or wait for something else than a person. " +
  "Operators can search for it by its business key on the Process instances page.";

/** The result of a search in the list of tasks. */
export function taskSearchResult(find: string, snapshot: WorkTaskSnapshot): SearchResult {
  return tasksFound(find, snapshot, "the open tasks that you can see",
    ["Tasks that somebody else holds are not shown. Operators find them under Operations, Claimed tasks.", withoutTask]);
}

export function tasksFound(find: string, snapshot: WorkTaskSnapshot, among: string, limits: readonly string[]): SearchResult {
  const { tasks, allTasks = { counted: tasks.length }, nextPage, unsupportedTasks, unsearchedBusinessKeys } = snapshot;
  if (allTasks.counted > 0) {
    const counted = allTasks.counted === 1 && allTasks.isMore !== true ? "1 task matches." : `${countedText(allTasks, true)} tasks match.`;
    return { sentence: `${counted}${moreMatches(unsupportedTasks, unshownHeadings.tasks)}${unsearchedBusinessKeys === undefined ? "" : ` ${keysUnsearched}`}`, reasons: [] };
  }
  // The tasks of the page were counted before those of ended instances were taken out of it.
  if (nextPage !== undefined) return { sentence: "No matches found on this page. The next page may have some.", reasons: [] };
  return nothingShown(find, snapshot, {
    entries: "tasks", among, hasHidden: unsupportedTasks !== undefined,
    doubts: unsearchedBusinessKeys === undefined ? [] : [keysUnsearched],
    limits: [...limits, ...missingKeyReasons],
  });
}

export function moreMatches(unshown: readonly unknown[] | undefined, heading: string): string {
  const [number, stand] = [unshown?.length ?? 0, unshown?.length === 1 ? "match stands" : "matches stand"];
  return number === 0 ? "" : ` ${number.toLocaleString("en-US")} more ${stand} under “${heading}”.`;
}

/** It never says that something does not exist, because the reader may not see it, or the platform may not know it. */
export function nothingShown(find: string, { unread, unrecordedInstances, lostRecords, lostRecordsNotCounted, aged }: ListMarks, { entries, among, hasHidden, doubts, limits }: Readonly<{
  entries: string; among: string; hasHidden: boolean; doubts: readonly string[]; limits: readonly string[];
}>): SearchResult {
  const unsure = [
    ...(unread === undefined && unrecordedInstances === undefined && lostRecords === undefined ? [] : ["Some Process instances could not be searched yet."]),
    ...(lostRecordsNotCounted === undefined ? [] : [stillCounts]),
    ...(aged === undefined ? [] : [`Some Process instances were read some time ago. Newer ${entries} may be missing.`]),
    ...doubts,
  ];
  return {
    sentence: hasHidden ? `Matches found only among the ${entries} that cannot be shown.`
      : unsure.length === 0 ? `No matches found in ${among}.` : "No matches found so far.",
    reasons: [...unsure, ...(/\s/u.test(find.trim()) ? ["All words must match the same entry. Try fewer words."] : []), ...limits],
  };
}
