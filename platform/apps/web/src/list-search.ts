import type { PublicIncidentSnapshot, WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";

import { missingKeyReasons } from "./business-key-search.ts";

/** What a page says of its search: the result first, and where nothing was found the reasons why a match might be missing. */
export type SearchResult = Readonly<{ sentence: string; reasons: readonly string[] }>;

type ListMarks = Pick<WorkTaskSnapshot, "unread" | "unrecordedInstances" | "lostRecords" | "aged">;

/** Over the entries that match and have no row among the others. The result names it, because the section can stand far below. */
export const unshownHeadings = { tasks: "Open tasks that cannot be shown here", incidents: "Open incidents that cannot be shown here" } as const;

const keysUnsearched = "Business keys could not be searched just now.";
const namesUnsearched = "Some names of steps could not be searched just now. Try again, or use the step ID from the BPMN model.";
const namesLost = "Some names of steps cannot be searched, because their BPMN file is missing, damaged or not known. Trying again does not help: use the step ID instead.";

/** Whoever asks where an order is has its answer here as well, when no task of it is open. */
const withoutTask = "A Process instance without an open task is not in this list. It may have ended, or wait for something else than a person. " +
  "Operators can search for it by its business key on the Process instances page.";

/** The result of a search in the list of tasks. */
export function taskSearchResult(find: string, snapshot: WorkTaskSnapshot): SearchResult {
  return tasksFound(find, snapshot, "the open tasks that you can see",
    ["Tasks that somebody else has claimed are not shown. Operators find them under Operations, Claimed tasks.", withoutTask]);
}

/** The result of a search among the tasks that anybody has claimed. */
export function claimedSearchResult(find: string, snapshot: WorkTaskSnapshot): SearchResult {
  return tasksFound(find, snapshot, "the claimed tasks", ["A task that nobody has claimed is not in this list. Whoever may claim it finds it under Work."]);
}

function tasksFound(find: string, snapshot: WorkTaskSnapshot, among: string, limits: readonly string[]): SearchResult {
  const { tasks, omittedTasks = 0, unsupportedTasks, unsearchedBusinessKeys } = snapshot;
  const matches = tasks.length + omittedTasks;
  if (matches > 0) {
    const counted = matches === 1 ? "1 task matches." : `${matches.toLocaleString("en-US")} tasks match.`;
    return { sentence: `${counted}${moreMatches(unsupportedTasks, unshownHeadings.tasks)}${unsearchedBusinessKeys === undefined ? "" : ` ${keysUnsearched}`}`, reasons: [] };
  }
  return nothingShown(find, snapshot, {
    entries: "tasks", among, hasHidden: unsupportedTasks !== undefined,
    doubts: unsearchedBusinessKeys === undefined ? [] : [keysUnsearched],
    limits: [...limits, ...missingKeyReasons],
  });
}

/** The result of a search among the incidents and held steps. */
export function incidentSearchResult(find: string, snapshot: PublicIncidentSnapshot): SearchResult {
  const { incidents, omittedIncidents = 0, heldSteps, omittedHeldSteps = 0, unsupportedIncidents, unsearchedBusinessKeys, unsearchedStepNames, lostStepNames } = snapshot;
  const doubts = [...(unsearchedStepNames === undefined ? [] : [namesUnsearched]), ...(lostStepNames === undefined ? [] : [namesLost]), ...(unsearchedBusinessKeys === undefined ? [] : [keysUnsearched])];
  const [found, held] = [incidents.length + omittedIncidents, (heldSteps?.length ?? 0) + omittedHeldSteps];
  if (found + held > 0) {
    const [ofIncidents, ofHeld] = [counted(found, "incident"), counted(held, "held step")];
    return { sentence: `Found: ${found === 0 ? ofHeld : held === 0 ? ofIncidents : `${ofIncidents} and ${ofHeld}`}.${moreMatches(unsupportedIncidents, unshownHeadings.incidents)}${doubts.map((doubt) => ` ${doubt}`).join("")}`, reasons: [] };
  }
  return nothingShown(find, snapshot, {
    entries: "entries", among: "the current incidents and held steps", hasHidden: unsupportedIncidents !== undefined, doubts,
    limits: missingKeyReasons,
  });
}

function moreMatches(unshown: readonly unknown[] | undefined, heading: string): string {
  const [number, stand] = [unshown?.length ?? 0, unshown?.length === 1 ? "match stands" : "matches stand"];
  return number === 0 ? "" : ` ${number.toLocaleString("en-US")} more ${stand} under “${heading}”.`;
}

function counted(number: number, name: string): string {
  return `${number.toLocaleString("en-US")} ${name}${number === 1 ? "" : "s"}`;
}

/** It never says that something does not exist, because the reader may not see it, or the platform may not know it. */
function nothingShown(find: string, { unread, unrecordedInstances, lostRecords, aged }: ListMarks, { entries, among, hasHidden, doubts, limits }: Readonly<{
  entries: string; among: string; hasHidden: boolean; doubts: readonly string[]; limits: readonly string[];
}>): SearchResult {
  const unsure = [
    ...(unread === undefined && unrecordedInstances === undefined && lostRecords === undefined ? [] : ["Some Process instances could not be searched yet."]),
    ...(aged === undefined ? [] : [`Some Process instances were read some time ago. Newer ${entries} may be missing.`]),
    ...doubts,
  ];
  return {
    sentence: hasHidden ? `Matches found only among the ${entries} that cannot be shown.`
      : unsure.length === 0 ? `No matches found in ${among}.` : "No matches found so far.",
    reasons: [...unsure, ...(/\s/u.test(find.trim()) ? ["All words must match the same entry. Try fewer words."] : []), ...limits],
  };
}
