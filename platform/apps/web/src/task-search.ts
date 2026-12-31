import type { WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";

import { missingKeyReasons } from "./business-key-search.ts";

const keysUnsearched = "Business keys could not be searched just now.";

/**
 * What a search in the list of tasks says of its answer: the result first, and where nothing was found the reasons why a match might be
 * missing. It never says that a task does not exist, because the reader may not see it, or the platform may not know it.
 */
export function taskSearchResult(find: string, snapshot: WorkTaskSnapshot): Readonly<{ sentence: string; reasons: readonly string[] }> {
  const { tasks, omittedTasks = 0, unsupportedTasks, unread, unrecordedInstances, lostRecords, aged, unsearchedBusinessKeys } = snapshot;
  const matches = tasks.length + omittedTasks;
  if (matches > 0) {
    const counted = matches === 1 ? "1 task matches." : `${matches.toLocaleString("en-US")} tasks match.`;
    return { sentence: unsearchedBusinessKeys === undefined ? counted : `${counted} ${keysUnsearched}`, reasons: [] };
  }
  const isPartly = unread !== undefined || unrecordedInstances !== undefined || lostRecords !== undefined;
  const isSure = !isPartly && aged === undefined && unsearchedBusinessKeys === undefined;
  return {
    sentence: unsupportedTasks !== undefined ? "Matches found only among the tasks that cannot be shown."
      : isSure ? "No matches found in the open tasks that you can see." : "No matches found so far.",
    reasons: [
      ...(isPartly ? ["Some Process instances could not be searched yet."] : []),
      ...(aged === undefined ? [] : ["Some Process instances were read some time ago. Newer tasks may be missing."]),
      ...(unsearchedBusinessKeys === undefined ? [] : [keysUnsearched]),
      "Tasks that somebody else has claimed are not shown.",
      ...(find.trim().includes(" ") ? ["All words must match the same task. Try fewer words."] : []),
      ...missingKeyReasons,
    ],
  };
}
