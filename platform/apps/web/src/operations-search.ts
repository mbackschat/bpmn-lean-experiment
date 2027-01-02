/** What the pages of Operations say of a search. They come after the first page, which therefore does not carry it. */
import type { PublicIncidentSnapshot, WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";

import { missingKeyReasons } from "./business-key-search.ts";
import { keysUnsearched, moreMatches, nothingShown, tasksFound, unshownHeadings } from "./list-search.ts";
import type { SearchResult } from "./list-search.ts";

const namesUnsearched = "Some names of steps could not be searched just now. Try again, or use the step ID from the BPMN model.";
const namesLost = "Some names of steps cannot be searched, because their BPMN file is missing, damaged or not known. Trying again does not help: use the step ID instead.";

/** The result of a search among the tasks that anybody has claimed. */
export function claimedSearchResult(find: string, snapshot: WorkTaskSnapshot): SearchResult {
  return tasksFound(find, snapshot, "the claimed tasks", ["A task that nobody holds is not in this list. Whoever may claim it finds it under Work."]);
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

function counted(number: number, name: string): string {
  return `${number.toLocaleString("en-US")} ${name}${number === 1 ? "" : "s"}`;
}
