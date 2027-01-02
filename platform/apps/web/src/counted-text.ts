import { currentListSizes } from "@bpmn-lean/platform-contracts";
import type { WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";

/** A number of tasks that is known, or the one up to which they were counted. */
export function countedText({ counted, isMore }: NonNullable<WorkTaskSnapshot["allTasks"]>, atFirst = false): string {
  return `${isMore === true ? `${atFirst ? "More" : "more"} than ` : ""}${counted.toLocaleString("en-US")}`;
}

/** Instances that a list lacks or that were read long ago: of more than are counted nobody knows the number. */
export function countedInstancesText(count: number, atFirst = false): string {
  const most = currentListSizes.countedInstances;
  return countedText(count > most ? { counted: most, isMore: true } : { counted: count }, atFirst);
}

/** What a list says for some seconds after the start of its server. */
export const stillCounts = "The platform still counts whether it has lost records of Process instances.";
