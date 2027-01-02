import type { ProcessInstanceSearchPage } from "@bpmn-lean/platform-contracts";

/** Who started the instances that an answer named, by their IDs, `undefined` where it is not known. An instance that is not in it is one whose starter the person may not see. */
export type InstanceStarters = ReadonlyMap<string, string | null | undefined>;

/** What a page tells of its instances' starters, nothing without the right to see them. */
export function startersOf({ instances, startedBy }: ProcessInstanceSearchPage): InstanceStarters {
  if (startedBy === undefined) return new Map();
  const persons = new Map(startedBy.map(({ processInstanceId, person }) => [processInstanceId, person]));
  return new Map(instances.map(({ processInstanceId }) => [processInstanceId, persons.get(processInstanceId)]));
}

/** What stands beside an instance, `null` for a person who may not see who started it. Nobody is not the same as not known. */
export function starterLine(starters: InstanceStarters, processInstanceId: string): string | null {
  if (!starters.has(processInstanceId)) return null;
  const person = starters.get(processInstanceId);
  if (person === undefined) return "Who started it is not known";
  return person === null ? "Begun by a date, a Timer, a Signal or a Message" : `Started by · ${person}`;
}
