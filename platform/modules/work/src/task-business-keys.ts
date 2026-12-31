import type { PublicWorkTask, WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";

import { InstanceBusinessKeys } from "./instance-business-keys.js";
import type { EntrySearch, SearchedEntry } from "./instance-business-keys.js";

/**
 * Names in a list of tasks the business keys of each task's own instance and of the one that was started. It comes after the
 * actor's policy and the cut, so it asks for no more instances than two a shown task, and nobody gets a key of a task they may not
 * see. A search among all of the actor's tasks comes between the two, and also looks at the keys of the instances that a task's own was
 * reached through; the row then shows such a key where it is the reason for the match.
 */
export class TaskBusinessKeys {
  readonly #keys: InstanceBusinessKeys;

  constructor(options: ConstructorParameters<typeof InstanceBusinessKeys>[0]) {
    this.#keys = new InstanceBusinessKeys(options);
  }

  /** The list with its keys, `find` being the search that it answers. */
  async addTo(snapshot: WorkTaskSnapshot, find?: string): Promise<WorkTaskSnapshot> {
    if (snapshot.tasks.length === 0) return snapshot;
    const entries = snapshot.tasks.map(({ task, hostingInstance }) => searchedTask(task, hostingInstance));
    const keys = find === undefined ? await this.#keys.ownAndOriginal(entries) : await this.#keys.reasonsFor(find, entries, true);
    return { ...snapshot, tasks: snapshot.tasks.map((task, index) => {
      const businessKeys = keys[index];
      return businessKeys === undefined ? task : { ...task, businessKeys };
    }) };
  }

  searchFor(find: string): EntrySearch {
    return this.#keys.searchFor(find);
  }
}

/** A task as a search sees it. */
export function searchedTask(
  { id, name, metadata, calledProcess }: Pick<PublicWorkTask["task"], "calledProcess" | "id" | "metadata" | "name">, { processInstanceId, definition }: PublicWorkTask["hostingInstance"],
): SearchedEntry {
  return {
    hostingProcessInstanceId: processInstanceId, processInstanceId: id.processInstanceId,
    texts: [name, id.elementId, definition.processId, calledProcess?.processId, processInstanceId, id.processInstanceId, metadata?.assignment.candidates[0].id],
  };
}
