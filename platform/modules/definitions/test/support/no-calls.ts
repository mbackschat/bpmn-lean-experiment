import type { DefinitionCallRepository, DefinitionEngineRegistrationRepository } from "@bpmn-lean/platform-definitions";

/** A store in which no version calls a process of another file or waits for one. */
export const noCalls: DefinitionCallRepository & Pick<DefinitionEngineRegistrationRepository, "pendingProcesses" | "recordCallRefusal" | "replacingFile"> = {
  pendingProcesses: async () => [],
  recordCallRefusal: async () => undefined,
  replacingFile: async () => null,
  registeredProcesses: async () => null,
  registeredProcessesOf: async () => [],
  newestProcesses: async () => [],
  reachedByNewest: async () => [],
  callersInForce: async () => ({ callers: [], total: 0, behind: 0 }),
  olderCallers: async () => ({ callers: [], total: 0 }),
  storedSources: async () => new Map(),
  versionOfSource: async () => null,
};
