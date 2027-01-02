import { ArtifactPutStatus } from "@bpmn-lean/platform-artifact-store";
import { SqliteDefinitionScheduleRepository } from "@bpmn-lean/platform-definitions";
import type { DefinitionMetadata } from "@bpmn-lean/platform-definitions";

import { registerScheduleEngineChangeContract } from "./support/definition-schedule-engine-change-contract.ts";

registerScheduleEngineChangeContract("the local platform", async (metadata, bytes) => {
  const definition: DefinitionMetadata = { ...structuredClone(metadata), version: 1 };
  const schedules = new SqliteDefinitionScheduleRepository(":memory:");
  return {
    definition,
    definitions: {
      allocateNext: async () => { throw new Error("deployment is outside this fixture"); },
      listLatest: async () => [definition],
      decisionFiles: async () => [], decisionsElsewhere: async () => [], listVersions: async () => [definition],
      get: async () => structuredClone(definition),
    },
    artifacts: { put: async () => ({ status: ArtifactPutStatus.Stored }), get: async () => Uint8Array.from(bytes) },
    schedules,
    recover: async (service) => {
      const failures: unknown[] = [];
      await service.reconcileAll({ reportFailure: (error) => failures.push(error) });
      return failures;
    },
    close: async () => schedules.close(),
  };
});
