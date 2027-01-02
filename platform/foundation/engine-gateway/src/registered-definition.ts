/** What the engine tells of a version it registered, in Product 2's terms. */
import type { EngineDeploymentResult, EngineDeploymentStatus, EngineProcessVersion } from "@bpmn-lean/engine-api";

import type { EngineNumberedProcess, RegisteredDefinition } from "./index.js";

export function registeredDefinition(
  { versions, calls }: Extract<EngineDeploymentResult, { status: EngineDeploymentStatus.Registered }>,
): RegisteredDefinition {
  return {
    numbers: versions.map(([processId, version]) => ({ processId, version })),
    calls: calls?.map(({ caller, element, called, within }) => ({ caller: numbered(caller), element, called: numbered(called), within })) ?? null,
  };
}

function numbered({ key, version, deployedAs }: EngineProcessVersion): EngineNumberedProcess {
  return {
    processId: key, version,
    deployedAs: deployedAs === null ? null : { processId: deployedAs.definitionKey, version: deployedAs.version, sourceSha256: deployedAs.sha256 },
  };
}
