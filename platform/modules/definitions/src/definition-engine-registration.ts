import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { DefinitionRegistrationStatus, definitionRegistrationSettingsCode } from "@bpmn-lean/platform-engine-gateway";
import type { DefinitionVersionRegistrar } from "@bpmn-lean/platform-engine-gateway";

import { DefinitionRegistrationNotTakenError, DefinitionRegistrationUndecidedError } from "./contracts.js";
import type { RetainedDefinitionArtifacts } from "./definition-artifacts.js";
import type { DefinitionEngineRegistration, DefinitionMetadata, DefinitionReference, DefinitionRepository } from "./contracts.js";

/** What becomes of a version the engine makes no registrable program of, while no record tells that it was registered. */
export enum UnproducibleVersion {
  /** It ends as refused, so that the later versions of its process can register: for a deploy, the operator's own act. */
  Refuse,
  /** It stays pending, since an engine before an update may have sent it, and that sending may still arrive. */
  LeavePending,
}

/** The pending version as it is stored; one that cannot be read throws, and no later version of its process may register. */
export async function readPendingVersion(
  definitions: Pick<DefinitionRepository, "get">,
  pending: DefinitionReference,
): Promise<DefinitionMetadata> {
  const definition = await definitions.get(pending);
  if (definition === null) throw new TypeError("a pending definition version is not stored under its identity");
  return definition;
}

/**
 * Registers one stored version with the engine from its retained exact artifacts and answers the registration to
 * record. The engine answers a repeated registration as the first, so every caller may register a version again
 * until an answer is recorded. A recorded one is never asked for again, so only an answer that every later registration
 * would get is one: a registration the engine had no room for throws `DefinitionRegistrationNotTakenError`, and one it
 * refused for this deployment's settings or for the moment, or a version left pending, `DefinitionRegistrationUndecidedError`.
 */
export async function registerRetainedDefinitionVersion(
  registrar: DefinitionVersionRegistrar,
  definition: DefinitionMetadata,
  retained: RetainedDefinitionArtifacts,
  unproducible: UnproducibleVersion,
): Promise<DefinitionEngineRegistration> {
  const result = await registrar.registerDefinitionVersion({
    bytes: retained.bytes,
    sourceId: definition.source.id,
    expectedSha256: definition.source.sha256,
    semanticProfile: definition.semanticProfile,
    expectedProcessId: definition.processId,
    version: definition.version,
    sourceOverlay: retained.sourceOverlay,
  });
  switch (result.status) {
    case DefinitionRegistrationStatus.Registered:
      return { state: "registered" };
    case DefinitionRegistrationStatus.Refused:
    case DefinitionRegistrationStatus.IntegrityFailure:
      return { state: "refused", code: result.failure.code };
    case DefinitionRegistrationStatus.Unproducible:
      if (unproducible === UnproducibleVersion.Refuse) return { state: "refused", code: result.failure.code };
      throw new DefinitionRegistrationUndecidedError(definition, result.failure.code, FailureDiagnosis.EngineRegistrationUndecided);
    case DefinitionRegistrationStatus.Undecided:
      throw new DefinitionRegistrationUndecidedError(definition, result.failure.code,
        result.failure.code === definitionRegistrationSettingsCode ? FailureDiagnosis.EngineSettings : FailureDiagnosis.EngineRegistrationUndecided);
    case DefinitionRegistrationStatus.NotTaken:
      throw new DefinitionRegistrationNotTakenError(definition, result.code);
  }
}
