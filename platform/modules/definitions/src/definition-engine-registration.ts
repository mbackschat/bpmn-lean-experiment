import { FailureDiagnosis, UndecodableValueError } from "@bpmn-lean/platform-contracts";
import { DefinitionRegistrationStatus, definitionMessageStartersFullCode, definitionRegistrationOtherVersionCode, unknownProfileCode } from "@bpmn-lean/platform-engine-gateway";
import type { DefinitionCompiler, DefinitionVersionRegistrar, RegisteredDefinition } from "@bpmn-lean/platform-engine-gateway";

import { DefinitionCallsUnfitError, DefinitionRegistrationNotTakenError, DefinitionRegistrationUndecidedError, versionReplacedCode } from "./contracts.js";
import type { RetainedDefinitionArtifacts } from "./definition-artifacts.js";
import type { DefinitionEngineRegistration, DefinitionMetadata, DefinitionRepository, PendingDefinitionReference } from "./contracts.js";

/** What becomes of a version the engine makes no registrable program of, while no record tells that it was registered. */
export enum UnproducibleVersion {
  /** It ends as refused, so that the later versions of its process can register: for a deploy, the operator's own act. */
  Refuse,
  /** It stays pending, since an engine before an update may have sent it, and that sending may still arrive. */
  LeavePending,
}

const sha256Pattern = /^[0-9a-f]{64}$/u;

/**
 * The pending version as it is stored; one that cannot be read, or holds what no registration can name, throws, and no
 * later version of its process may register. Judged here and not by the engine, whose failure would look like its transport's.
 */
export async function readPendingVersion(
  definitions: Pick<DefinitionRepository, "get">,
  pending: PendingDefinitionReference,
): Promise<DefinitionMetadata> {
  const { processId, version } = pending;
  if (version === null) throw new UndecodableValueError("a pending definition version is stored under a number no version can have");
  const definition = await definitions.get({ processId, version });
  if (definition === null) throw new UndecodableValueError("a pending definition version is not stored under its identity");
  for (const [name, value] of [["source_id", definition.source.id], ["semantic_profile", definition.semanticProfile]] as const) {
    if (value.length === 0 || !value.isWellFormed()) throw new UndecodableValueError(`a pending definition version has invalid ${name}`);
  }
  if (!sha256Pattern.test(definition.source.sha256)) throw new UndecodableValueError("a pending definition version has invalid source_sha256");
  return definition;
}

/** The answer to record for a version, with what the engine told of one that it registered. */
export type EngineAnswer = Readonly<{ registration: DefinitionEngineRegistration; registered: RegisteredDefinition | null }>;

/**
 * Registers one stored version with the engine from its retained exact artifacts and answers the registration to
 * record. The engine answers a repeated registration as the first, so every caller may register a version again
 * until an answer is recorded. A recorded one is never asked for again, so only an answer that every later registration
 * would get is one: a registration the engine had no room for throws `DefinitionRegistrationNotTakenError`, one it
 * refused for this deployment or for the moment, or a version left pending, `DefinitionRegistrationUndecidedError`, and one it refused
 * for the processes that the version calls `DefinitionCallsUnfitError`.
 */
export async function registerRetainedDefinitionVersion(
  registrar: Pick<DefinitionVersionRegistrar, "registerDefinitionVersion">,
  definition: DefinitionMetadata,
  retained: RetainedDefinitionArtifacts,
  unproducible: UnproducibleVersion,
): Promise<EngineAnswer> {
  const refused = (code: string, evidence?: string): EngineAnswer => ({ registration: { state: "refused", code, ...evidence === undefined ? {} : { evidence } }, registered: null });
  const result = await registrar.registerDefinitionVersion({
    bytes: retained.bytes,
    sourceId: definition.source.id,
    expectedSha256: definition.source.sha256,
    semanticProfile: definition.semanticProfile,
    expectedProcessId: definition.processId,
    version: definition.version,
    sourceOverlay: retained.sourceOverlay,
    resources: retained.resources,
  });
  switch (result.status) {
    case DefinitionRegistrationStatus.Registered:
      return { registration: { state: "registered" }, registered: result.registered };
    case DefinitionRegistrationStatus.Refused:
    case DefinitionRegistrationStatus.IntegrityFailure:
      return refused(result.failure.code);
    case DefinitionRegistrationStatus.Unproducible:
      if (unproducible === UnproducibleVersion.Refuse) return refused(result.failure.code);
      throw new DefinitionRegistrationUndecidedError(definition, result.failure.code, FailureDiagnosis.EngineRegistrationUndecided);
    case DefinitionRegistrationStatus.CalledUnfit:
      throw new DefinitionCallsUnfitError(definition, { kind: "refused", ...result.failure });
    case DefinitionRegistrationStatus.Undecided:
      throw new DefinitionRegistrationUndecidedError(definition, result.failure.code, undecidedDiagnosis(result.failure.code),
        result.failure.code === definitionMessageStartersFullCode ? result.failure.evidence : null);
    // The engine has a later version than any that this store knows of, as after the store was put back to an older state.
    case DefinitionRegistrationStatus.Passed:
      return refused(versionReplacedCode, result.by === definition.version ? `The engine has another file of \`${definition.processId}\` under this number already.`
        : `The engine has version ${String(result.by)} of \`${definition.processId}\` already.`);
    case DefinitionRegistrationStatus.NotTaken:
      throw new DefinitionRegistrationNotTakenError(definition, result.code);
  }
}

/**
 * `engine`, whose every registered answer waits for `registered` before the caller can record it. The caller tells there which
 * engine took the version, since the first recorded one ties the store to it.
 */
export function announcingRegistrations(
  engine: DefinitionCompiler & DefinitionVersionRegistrar, registered: () => Promise<void>,
): DefinitionCompiler & DefinitionVersionRegistrar {
  return {
    compileDefinition: (request) => engine.compileDefinition(request),
    readDefinitionNotices: (request, version) => engine.readDefinitionNotices(request, version),
    registeredVersions: (sendBeforeEpochMs) => engine.registeredVersions(sendBeforeEpochMs),
    recordedVersion: (version, sendBeforeEpochMs) => engine.recordedVersion(version, sendBeforeEpochMs),
    registerDefinitionVersion: async (request) => {
      const answer = await engine.registerDefinitionVersion(request);
      if (answer.status === DefinitionRegistrationStatus.Registered) await registered();
      return answer;
    },
  };
}

function undecidedDiagnosis(code: string): FailureDiagnosis {
  switch (code) {
    case unknownProfileCode:
      return FailureDiagnosis.EngineProfileUnknown;
    case definitionRegistrationOtherVersionCode:
      return FailureDiagnosis.EnginePopulationOtherVersion;
    default:
      return FailureDiagnosis.EngineRegistrationUndecided;
  }
}
