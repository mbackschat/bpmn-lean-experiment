import type { DefinitionVersionRegistrar } from "@bpmn-lean/platform-engine-gateway";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { DefinitionArtifactIntegrityError, PendingVersionUnreadableError } from "./contracts.js";
import type { DefinitionMetadata, ExactArtifactStore } from "./contracts.js";
import { readRetainedDefinitionArtifacts } from "./definition-artifacts.js";
import { UnproducibleVersion, registerRetainedDefinitionVersion, type EngineAnswer } from "./definition-engine-registration.js";
import { registerInVersionOrder } from "./definition-registration-order.js";
import {
  PostgresqlDefinitionRepository,
  recordPostgresqlEngineRegistration,
} from "./postgresql-definition-repository.js";
import {
  decodeDefinitionsRecoveryCandidateKey,
  DefinitionsRecoveryFamily,
} from "./postgresql-definitions-recovery-candidate-source.js";
import {
  completeWithoutDatabaseChange,
  failRecovery,
  PostgresqlDefinitionsRecoveryFailureCode,
  PostgresqlDefinitionsRecoveryFailureEvidence,
  PostgresqlDefinitionsRecoveryStepKind,
  retryHostUnavailable,
} from "./postgresql-definitions-recovery-step.js";
import type { PostgresqlDefinitionsRecoveryStepResult } from "./postgresql-definitions-recovery-step.js";

export type PostgresqlEngineRegistrationRecoveryStepOptions = Readonly<{
  runtime: PostgresqlRuntime;
  artifacts: ExactArtifactStore;
  registrar: Pick<DefinitionVersionRegistrar, "recordedVersion" | "registerDefinitionVersion">;
}>;

/**
 * Registers one process's versions that have no recorded engine answer, in version order, as a deploy whose replica
 * stopped before the answer was recorded would have (`registerInVersionOrder`). Every answer, a refusal included, is recorded in the
 * fenced transaction, those before a failure too; the process is then taken up again for its other versions. A host failure, or a refusal that
 * decides nothing about the version, before any answer records nothing and retries the process later. So does a version that cannot be read, past which no later one of its
 * process is sent; one that does not even tell its process holds up every process, as at a local start.
 */
export class PostgresqlEngineRegistrationRecoveryStep {
  readonly #options: PostgresqlEngineRegistrationRecoveryStepOptions;
  readonly #definitions: PostgresqlDefinitionRepository;

  constructor(options: PostgresqlEngineRegistrationRecoveryStepOptions) {
    this.#options = options;
    this.#definitions = new PostgresqlDefinitionRepository(options.runtime);
  }

  async prepare(itemKey: Uint8Array): Promise<PostgresqlDefinitionsRecoveryStepResult> {
    const candidate = decodeDefinitionsRecoveryCandidateKey(DefinitionsRecoveryFamily.EngineRegistration, itemKey);
    if (candidate.family !== DefinitionsRecoveryFamily.EngineRegistration) {
      throw new TypeError("engine-registration candidate family drifted");
    }
    // Of every process: one that does not tell its process rejects here.
    if (!(await this.#definitions.listPendingEngineRegistrations()).some(({ processId }) => processId === candidate.processId)) return completeWithoutDatabaseChange();
    const answers: Array<Readonly<{ definition: DefinitionMetadata; answer: EngineAnswer }>> = [];
    try {
      const kept = await registerInVersionOrder({
        definitions: this.#definitions,
        engine: this.#options.registrar,
        ask: async (definition) => await registerRetainedDefinitionVersion(this.#options.registrar, definition,
          await readRetainedDefinitionArtifacts(this.#options.artifacts, this.#definitions, definition), UnproducibleVersion.LeavePending),
        record: async (definition, answer) => { answers.push({ definition, answer }); },
      }, candidate.processId);
      const [error] = kept.values();
      if (answers.length === 0 && error !== undefined) return retryHostUnavailable({ error });
    } catch (error: unknown) {
      if (answers.length === 0) {
        if (error instanceof PendingVersionUnreadableError) throw error;
        return error instanceof DefinitionArtifactIntegrityError
          ? failRecovery(PostgresqlDefinitionsRecoveryFailureCode.MissingArtifact, PostgresqlDefinitionsRecoveryFailureEvidence.Artifact, { error })
          : retryHostUnavailable({ error });
      }
    }
    return {
      kind: PostgresqlDefinitionsRecoveryStepKind.Complete,
      cause: null,
      apply: async (session) => {
        for (const { definition, answer } of answers) {
          await recordPostgresqlEngineRegistration(
            session,
            { processId: definition.processId, version: definition.version },
            answer.registration,
            answer.registered,
          );
        }
      },
    };
  }
}
