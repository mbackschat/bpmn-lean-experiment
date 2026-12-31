import type { DefinitionVersionRegistrar } from "@bpmn-lean/platform-engine-gateway";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { DefinitionArtifactIntegrityError, PendingVersionUnreadableError } from "./contracts.js";
import type { CallRefusal, DefinitionMetadata, ExactArtifactStore } from "./contracts.js";
import { readRetainedDefinitionArtifacts } from "./definition-artifacts.js";
import { UnproducibleVersion, registerRetainedDefinitionVersion, type EngineAnswer } from "./definition-engine-registration.js";
import { heldBackFailure, registerInVersionOrder } from "./definition-registration-order.js";
import {
  PostgresqlDefinitionRepository,
  recordPostgresqlCallRefusal,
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
 *
 * Versions kept back by what they call leave the process undecided: a deployment ends that and no repetition does, so the pause before
 * the next question grows. The operator is told once for each reason, with the change that stores it.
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
    const refusals: Array<Readonly<{ definition: DefinitionMetadata; refusal: CallRefusal | null }>> = [];
    let isKeptBack = false;
    try {
      const kept = await registerInVersionOrder({
        definitions: this.#definitions,
        engine: this.#options.registrar,
        ask: async (definition) => await registerRetainedDefinitionVersion(this.#options.registrar, definition,
          await readRetainedDefinitionArtifacts(this.#options.artifacts, this.#definitions, definition), UnproducibleVersion.LeavePending),
        record: async (definition, answer) => { answers.push({ definition, answer }); },
        keepBack: async (definition, refusal) => { refusals.push({ definition, refusal }); },
      }, candidate.processId);
      isKeptBack = kept.size > 0;
    } catch (error: unknown) {
      if (answers.length === 0) {
        if (error instanceof PendingVersionUnreadableError) throw error;
        return error instanceof DefinitionArtifactIntegrityError
          ? failRecovery(PostgresqlDefinitionsRecoveryFailureCode.MissingArtifact, PostgresqlDefinitionsRecoveryFailureEvidence.Artifact, { error })
          : retryHostUnavailable({ error });
      }
    }
    const news = refusals.flatMap(({ definition, refusal }) => refusal === null ? [] : [heldBackFailure(definition, refusal)])[0];
    return {
      kind: answers.length === 0 && isKeptBack ? PostgresqlDefinitionsRecoveryStepKind.Undecided : PostgresqlDefinitionsRecoveryStepKind.Complete,
      cause: news === undefined ? null : { error: news },
      apply: async (session) => {
        for (const { definition, refusal } of refusals) await recordPostgresqlCallRefusal(session, definition, refusal);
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
