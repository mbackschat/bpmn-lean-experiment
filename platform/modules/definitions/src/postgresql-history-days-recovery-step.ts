import { UndecodableValueError } from "@bpmn-lean/platform-contracts";
import type { StatedHistoryDays } from "@bpmn-lean/platform-contracts";
import type { DefinitionCompiler } from "@bpmn-lean/platform-engine-gateway";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { RecoveryCause } from "@bpmn-lean/platform-recovery-runtime";

import { DefinitionArtifactIntegrityError } from "./contracts.js";
import type { DefinitionReference, ExactArtifactStore } from "./contracts.js";
import { readRetainedDefinition } from "./definition-artifacts.js";
import { PostgresqlDefinitionRepository } from "./postgresql-definition-repository.js";
import { decodeDefinitionsRecoveryCandidateKey, DefinitionsRecoveryFamily } from "./postgresql-definitions-recovery-candidate-source.js";
import { PostgresqlDefinitionsRecoveryStepKind } from "./postgresql-definitions-recovery-step.js";
import type { PostgresqlDefinitionsRecoveryStepResult } from "./postgresql-definitions-recovery-step.js";
import { recordPostgresqlHistoryDays } from "./postgresql-history-days.js";

/**
 * Reads the file of one version that was stored before its days of history were, and keeps them. A file that the engine cannot read as it is
 * set up now, and one that is missing or damaged in the store, leaves the version unread and rests for a day: each Worker asks for the due
 * ones several times a second, so a version that stayed due would be read and compiled again for good.
 */
export class PostgresqlHistoryDaysRecoveryStep {
  readonly #definitions: PostgresqlDefinitionRepository;

  constructor(private readonly options: Readonly<{ runtime: PostgresqlRuntime; artifacts: ExactArtifactStore; compiler: Pick<DefinitionCompiler, "readDefinitionNotices"> }>) {
    this.#definitions = new PostgresqlDefinitionRepository(options.runtime);
  }

  async prepare(itemKey: Uint8Array): Promise<PostgresqlDefinitionsRecoveryStepResult> {
    const candidate = decodeDefinitionsRecoveryCandidateKey(DefinitionsRecoveryFamily.HistoryDays, itemKey);
    if (candidate.family !== DefinitionsRecoveryFamily.HistoryDays) throw new TypeError("history-days candidate family drifted");
    const { stated, cause } = await this.#read(candidate.reference);
    return {
      kind: PostgresqlDefinitionsRecoveryStepKind.Complete, cause,
      apply: async (session) => { await recordPostgresqlHistoryDays(session, candidate.reference, stated); },
    };
  }

  async #read(reference: DefinitionReference): Promise<Readonly<{ stated: StatedHistoryDays | null; cause: RecoveryCause }>> {
    try {
      const definition = await this.#definitions.get(reference);
      const reading = definition === null ? null : await readRetainedDefinition(this.options.compiler, this.options.artifacts, this.#definitions, definition);
      return { stated: reading?.historyDays ?? null, cause: null };
    } catch (error: unknown) {
      // Damage that lasts. Any other failure, as of the connection, is tried again after the pause of its family.
      if (error instanceof DefinitionArtifactIntegrityError || error instanceof UndecodableValueError) return { stated: null, cause: { error } };
      throw error;
    }
  }
}
