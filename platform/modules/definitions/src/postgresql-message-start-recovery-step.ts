import { DefinitionArtifactIntegrityError } from "./contracts.js";
import { readRetainedDefinitionArtifacts } from "./definition-artifacts.js";
import type { RetainedDefinitionArtifacts } from "./definition-artifacts.js";
import type { DefinitionDeploymentScope, DefinitionStartDeploymentRefusal } from "@bpmn-lean/platform-engine-gateway";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import type { DefinitionRepository, ExactArtifactStore } from "./contracts.js";
import type { ProcessWorkLocatorFactory } from "./confirmed-process-instance-contracts.js";
import { toPublicDefinition } from "./definition-public-values.js";
import {
  messageStartPublicationHostRequest,
} from "./message-start-publication-host-request.js";
import {
  MessageStartPublicationState,
} from "./message-start-publication-contracts.js";
import type {
  MessageStartPublicationHost,
  MessageStartPublicationIdentityPolicy,
  MessageStartPublicationRecord,
  MessageStartPublicationState as MessageStartState,
} from "./message-start-publication-contracts.js";
import {
  messageStartDefinitionFault,
  messageStartRowFault,
} from "./message-start-publication-row.js";
import type { MessageStartRowFault } from "./message-start-publication-row.js";
import {
  decodeDefinitionsRecoveryCandidateKey,
  DefinitionsRecoveryFamily,
} from "./postgresql-definitions-recovery-candidate-source.js";
import {
  completeWithoutDatabaseChange,
  failRecovery,
  PostgresqlDefinitionsRecoveryFailureCode,
  PostgresqlDefinitionsRecoveryFailureEvidence,
  PostgresqlDefinitionsRecoveryIntermediateResult,
  PostgresqlDefinitionsRecoveryStepKind,
  PostgresqlDefinitionsRecoveryStoredValueError,
  retryEvidenceMissing,
  retryHostUnavailable,
  retryStartPending,
  undecidedStart,
} from "./postgresql-definitions-recovery-step.js";
import type {
  PostgresqlDefinitionsRecoveryStepResult,
} from "./postgresql-definitions-recovery-step.js";
import {
  applyMessageStartRecovery,
  readMessageStartRecoveryRecord,
} from "./postgresql-message-start-recovery-storage.js";

export type PostgresqlMessageStartRecoveryStepOptions = Readonly<{
  runtime: PostgresqlRuntime;
  artifacts: ExactArtifactStore;
  definitions: Pick<DefinitionRepository, "get">;
  identities: MessageStartPublicationIdentityPolicy;
  host: Pick<MessageStartPublicationHost, "deployment" | "start" | "describe">;
  locators: Pick<ProcessWorkLocatorFactory, "canonicalLocator">;
}>;

/**
 * Recovers one retained Message Start identity without preparation or redispatch, judging the row as the request path
 * does (`MessageStartPublicationService`): each write takes only the exact row it judged, and a row another process moved
 * is left to a later pass.
 */
export class PostgresqlMessageStartRecoveryStep {
  readonly #options: PostgresqlMessageStartRecoveryStepOptions;

  constructor(options: PostgresqlMessageStartRecoveryStepOptions) {
    this.#options = options;
  }

  async prepare(itemKey: Uint8Array): Promise<PostgresqlDefinitionsRecoveryStepResult> {
    const candidate = decodeDefinitionsRecoveryCandidateKey(
      DefinitionsRecoveryFamily.MessageStart,
      itemKey,
    );
    if (candidate.family !== DefinitionsRecoveryFamily.MessageStart) {
      throw new TypeError("Message Start candidate family drifted");
    }
    let record;
    try {
      record = await readMessageStartRecoveryRecord(
        this.#options.runtime,
        candidate.publicationId,
        false,
      );
    } catch (error: unknown) {
      if (!(error instanceof PostgresqlDefinitionsRecoveryStoredValueError)) {
        throw error;
      }
      return failRecovery(
        PostgresqlDefinitionsRecoveryFailureCode.StoredCorruption,
        PostgresqlDefinitionsRecoveryFailureEvidence.StoredRow,
      );
    }
    if (record === null) return completeWithoutDatabaseChange();
    if (record.state === MessageStartPublicationState.IntegrityFailure) return completeWithoutDatabaseChange();
    const corrupt = messageStartRowFault(record, this.#options.identities);
    if (corrupt !== null) return refuse(record, corrupt);
    if (record.state === MessageStartPublicationState.Accepted) return apply(record, null, this.#confirmation(record));
    const drifted = messageStartDefinitionFault(record, await this.#options.definitions.get({
      processId: record.definition.processId,
      version: record.definition.version,
    }));
    if (drifted !== null) return refuse(record, drifted);
    switch (record.state) {
      case MessageStartPublicationState.Reserved:
        return await this.#dispatch(record);
      case MessageStartPublicationState.Starting:
      case MessageStartPublicationState.Indeterminate:
        return await this.#observe(record);
      default:
        return assertNever(record.state);
    }
  }

  async #dispatch(
    record: MessageStartPublicationRecord,
  ): Promise<PostgresqlDefinitionsRecoveryStepResult> {
    let retained: RetainedDefinitionArtifacts;
    try {
      retained = await readRetainedDefinitionArtifacts(this.#options.artifacts, record.definition);
    } catch (error: unknown) {
      if (!(error instanceof DefinitionArtifactIntegrityError)) throw error;
      return failRecovery(PostgresqlDefinitionsRecoveryFailureCode.MissingArtifact, PostgresqlDefinitionsRecoveryFailureEvidence.Artifact);
    }
    const request = messageStartPublicationHostRequest(
      retained.bytes,
      record.definition,
      record.messageStart,
      record.identity,
      retained.sourceOverlay,
    );
    let deployment: DefinitionDeploymentScope | DefinitionStartDeploymentRefusal;
    try {
      deployment = await this.#options.host.deployment(request);
    } catch {
      return retryHostUnavailable();
    }
    if ("refused" in deployment) {
      // The registration may still arrive, and nothing was sent.
      return deployment.refused === "unregistered"
        ? retryEvidenceMissing()
        : apply(record, MessageStartPublicationState.IntegrityFailure);
    }
    const scope = deployment;
    const starting = {
      ...structuredClone(record),
      state: MessageStartPublicationState.Starting,
    };
    return {
      kind: PostgresqlDefinitionsRecoveryStepKind.Intermediate,
      applyWhileOwned: async (session) => {
        const applied = await applyMessageStartRecovery(
          session,
          record,
          MessageStartPublicationState.Starting,
          null,
        );
        return applied
          ? PostgresqlDefinitionsRecoveryIntermediateResult.Applied
          : PostgresqlDefinitionsRecoveryIntermediateResult.LeaseLost;
      },
      continue: async () => {
        let result;
        try {
          result = await this.#options.host.start({
            ...request,
            bytes: Uint8Array.from(request.bytes),
            expectedIntent: { ...record.intent },
            deployment: scope,
          });
        } catch {
          return retryHostUnavailable();
        }
        switch (result.status) {
          case "started":
            return endDispatched(starting, MessageStartPublicationState.Accepted, this.#confirmation(starting));
          case "rejected":
          case "integrityFailure":
            return endDispatched(starting, MessageStartPublicationState.IntegrityFailure, null);
          default:
            return assertNever(result);
        }
      },
    };
  }

  async #observe(
    record: MessageStartPublicationRecord,
  ): Promise<PostgresqlDefinitionsRecoveryStepResult> {
    let result;
    try {
      result = await this.#options.host.describe({
        workflowId: record.identity.workflowId,
        expectedIntent: { ...record.intent },
      });
    } catch {
      return retryHostUnavailable();
    }
    switch (result.status) {
      case "matching":
        return apply(
          record,
          MessageStartPublicationState.Accepted,
          this.#confirmation(record),
        );
      case "pending":
        return retryStartPending();
      case "notCommitted":
        return apply(record, MessageStartPublicationState.IntegrityFailure);
      case "missing":
        return record.state === MessageStartPublicationState.Starting
          ? undecidedStart(async (session) => {
              await applyMessageStartRecovery(session, record, MessageStartPublicationState.Indeterminate, null);
            })
          : undecidedStart();
      case "divergent":
        return apply(record, MessageStartPublicationState.IntegrityFailure);
      case "unavailable":
        return retryHostUnavailable();
      default:
        return assertNever(result.status);
    }
  }

  #confirmation(record: MessageStartPublicationRecord) {
    return {
      instance: {
        processInstanceId: record.identity.processInstanceId,
        definition: toPublicDefinition(record.definition),
      },
      locator: this.#options.locators.canonicalLocator(
        record.identity.processInstanceId,
      ),
    };
  }
}

function refuse(record: MessageStartPublicationRecord, fault: MessageStartRowFault): PostgresqlDefinitionsRecoveryStepResult {
  return fault.proven ? apply(record, MessageStartPublicationState.IntegrityFailure) : retryEvidenceMissing();
}

/**
 * Ends the row by the answer to its one dispatch, this step's, also when a reader who found no start yet left it
 * `indeterminate` meanwhile.
 */
function endDispatched(
  starting: MessageStartPublicationRecord,
  next: typeof MessageStartPublicationState.Accepted | typeof MessageStartPublicationState.IntegrityFailure,
  confirmation: Parameters<typeof applyMessageStartRecovery>[3],
): PostgresqlDefinitionsRecoveryStepResult {
  const undecided = { ...starting, state: MessageStartPublicationState.Indeterminate };
  return {
    kind: PostgresqlDefinitionsRecoveryStepKind.Complete,
    apply: async (session) => {
      if (await applyMessageStartRecovery(session, starting, next, confirmation)) return;
      await applyMessageStartRecovery(session, undecided, next, confirmation);
    },
  };
}

function apply(
  record: MessageStartPublicationRecord,
  next: MessageStartState | null,
  confirmation: Parameters<typeof applyMessageStartRecovery>[3] = null,
): PostgresqlDefinitionsRecoveryStepResult {
  const expected = structuredClone(record);
  const publication = confirmation === null ? null : structuredClone(confirmation);
  return {
    kind: PostgresqlDefinitionsRecoveryStepKind.Complete,
    apply: async (session) => {
      await applyMessageStartRecovery(session, expected, next, publication);
    },
  };
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported Message Start recovery variant: ${String(value)}`);
}
