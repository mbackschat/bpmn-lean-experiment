import {
  DefinitionStartReadinessStatus,
  DefinitionStartStatus as EngineDefinitionStartStatus,
} from "@bpmn-lean/platform-engine-gateway";
import type {
  DefinitionStartReadiness,
  DefinitionStartPreparationResult,
  DefinitionStartResult as EngineDefinitionStartResult,
  DefinitionVersionStartRequest,
  DefinitionVersionStarter,
} from "@bpmn-lean/platform-engine-gateway";
import type { StartRecoveryOptions } from "@bpmn-lean/platform-recovery-runtime";
import {
  decodeCanonicalDefinitionVersionStartCommand,
  serializeDefinitionVersionStartCommand,
} from "@bpmn-lean/platform-contracts";
import type {
  DefinitionVersionStartCommand,
  DeployedDefinitionVersion,
} from "@bpmn-lean/platform-contracts";

import {
  DefinitionStartIntegrityError,
  DefinitionArtifactIntegrityError,
  DefinitionVersionStartStatus,
} from "./contracts.js";
import type {
  DefinitionMetadata,
  DefinitionReference,
  DefinitionRepository,
  DefinitionVersionStartResult,
  ExactArtifactStore,
} from "./contracts.js";
import { readRetainedDefinitionArtifacts } from "./definition-artifacts.js";
import type { RetainedDefinitionArtifacts } from "./definition-artifacts.js";
import { cloneSourceOverlayIdentity, equalSourceOverlayIdentity, cloneDefinitionMetadata } from "./definition-values.js";
import {
  ConfirmedProcessInstanceIntegrityError,
  ConfirmedProcessInstanceState,
} from "./confirmed-process-instance-contracts.js";
import type {
  DirectProcessInstanceDispatchResult,
  DirectProcessInstanceHost,
  DirectProcessInstanceReadiness,
} from "./confirmed-process-instance-contracts.js";
import type {
  ConfirmedProcessInstancePublicationService,
} from "./confirmed-process-instance-publication-service.js";
import { toPublicDefinition } from "./definition-public-values.js";

export type ProcessInstanceIdGenerator = () => string;

/** Starts one exact stored definition version through the narrowed engine boundary. */
export class DefinitionStartService {
  readonly #starter: DefinitionVersionStarter;
  readonly #artifacts: ExactArtifactStore;
  readonly #repository: DefinitionRepository;
  readonly #processInstanceIdGenerator: ProcessInstanceIdGenerator;
  readonly #confirmedInstances: ConfirmedProcessInstancePublicationService;

  constructor(
    starter: DefinitionVersionStarter,
    artifacts: ExactArtifactStore,
    repository: DefinitionRepository,
    processInstanceIdGenerator: ProcessInstanceIdGenerator,
    confirmedInstances: ConfirmedProcessInstancePublicationService,
  ) {
    this.#starter = starter;
    this.#artifacts = artifacts;
    this.#repository = repository;
    this.#processInstanceIdGenerator = processInstanceIdGenerator;
    this.#confirmedInstances = confirmedInstances;
  }

  async start(
    reference: DefinitionReference,
    command: DefinitionVersionStartCommand,
  ): Promise<DefinitionVersionStartResult> {
    const startCommandBytes = serializeDefinitionVersionStartCommand(command);
    const capturedCommand = decodeCanonicalDefinitionVersionStartCommand(
      startCommandBytes,
    );
    const selectedReference = cloneReference(reference);
    const stored = await this.#repository.get(selectedReference);
    if (stored === null) {
      return {
        status: DefinitionVersionStartStatus.NotFound,
        reference: selectedReference,
      };
    }
    const definition = cloneDefinitionMetadata(stored);
    if (
      definition.processId !== selectedReference.processId ||
      definition.version !== selectedReference.version
    ) {
      throw new DefinitionStartIntegrityError(selectedReference);
    }
    const { bytes, sourceOverlay } = await readRetainedDefinitionArtifacts(this.#artifacts, definition);

    const processInstanceId = this.#processInstanceIdGenerator();
    requireProcessInstanceId(processInstanceId);
    const request = {
      bytes: Uint8Array.from(bytes),
      sourceId: definition.source.id,
      expectedSha256: definition.source.sha256,
      semanticProfile: definition.semanticProfile,
      expectedProcessId: definition.processId,
      version: definition.version,
      processInstanceId,
      initialVariables: capturedCommand.initialVariables,
      ...(sourceOverlay === null ? {} : { sourceOverlay }),
    } satisfies DefinitionVersionStartRequest;
    const prepared = await this.#starter.prepareDefinitionVersion(request);
    requireExactDefinitionBinding(
      prepared,
      processInstanceId,
      definition,
      selectedReference,
    );

    switch (prepared.status) {
      case EngineDefinitionStartStatus.Admitted: {
        // A stored start may be sent once only, so one that cannot be sent now is not stored.
        const readiness = await this.#starter.readyDefinitionVersionStart({
          ...request,
          initialVariables: decodeCanonicalDefinitionVersionStartCommand(startCommandBytes).initialVariables,
          expectedIntent: prepared.intent,
          deployment: prepared.deployment,
        });
        switch (readiness.status) {
          case DefinitionStartReadinessStatus.Ready:
            break;
          case DefinitionStartReadinessStatus.Undecided:
          case DefinitionStartReadinessStatus.Rejected:
            return {
              status: DefinitionVersionStartStatus.Rejected,
              definition: cloneDefinitionMetadata(definition),
              failure: { ...readiness.failure },
            };
          case DefinitionStartReadinessStatus.IntegrityFailure:
            throw new DefinitionStartIntegrityError(selectedReference);
          default:
            return assertNever(readiness);
        }
        const instance = {
          processInstanceId,
          definition: toPublicDefinition(definition),
        };
        let record;
        // The publication lifecycle answers a thrown dispatch with a description; when that leaves the start
        // unresolved, the thrown engine failure is the only account of why, so it travels as the error's cause.
        let dispatchFailure: unknown;
        try {
          record = await this.#confirmedInstances.startDirect(
            {
              instance,
              locator: prepared.locator,
              intent: prepared.intent,
              startCommandBytes: Uint8Array.from(startCommandBytes),
            },
            withDispatchFailure({
              ready: async () => directReadiness(readiness, processInstanceId, definition, selectedReference),
              describe: this.#describe,
            }, (error) => {
              dispatchFailure = error;
            }),
          );
        } catch (error: unknown) {
          if (error instanceof ConfirmedProcessInstanceIntegrityError) {
            throw new DefinitionStartIntegrityError(selectedReference, { cause: error });
          }
          throw error;
        }
        if (record.state !== ConfirmedProcessInstanceState.Confirmed) {
          throw new DefinitionStartIntegrityError(
            selectedReference,
            dispatchFailure === undefined ? undefined : { cause: dispatchFailure },
          );
        }
        return {
          status: DefinitionVersionStartStatus.Started,
          instance: structuredClone(record.instance),
        };
      }
      case EngineDefinitionStartStatus.Rejected:
        return {
          status: DefinitionVersionStartStatus.Rejected,
          definition: cloneDefinitionMetadata(definition),
          failure: { ...prepared.failure },
        };
      case EngineDefinitionStartStatus.IntegrityFailure:
        throw new DefinitionStartIntegrityError(selectedReference);
      default:
        return assertNever(prepared);
    }
  }

  /** Dispatches safe reserved starts and describes only already-dispatched starts; one that stays open is reported. */
  async reconcileAll(options: StartRecoveryOptions): Promise<void> {
    await this.#confirmedInstances.reconcileDirect(this.directStartRecoveryHost(), options);
    await this.#confirmedInstances.reconcileDeliveries();
  }

  /** Reconciles one exact durable direct-start identity. */
  async reconcileProcessInstance(processInstanceId: string): Promise<void> {
    await this.#confirmedInstances.reconcileDirectProcessInstance(
      processInstanceId,
      this.directStartRecoveryHost(),
    );
  }

  /**
   * Supplies composition with the same artifact-validating, content-bound recovery host. The retained intent travels to
   * the engine unchanged: the engine owns the intent's protocol, makes no start ready whose intent it does not compute and
   * matches a description only against the intent its chain retains, so this module names no protocol of its own.
   */
  directStartRecoveryHost(): DirectProcessInstanceHost {
    return {
      ready: async (reservation) => {
        let initialVariables;
        try {
          initialVariables = decodeCanonicalDefinitionVersionStartCommand(
            Uint8Array.from(reservation.startCommandBytes),
          ).initialVariables;
        } catch {
          return {
            status: "integrityFailure",
            evidence: "reserved direct start has invalid retained command bytes",
          };
        }
        const reference = {
          processId: reservation.instance.definition.processId,
          version: reservation.instance.definition.version,
        };
        const definition = toDefinitionMetadata(
          reservation.instance.definition,
        );
        let retained: RetainedDefinitionArtifacts;
        try {
          retained = await readRetainedDefinitionArtifacts(this.#artifacts, definition);
        } catch (error: unknown) {
          if (!(error instanceof DefinitionArtifactIntegrityError)) throw error;
          // BPD-RETAIN-01: a known artifact fault precedes the dispatch and cannot become uncertain delivery.
          return { status: "integrityFailure", evidence: error.message };
        }
        const { bytes, sourceOverlay } = retained;
        const readiness = await this.#starter.readyDefinitionVersionStart({
          bytes,
          ...(sourceOverlay === null ? {} : { sourceOverlay }),
          sourceId: definition.source.id,
          expectedSha256: definition.source.sha256,
          semanticProfile: definition.semanticProfile,
          expectedProcessId: definition.processId,
          version: definition.version,
          processInstanceId: reservation.instance.processInstanceId,
          initialVariables,
          expectedIntent: { ...reservation.intent },
          deployment: null,
        });
        return directReadiness(readiness, reservation.instance.processInstanceId, definition, reference);
      },
      describe: this.#describe,
    };
  }

  readonly #describe: DirectProcessInstanceHost["describe"] = async (reservation) => {
    const result = await this.#starter.describeDefinitionVersionStart({
      processInstanceId: reservation.instance.processInstanceId,
      expectedIntent: { ...reservation.intent },
    });
    return { status: result.status };
  };
}

/** The engine's readiness as the start's lifecycle reads it: a start that answers for another version or instance is not this one. */
function directReadiness(
  readiness: DefinitionStartReadiness,
  processInstanceId: string,
  definition: DefinitionMetadata,
  reference: DefinitionReference,
): DirectProcessInstanceReadiness {
  if (readiness.status !== DefinitionStartReadinessStatus.Ready) {
    return { status: readiness.status, evidence: readiness.failure.evidence };
  }
  return {
    status: "ready",
    start: async (): Promise<DirectProcessInstanceDispatchResult> => {
      const result = await readiness.send();
      try {
        requireExactDefinitionBinding(result, processInstanceId, definition, reference);
      } catch (error: unknown) {
        if (error instanceof DefinitionStartIntegrityError) {
          return {
            status: "integrityFailure",
            evidence: "prepared direct start returned divergent identity",
          };
        }
        throw error;
      }
      switch (result.status) {
        case EngineDefinitionStartStatus.Started:
          return { status: "started" };
        case EngineDefinitionStartStatus.Rejected:
        case EngineDefinitionStartStatus.IntegrityFailure:
          return { status: result.status, evidence: result.failure.evidence };
        default:
          return assertNever(result);
      }
    },
  };
}

function toDefinitionMetadata(
  definition: DeployedDefinitionVersion,
): DefinitionMetadata {
  return {
    processId: definition.processId,
    version: definition.version,
    source: { ...definition.source },
    semanticProfile: definition.semanticProfile,
    startCapabilities: {
      messageStarts: definition.startCapabilities.messageStarts.map(
        ({ startEventId, channel }) => ({
          startEventId,
          channel: { ...channel },
        }),
      ),
      timerStarts: definition.startCapabilities.timerStarts.map(
        ({ startEventId, durationMs }) => ({ startEventId, durationMs }),
      ),
    },
    sourceOverlay: cloneSourceOverlayIdentity(definition.sourceOverlay),
  };
}

function requireExactDefinitionBinding(
  result: EngineDefinitionStartResult | DefinitionStartPreparationResult,
  processInstanceId: string,
  definition: DefinitionMetadata,
  reference: DefinitionReference,
): void {
  if (
    result.source.kind !== definition.source.kind ||
    result.source.id !== definition.source.id ||
    result.source.sha256 !== definition.source.sha256 ||
    result.source.byteLength !== definition.source.byteLength ||
    result.source.declaredEncoding !== definition.source.declaredEncoding ||
    result.source.decodedAs !== definition.source.decodedAs ||
    result.definition.processId !== definition.processId ||
    result.definition.semanticProfile !== definition.semanticProfile ||
    !equalSourceOverlayIdentity(result.definition.sourceOverlay, definition.sourceOverlay) ||
    (
      (
        result.status === EngineDefinitionStartStatus.Started ||
        result.status === EngineDefinitionStartStatus.Admitted
      ) &&
      result.processInstanceId !== processInstanceId
    )
  ) {
    throw new DefinitionStartIntegrityError(reference);
  }
}

function requireProcessInstanceId(processInstanceId: string): void {
  if (
    typeof processInstanceId !== "string" ||
    processInstanceId.length === 0 ||
    !processInstanceId.isWellFormed()
  ) {
    throw new TypeError(
      "processInstanceId generator must return nonempty well-formed Unicode",
    );
  }
}

function cloneReference(reference: DefinitionReference): DefinitionReference {
  return {
    processId: reference.processId,
    version: reference.version,
  };
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported definition start result: ${String(value)}`);
}

/** The host with every thrown start passed to `observe` before it propagates unchanged. */
function withDispatchFailure(
  host: DirectProcessInstanceHost,
  observe: (error: unknown) => void,
): DirectProcessInstanceHost {
  return {
    ready: async (reservation) => {
      const readiness = await host.ready(reservation);
      if (readiness.status !== "ready") return readiness;
      return {
        status: "ready",
        start: async () => {
          try {
            return await readiness.start();
          } catch (error: unknown) {
            observe(error);
            throw error;
          }
        },
      };
    },
    describe: (reservation) => host.describe(reservation),
  };
}
