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
  DefinitionStartFailingError,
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
  StartedDefinitionVersionStart,
} from "./contracts.js";
import { readRetainedDefinitionArtifacts } from "./definition-artifacts.js";
import type { RetainedDefinitionArtifacts } from "./definition-artifacts.js";
import { cloneSourceOverlayIdentity, equalSourceOverlayIdentity, cloneDefinitionMetadata } from "./definition-values.js";
import {
  ConfirmedProcessInstanceIntegrityError,
  ConfirmedProcessInstanceState,
} from "./confirmed-process-instance-contracts.js";
import type {
  ConfirmedProcessInstanceRecord,
  DirectProcessInstanceDescription,
  DirectProcessInstanceDispatchResult,
  DirectProcessInstanceHost,
  DirectProcessInstanceReadiness,
  DirectProcessInstanceReservation,
} from "./confirmed-process-instance-contracts.js";
import type {
  ConfirmedProcessInstancePublicationService,
} from "./confirmed-process-instance-publication-service.js";
import { sameStartCommandBytes } from "./confirmed-process-instance-values.js";
import { toPublicDefinition } from "./definition-public-values.js";

/** One start of one definition version, under the identity its caller chose. */
export type DefinitionStartReference = DefinitionReference & Readonly<{ startId: string }>;

/** Names the instance of a start: the same one for every repeat, and another for every other start. */
export type StartedProcessInstanceId = (reference: DefinitionStartReference) => string;

/** Starts one exact stored definition version through the narrowed engine boundary. */
export class DefinitionStartService {
  readonly #starter: DefinitionVersionStarter;
  readonly #artifacts: ExactArtifactStore;
  readonly #repository: DefinitionRepository;
  readonly #processInstanceId: StartedProcessInstanceId;
  readonly #confirmedInstances: ConfirmedProcessInstancePublicationService;

  constructor(
    starter: DefinitionVersionStarter,
    artifacts: ExactArtifactStore,
    repository: DefinitionRepository,
    processInstanceId: StartedProcessInstanceId,
    confirmedInstances: ConfirmedProcessInstancePublicationService,
  ) {
    this.#starter = starter;
    this.#artifacts = artifacts;
    this.#repository = repository;
    this.#processInstanceId = processInstanceId;
    this.#confirmedInstances = confirmedInstances;
  }

  /**
   * Starts one instance for `reference`, however often it is asked. A repeat is answered from the stored start and sends
   * nothing that an earlier request may have sent, whatever became of the instance and of its Workflow since.
   */
  async start(
    reference: DefinitionStartReference,
    command: DefinitionVersionStartCommand,
  ): Promise<DefinitionVersionStartResult> {
    const startCommandBytes = serializeDefinitionVersionStartCommand(command);
    const capturedCommand = decodeCanonicalDefinitionVersionStartCommand(
      startCommandBytes,
    );
    const selectedReference = cloneReference(reference);
    const processInstanceId = this.#processInstanceId({ ...selectedReference, startId: reference.startId });
    requireProcessInstanceId(processInstanceId);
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
    const held = await this.#confirmedInstances.find(processInstanceId);
    if (held !== null) return await this.#repeat(held, startCommandBytes, selectedReference);
    const { bytes, sourceOverlay } = await readRetainedDefinitionArtifacts(this.#artifacts, definition);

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
        try {
          return await this.#send({
            instance,
            locator: prepared.locator,
            intent: prepared.intent,
            startCommandBytes: Uint8Array.from(startCommandBytes),
          }, {
            ready: async () => directReadiness(readiness, processInstanceId, definition, selectedReference),
            describe: this.#describe,
          }, selectedReference);
        } catch (error: unknown) {
          if (!(error instanceof DefinitionStartIntegrityError)) throw error;
          // Another request may have stored a start of this identity after this one looked.
          const stored = await this.#confirmedInstances.find(processInstanceId);
          if (stored === null || sameStartCommandBytes(stored.startCommandBytes, startCommandBytes)) throw error;
          return { status: DefinitionVersionStartStatus.Conflict, reference: selectedReference };
        }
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

  async #repeat(
    held: ConfirmedProcessInstanceRecord,
    startCommandBytes: Uint8Array,
    reference: DefinitionReference,
  ): Promise<DefinitionVersionStartResult> {
    const { instance, locator, intent } = held;
    if (
      intent === null || held.startCommandBytes === null ||
      instance.definition.processId !== reference.processId || instance.definition.version !== reference.version
    ) {
      throw new DefinitionStartIntegrityError(reference);
    }
    if (!sameStartCommandBytes(held.startCommandBytes, startCommandBytes)) {
      return { status: DefinitionVersionStartStatus.Conflict, reference };
    }
    return await this.#send(
      { instance, locator, intent, startCommandBytes: held.startCommandBytes },
      this.directStartRecoveryHost(),
      reference,
    );
  }

  /** Brings a start to its confirmation through its stored row; one that stays undecided throws. */
  async #send(
    reservation: DirectProcessInstanceReservation,
    host: DirectProcessInstanceHost,
    reference: DefinitionReference,
  ): Promise<StartedDefinitionVersionStart> {
    let record;
    let created = false;
    // The publication lifecycle answers a thrown dispatch with a description; when that leaves the start
    // unresolved, the thrown engine failure is the only account of why, so it travels as the error's cause.
    let dispatchFailure: unknown;
    let failing = false;
    try {
      record = await this.#confirmedInstances.startDirect(reservation, observedDispatch(host, {
        sending: () => { created = true; },
        failed: (error) => { dispatchFailure = error; },
        described: ({ status }) => { failing = status === "failing"; },
      }));
    } catch (error: unknown) {
      if (error instanceof ConfirmedProcessInstanceIntegrityError) {
        throw new DefinitionStartIntegrityError(reference, { cause: error });
      }
      throw error;
    }
    if (record.state !== ConfirmedProcessInstanceState.Confirmed) {
      const options = dispatchFailure === undefined ? undefined : { cause: dispatchFailure };
      throw failing ? new DefinitionStartFailingError(reference, options) : new DefinitionStartIntegrityError(reference, options);
    }
    return {
      status: DefinitionVersionStartStatus.Started,
      created,
      instance: structuredClone(record.instance),
    };
  }

  /** Dispatches safe reserved starts and describes only already-dispatched starts; one that stays open is reported. */
  async reconcileAll(options: StartRecoveryOptions): Promise<void> {
    await this.#confirmedInstances.reconcileAll(this.directStartRecoveryHost(), options);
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
      "a start's processInstanceId must be nonempty well-formed Unicode",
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

/** The host telling when it sends the start, and with which failure that ended, which still propagates unchanged. */
function observedDispatch(
  host: DirectProcessInstanceHost,
  observe: Readonly<{
    sending: () => void;
    failed: (error: unknown) => void;
    described: (description: DirectProcessInstanceDescription) => void;
  }>,
): DirectProcessInstanceHost {
  return {
    ready: async (reservation) => {
      const readiness = await host.ready(reservation);
      if (readiness.status !== "ready") return readiness;
      return {
        status: "ready",
        start: async () => {
          observe.sending();
          try {
            return await readiness.start();
          } catch (error: unknown) {
            observe.failed(error);
            throw error;
          }
        },
      };
    },
    describe: async (reservation) => {
      const description = await host.describe(reservation);
      observe.described(description);
      return description;
    },
  };
}
