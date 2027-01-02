import {
  definitionStartAddressTakenCode,
  definitionStarterValueCode,
  DefinitionStartReadinessStatus,
  DefinitionStartStatus as EngineDefinitionStartStatus,
  populationTrouble,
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
  DiagnosedFailure,
  FailureDiagnosis,
  decodeCanonicalDefinitionVersionStartCommand,
  serializeDefinitionVersionStartCommand,
} from "@bpmn-lean/platform-contracts";
import type {
  DefinitionVersionStartCommand,
  DeployedDefinitionVersion,
  EngineRefusal,
} from "@bpmn-lean/platform-contracts";

import {
  DefinitionStartFailingError,
  DefinitionStartIntegrityError,
  DefinitionStartUndecidedError,
  DefinitionArtifactIntegrityError,
  DefinitionVersionStartStatus,
  HeldStartAddress,
  KeptBackStart,
  StartKeptBackError,
} from "./contracts.js";
import type {
  ConflictingDefinitionVersionStart,
  DefinitionMetadata,
  DefinitionReference,
  DefinitionRepository,
  DefinitionVersionStartResult,
  ExactArtifactStore,
  RefusedDefinitionVersionStart,
  StartedDefinitionVersionStart,
} from "./contracts.js";
import { readRetainedDefinitionArtifacts } from "./definition-artifacts.js";
import type { RetainedDefinitionArtifacts } from "./definition-artifacts.js";
import { cloneSourceOverlayIdentity, equalSourceOverlayIdentity, cloneDefinitionMetadata, heldStartAddress } from "./definition-values.js";
import {
  ConfirmedProcessInstanceIntegrityError,
  ConfirmedProcessInstanceRefusedError,
  ConfirmedProcessInstanceState,
} from "./confirmed-process-instance-contracts.js";
import type {
  ConfirmedProcessInstanceRecord,
  DirectProcessInstanceDescription,
  DirectProcessInstanceDispatchResult,
  DirectProcessInstanceHost,
  DirectProcessInstanceReadiness,
  DirectProcessInstanceReservation,
  InstanceStarter,
} from "./confirmed-process-instance-contracts.js";
import type {
  ConfirmedProcessInstancePublicationService,
} from "./confirmed-process-instance-publication-service.js";
import type { DefinitionTimerStartService } from "./definition-timer-start-service.js";
import { isOtherPerson, lacksStartCommand, sameIntent, sameStartCommandBytes, starterMember } from "./confirmed-process-instance-values.js";
import { toPublicDefinition } from "./definition-public-values.js";
import { unlessKeptBack } from "./engine-population-words.js";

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
  readonly #timerStarts: Pick<DefinitionTimerStartService, "recordStartByHand"> | null;

  constructor(
    starter: DefinitionVersionStarter,
    artifacts: ExactArtifactStore,
    repository: DefinitionRepository,
    processInstanceId: StartedProcessInstanceId,
    confirmedInstances: ConfirmedProcessInstancePublicationService,
    timerStarts: Pick<DefinitionTimerStartService, "recordStartByHand"> | null = null,
  ) {
    this.#starter = starter;
    this.#artifacts = artifacts;
    this.#repository = repository;
    this.#processInstanceId = processInstanceId;
    this.#confirmedInstances = confirmedInstances;
    this.#timerStarts = timerStarts;
  }

  /**
   * Starts one instance for `reference`, however often it is asked. A repeat is answered from the stored start and sends
   * nothing that an earlier request may have sent, whatever became of the instance and of its Workflow since. `actorId` is who asks:
   * the start keeps it, and where it is known, a repeat by another person is a conflict.
   *
   * Where the engine has no population to ask, another request may have stored or sent the start while this one asked, and a restored
   * database may lack one that runs. So the engine is asked for the address and then the row is read, which is stored before a start is
   * sent: only when neither holds one is it told as unknown to both.
   */
  async start(
    reference: DefinitionStartReference,
    command: DefinitionVersionStartCommand,
    actorId: string | null = null,
  ): Promise<DefinitionVersionStartResult> {
    try {
      return await this.#startAsRead(reference, command, actorId);
    } catch (error: unknown) {
      if (!(error instanceof StartKeptBackError) || error.start !== KeptBackStart.Unknown) throw error;
      const processInstanceId = this.#processInstanceId(reference);
      const { status } = await this.#starter.describeDefinitionVersionStart({ processInstanceId, expectedIntent: null });
      const held = await this.#confirmedInstances.find(processInstanceId);
      if (held === null) throw status === "missing" ? new StartKeptBackError(KeptBackStart.None, error.cause) : error;
      if (lacksStartCommand(held) || !answersByItself(held, serializeDefinitionVersionStartCommand(command))) throw error;
      return await this.#startAsRead(reference, command, actorId);
    }
  }

  async #startAsRead(
    reference: DefinitionStartReference,
    command: DefinitionVersionStartCommand,
    actorId: string | null,
  ): Promise<DefinitionVersionStartResult> {
    const startCommandBytes = serializeDefinitionVersionStartCommand(command);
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
    const starter: InstanceStarter | undefined = actorId === null ? undefined : { person: actorId };
    const held = await this.#confirmedInstances.find(processInstanceId);
    if (held !== null && isAnotherPersons(held, startCommandBytes, starter)) return conflict(HeldStartAddress.OtherPerson, selectedReference);
    const uncompared = held !== null && lacksStartCommand(held);
    if (held !== null && !uncompared && answersByItself(held, startCommandBytes)) {
      return await this.#repeat(held, startCommandBytes, definition, selectedReference);
    }
    const retained = await readRetainedDefinitionArtifacts(this.#artifacts, this.#repository, definition);
    const request = () => startRequest(definition, retained, processInstanceId, decodeCanonicalDefinitionVersionStartCommand(startCommandBytes), starter);
    const prepared = await unlessKeptBack(KeptBackStart.Unknown, this.#prepare(request, held !== null, selectedReference));
    requireExactDefinitionBinding(
      prepared,
      processInstanceId,
      definition,
      selectedReference,
    );

    switch (prepared.status) {
      case EngineDefinitionStartStatus.Admitted: {
        const reservation = {
          instance: { processInstanceId, definition: toPublicDefinition(definition) },
          locator: prepared.locator,
          intent: prepared.intent,
          startCommandBytes: Uint8Array.from(startCommandBytes),
          ...starterMember(starter),
        } satisfies DirectProcessInstanceReservation;
        if (held !== null && !uncompared) return await this.#contest(held, reservation, definition, selectedReference);
        // A stored start may be sent once only, so one that cannot be sent now is not stored.
        const readiness = await unlessKeptBack(KeptBackStart.Unknown, this.#starter.readyDefinitionVersionStart({
          ...request(),
          expectedIntent: prepared.intent,
          deployment: prepared.deployment,
        }));
        if (uncompared) return await this.#repeatFound(held, reservation, readiness.status === DefinitionStartReadinessStatus.Ready, selectedReference);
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
        if (actorId !== null && definition.startCapabilities.timerStarts.length > 0) {
          await this.#timerStarts?.recordStartByHand({ reference: selectedReference, processInstanceId, actorId });
        }
        return await this.#sendOrContest(reservation, {
          ready: async () => directReadiness(readiness, processInstanceId, definition, selectedReference),
          describe: this.#describe,
        }, definition, selectedReference);
      }
      case EngineDefinitionStartStatus.Rejected:
        if (uncompared) return await this.#repeatUncompared(held);
        return {
          status: DefinitionVersionStartStatus.Rejected,
          definition: cloneDefinitionMetadata(definition),
          failure: { ...prepared.failure },
        };
      case EngineDefinitionStartStatus.IntegrityFailure:
        // The engine tells a version that it compiles to no program any more so, too; the instance of the found start runs all the same.
        if (uncompared) return await this.#repeatUncompared(held);
        throw new DefinitionStartIntegrityError(selectedReference);
      default:
        return assertNever(prepared);
    }
  }

  /**
   * A start that itself gives a value to the variable of its starter is refused with the name of whoever asks. One that was accepted before
   * the name went along is prepared as it was accepted, where a stored row or the engine may hold it.
   */
  async #prepare(request: () => DefinitionVersionStartRequest, isHeld: boolean, reference: DefinitionReference): Promise<DefinitionStartPreparationResult> {
    const named = await this.#starter.prepareDefinitionVersion(request());
    if (named.status !== EngineDefinitionStartStatus.Rejected || named.failure.code !== definitionStarterValueCode) return named;
    const unnamed = await this.#starter.prepareDefinitionVersion({ ...request(), starter: null });
    if (isHeld || unnamed.status !== EngineDefinitionStartStatus.Admitted) return unnamed;
    const { status } = await this.#starter.describeDefinitionVersionStart({ processInstanceId: unnamed.processInstanceId, expectedIntent: unnamed.intent });
    if (status === "unavailable") throw new DefinitionStartUndecidedError(reference);
    return status === "missing" || status === "divergent" ? named : unnamed;
  }

  /**
   * `own` as the engine accepted it before the name of its starter went along; `null` where that is the same start. Where it is another,
   * the intent of `own` names that person as who asked, so that they began an instance with this intent.
   */
  async #withoutStarter(own: DirectProcessInstanceReservation): Promise<DirectProcessInstanceReservation | null> {
    if (own.starter === undefined || own.starter.person === null) return null;
    const definition = toDefinitionMetadata(own.instance.definition);
    const retained = await readRetainedDefinitionArtifacts(this.#artifacts, this.#repository, definition);
    const command = decodeCanonicalDefinitionVersionStartCommand(Uint8Array.from(own.startCommandBytes));
    const prepared = await unlessKeptBack(KeptBackStart.Unknown,
      this.#starter.prepareDefinitionVersion(startRequest(definition, retained, own.instance.processInstanceId, command, undefined)));
    return prepared.status !== EngineDefinitionStartStatus.Admitted || sameIntent(prepared.intent, own.intent) ? null : { ...own, intent: prepared.intent };
  }

  /** Answers from a stored start that is `confirmed`, or that is this one and still open. */
  async #repeat(
    held: ConfirmedProcessInstanceRecord,
    startCommandBytes: Uint8Array,
    definition: DefinitionMetadata,
    reference: DefinitionReference,
  ): Promise<DefinitionVersionStartResult> {
    const { instance, locator, intent } = held;
    if (instance.definition.processId !== reference.processId || instance.definition.version !== reference.version) {
      throw new DefinitionStartIntegrityError(reference);
    }
    if (intent === null || held.startCommandBytes === null) return await this.#repeatUncompared(held);
    if (!sameStartCommandBytes(held.startCommandBytes, startCommandBytes)) return conflict(HeldStartAddress.OtherStart, reference);
    return await this.#sendOrContest(
      { instance, locator, intent, startCommandBytes: held.startCommandBytes, ...starterMember(held.starter) },
      this.directStartRecoveryHost(),
      definition,
      reference,
    );
  }

  /**
   * Answers from a start that the platform found in the engine, of which it knows the intent and not the values. The intent of `own`
   * can be compared with it only while the engine compiles the version to the program it is registered with, which `comparable` tells.
   * An equal one brings the command that the row lacks.
   */
  async #repeatFound(
    held: ConfirmedProcessInstanceRecord,
    own: DirectProcessInstanceReservation,
    comparable: boolean,
    reference: DefinitionReference,
  ): Promise<DefinitionVersionStartResult> {
    const unnamed = await this.#withoutStarter(own);
    if (sameIntent(held.intent, own.intent)) return startedBefore(await this.#confirmedInstances.takeOver(held, own, unnamed !== null) ?? held, true);
    if (unnamed !== null && sameIntent(held.intent, unnamed.intent)) return startedBefore(await this.#confirmedInstances.takeOver(held, unnamed) ?? held, true);
    return comparable ? conflict(HeldStartAddress.OtherStart, reference) : await this.#repeatUncompared(held);
  }

  async #repeatUncompared(held: ConfirmedProcessInstanceRecord): Promise<StartedDefinitionVersionStart> {
    await this.#confirmedInstances.reconcileDelivery(held.instance.processInstanceId);
    return startedBefore(held, false);
  }

  async #sendOrContest(
    reservation: DirectProcessInstanceReservation,
    host: DirectProcessInstanceHost,
    definition: DefinitionMetadata,
    reference: DefinitionReference,
  ): Promise<DefinitionVersionStartResult> {
    try {
      return await this.#send(reservation, host, reference);
    } catch (error: unknown) {
      if (error instanceof ConfirmedProcessInstanceRefusedError) return refused(definition, error.refusal);
      if (!(error instanceof DefinitionStartIntegrityError)) throw error;
      // The address turned out to be another start's, or another request stored a start of this identity after this one looked.
      const stored = await this.#confirmedInstances.find(reservation.instance.processInstanceId);
      if (
        stored === null ||
        (stored.state !== ConfirmedProcessInstanceState.AddressTaken && sameStartCommandBytes(stored.startCommandBytes, reservation.startCommandBytes))
      ) {
        if (stored !== null && isOtherPerson(stored.starter, reservation.starter)) return conflict(HeldStartAddress.OtherPerson, reference);
        throw error;
      }
      return await this.#contest(stored, reservation, definition, reference);
    }
  }

  /**
   * Decides between the stored start `held` and `own` by what the engine holds at their address, and sends nothing. Only a chain that
   * retained the intent of `own` proves the address to be its, whatever a request stored there since: after a restored database lost
   * a start, a wrong repeat of it may stand in its row. An address once seen with another start is never sent to again, because the
   * engine forgets an ended instance and would begin a second one.
   */
  async #contest(
    held: ConfirmedProcessInstanceRecord,
    own: DirectProcessInstanceReservation,
    definition: DefinitionMetadata,
    reference: DefinitionReference,
  ): Promise<DefinitionVersionStartResult> {
    if (isAnotherPersons(held, own.startCommandBytes, own.starter)) return conflict(HeldStartAddress.OtherPerson, reference);
    if (lacksStartCommand(held)) return await this.#repeatFound(held, own, true, reference);
    if (held.state === ConfirmedProcessInstanceState.Confirmed) return await this.#repeat(held, own.startCommandBytes, definition, reference);
    const isOwn = sameStartCommandBytes(held.startCommandBytes, own.startCommandBytes);
    const otherStart = isOpen(held) && isOtherPerson(held.starter, own.starter) ? HeldStartAddress.OtherPerson : HeldStartAddress.OtherStart;
    const found = await this.#describe(own);
    switch (found.status) {
      case "matching": {
        const taken = await this.#confirmedInstances.takeOver(held, own, await this.#withoutStarter(own) !== null);
        if (taken !== null) return isOtherPerson(taken.starter, own.starter) ? conflict(HeldStartAddress.OtherPerson, reference) : startedBefore(taken, true);
        const moved = await this.#confirmedInstances.find(own.instance.processInstanceId);
        if (moved === null) throw new DefinitionStartIntegrityError(reference);
        return await this.#contest(moved, own, definition, reference);
      }
      case "divergent": {
        const unnamed = await this.#withoutStarter(own);
        if (unnamed !== null) return await this.#contest(held, unnamed, definition, reference);
        if (isOwn && held.state === ConfirmedProcessInstanceState.IntegrityFailure) await this.#confirmedInstances.endAsAddressTaken(held);
        if (await this.#isRefused(held, isOwn)) return conflict(HeldStartAddress.Refused, reference);
        const holder = heldStartAddress(found.held, definition);
        return conflict(holder === HeldStartAddress.OtherStart ? otherStart : holder, reference);
      }
      case "missing":
        if (held.state === ConfirmedProcessInstanceState.AddressTaken) return conflict(HeldStartAddress.Gone, reference);
        if (!isOwn) return conflict(await this.#isRefused(held, isOwn) ? HeldStartAddress.Refused : otherStart, reference);
        // Its row ended as a start that nothing came of, and the engine keeps the verdict no longer.
        if (held.state === ConfirmedProcessInstanceState.IntegrityFailure) return refused(definition, null);
        throw new DefinitionStartIntegrityError(reference);
      case "failing":
        throw new DefinitionStartFailingError(reference);
      case "pending":
      case "unavailable":
        this.#confirmedInstances.reportUndecided(own.instance.processInstanceId);
        throw new DefinitionStartUndecidedError(reference);
      case "notCommitted":
        return refused(definition, found.refusal ?? null);
      default:
        return assertNever(found.status);
    }
  }

  /** Whether the engine refused the stored start of another request, as a repeat of it would be told. */
  async #isRefused({ state, instance, locator, intent, startCommandBytes }: ConfirmedProcessInstanceRecord, isOwn: boolean): Promise<boolean> {
    if (isOwn || state !== ConfirmedProcessInstanceState.IntegrityFailure || intent === null || startCommandBytes === null) return false;
    const { status } = await this.#describe({ instance, locator, intent, startCommandBytes });
    return status === "notCommitted" || status === "missing";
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
    let unready: unknown;
    let failing = false;
    try {
      record = await this.#confirmedInstances.startDirect(reservation, observedDispatch(host, {
        unready: (error) => { unready = error; },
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
      if (record.state === ConfirmedProcessInstanceState.Reserved && isKeptBack(unready)) throw new StartKeptBackError(KeptBackStart.Unsent, unready);
      const options = dispatchFailure === undefined ? undefined : { cause: dispatchFailure };
      if (failing) throw new DefinitionStartFailingError(reference, options);
      // Why a start could not be sent, or got no answer, was told where it happened.
      if (record.state !== ConfirmedProcessInstanceState.Reserved && dispatchFailure === undefined) {
        this.#confirmedInstances.reportUndecided(record.instance.processInstanceId);
      }
      throw new DefinitionStartUndecidedError(reference, options);
    }
    return {
      status: DefinitionVersionStartStatus.Started,
      created,
      contentCompared: true,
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

  /** Sends one stored start that nobody has sent yet, and leaves any other alone. */
  async sendReserved(processInstanceId: string): Promise<void> {
    await this.#confirmedInstances.sendReserved(processInstanceId, this.directStartRecoveryHost());
  }

  /**
   * Supplies composition with the same artifact-validating, content-bound recovery host. The retained intent travels to
   * the engine unchanged: the engine owns the intent's protocol, makes no start ready whose intent it does not compute and
   * matches a description only against the intent its chain retains, so this module names no protocol of its own.
   */
  directStartRecoveryHost(): DirectProcessInstanceHost {
    return {
      ready: async (reservation) => {
        let command: DefinitionVersionStartCommand;
        try {
          command = decodeCanonicalDefinitionVersionStartCommand(
            Uint8Array.from(reservation.startCommandBytes),
          );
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
          retained = await readRetainedDefinitionArtifacts(this.#artifacts, this.#repository, definition);
        } catch (error: unknown) {
          if (!(error instanceof DefinitionArtifactIntegrityError)) throw error;
          // BPD-RETAIN-01: a known artifact fault precedes the dispatch and cannot become uncertain delivery.
          return { status: "integrityFailure", evidence: error.evidence };
        }
        const readiness = await this.#starter.readyDefinitionVersionStart({
          ...startRequest(definition, retained, reservation.instance.processInstanceId, command, reservation.starter),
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
    return result;
  };
}

/** What the engine needs to begin `definition`; the person who `starter` names goes along for a model that asks who started it. */
function startRequest(
  definition: DefinitionMetadata,
  { bytes, sourceOverlay, resources }: RetainedDefinitionArtifacts,
  processInstanceId: string,
  command: DefinitionVersionStartCommand,
  starter: InstanceStarter | undefined,
): DefinitionVersionStartRequest {
  return {
    bytes: Uint8Array.from(bytes),
    sourceId: definition.source.id,
    expectedSha256: definition.source.sha256,
    semanticProfile: definition.semanticProfile,
    expectedProcessId: definition.processId,
    version: definition.version,
    processInstanceId,
    ...namedTimerStart(definition),
    ...command,
    ...(sourceOverlay === null ? {} : { sourceOverlay }),
    resources,
    ...(starter === undefined || starter.person === null ? {} : { starter: starter.person }),
  };
}

/** The Timer start of a version that only a timer starts by itself; the engine begins a start by hand there only where it is named. */
function namedTimerStart({ startCapabilities: { timerStarts: [timerStart] } }: DefinitionMetadata): Pick<DefinitionVersionStartRequest, "startEventId"> {
  return timerStart === undefined ? {} : { startEventId: timerStart.startEventId };
}

/** Whether the stored start answers for its address: a confirmed one for every start there, an open one for itself. */
function answersByItself(held: ConfirmedProcessInstanceRecord, startCommandBytes: Uint8Array): boolean {
  switch (held.state) {
    case ConfirmedProcessInstanceState.Confirmed:
    case ConfirmedProcessInstanceState.Deleted:
      return true;
    case ConfirmedProcessInstanceState.Reserved:
    case ConfirmedProcessInstanceState.Starting:
    case ConfirmedProcessInstanceState.Indeterminate:
      return sameStartCommandBytes(held.startCommandBytes, startCommandBytes);
    case ConfirmedProcessInstanceState.IntegrityFailure:
    case ConfirmedProcessInstanceState.AddressTaken:
      return false;
    default:
      return assertNever(held.state);
  }
}

function isOpen({ state }: ConfirmedProcessInstanceRecord): boolean {
  return state === ConfirmedProcessInstanceState.Reserved || state === ConfirmedProcessInstanceState.Starting || state === ConfirmedProcessInstanceState.Indeterminate;
}

/** Whether `held` answers for its address and is known to be of another person than `starter`, who is told that before any difference in the details. */
function isAnotherPersons(held: ConfirmedProcessInstanceRecord, startCommandBytes: Uint8Array, starter: InstanceStarter | undefined): boolean {
  return answersByItself(held, startCommandBytes) && isOtherPerson(held.starter, starter);
}

function startedBefore({ instance }: ConfirmedProcessInstanceRecord, contentCompared: boolean): StartedDefinitionVersionStart {
  return { status: DefinitionVersionStartStatus.Started, created: false, contentCompared, instance: structuredClone(instance) };
}

function refused(definition: DefinitionMetadata, refusal: EngineRefusal | null): RefusedDefinitionVersionStart {
  return { status: DefinitionVersionStartStatus.Refused, definition: cloneDefinitionMetadata(definition), refusal };
}

function conflict(held: HeldStartAddress, reference: DefinitionReference): ConflictingDefinitionVersionStart {
  return { status: DefinitionVersionStartStatus.Conflict, held, reference };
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
          return { status: "started", ...(result.found === undefined ? {} : { found: result.found }), ...(result.provesStarter === undefined ? {} : { provesStarter: result.provesStarter }) };
        case EngineDefinitionStartStatus.Rejected:
        case EngineDefinitionStartStatus.IntegrityFailure:
          return result.failure.code === definitionStartAddressTakenCode
            ? { status: "addressTaken" }
            : { status: result.status, evidence: result.failure.evidence, ...(result.refusal === undefined ? {} : { refusal: result.refusal }) };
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

/** Whether only an operator ends what kept a stored start from being sent, unlike a reading that failed for the moment. */
function isKeptBack(unready: unknown): boolean {
  return populationTrouble(unready) !== null || (unready instanceof DiagnosedFailure && unready.diagnosis === FailureDiagnosis.EngineStartUndecided);
}

/** The host telling when it sends the start, and with which failure that or the preparation ended, which still propagates unchanged. */
function observedDispatch(
  host: DirectProcessInstanceHost,
  observe: Readonly<{
    unready: (error: unknown) => void;
    sending: () => void;
    failed: (error: unknown) => void;
    described: (description: DirectProcessInstanceDescription) => void;
  }>,
): DirectProcessInstanceHost {
  return {
    ready: async (reservation) => {
      const readiness = await host.ready(reservation).catch((error: unknown): never => {
        observe.unready(error);
        throw error;
      });
      if (readiness.status === "undecided") observe.unready(new DiagnosedFailure(FailureDiagnosis.EngineStartUndecided));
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
