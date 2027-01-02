import { readRetainedDefinitionArtifacts } from "./definition-artifacts.js";
import { guardedFailureReport, recoverAtStart } from "@bpmn-lean/platform-recovery-runtime";
import type { FailureReport, StartRecoveryOptions } from "@bpmn-lean/platform-recovery-runtime";
import { DiagnosedFailure, FailureDiagnosis, sameMessageStart } from "@bpmn-lean/platform-contracts";
import type {
  MessageStartPublication,
  PutMessageStartPublicationRequest,
} from "@bpmn-lean/platform-contracts";
import { definitionProgramChangedCode, definitionUnregisteredCode } from "@bpmn-lean/platform-engine-gateway";

import { isStarterLost } from "./confirmed-process-instance-values.js";
import { HeldStartAddress, KeptBackStart, StartKeptBackError } from "./contracts.js";
import type {
  DefinitionMessageStartCapability,
  DefinitionMetadata,
} from "./contracts.js";
import { cloneDefinitionMetadata, heldStartAddress } from "./definition-values.js";
import { unlessKeptBack } from "./engine-population-words.js";
import {
  MessageStartPublicationConflictError,
  MessageStartPublicationDeliveryUnavailableError,
  MessageStartPublicationIntegrityError,
  MessageStartPublicationNotFoundError,
  MessageStartPublicationRefusedError,
  MessageStartPublicationState,
  MessageStartPublicationProgramChangedError,
  MessageStartPublicationUnderWayError,
  MessageStartPublicationUnregisteredError,
  MessageStartPublicationValidationError,
} from "./message-start-publication-contracts.js";
import type {
  MessageStartPublicationDescriptionResult,
  MessageStartPublicationHostRequest,
  MessageStartPublicationIntent,
  MessageStartPublicationReadiness,
  MessageStartPublicationRecord,
  MessageStartPublicationServiceDependencies,
  NewMessageStartPublicationRecord,
  PutMessageStartPublicationResult,
} from "./message-start-publication-contracts.js";
import {
  cloneMessageStart,
  clonePutMessageStartPublicationRequest,
  projectMessageStartPublication,
  refusedMessageStartPublication,
  requirePublicationId,
} from "./message-start-publication-values.js";
import { toPublicDefinition } from "./definition-public-values.js";
import {
  messageStartPublicationHostRequest,
} from "./message-start-publication-host-request.js";
import {
  isOnlyUndecidedSince,
  messageStartDefinitionFault,
  messageStartPrivateIdentity,
  messageStartRowFault,
} from "./message-start-publication-row.js";
import type { MessageStartRowFault } from "./message-start-publication-row.js";

/** A request with the name of whoever sends it, which decides nothing but whose the publication is. */
type AskedStart = PutMessageStartPublicationRequest & Readonly<{ startedBy?: string }>;

type PreparedStart = Readonly<{
  request: MessageStartPublicationHostRequest;
  intent: MessageStartPublicationIntent;
}>;

type ReadyStart = Extract<MessageStartPublicationReadiness, Readonly<{ status: "ready" }>>;

/** What the request that reserves a publication has just read, so that its dispatch does not read it again. */
type FreshReading = Readonly<{
  definition: DefinitionMetadata;
  intent: MessageStartPublicationIntent;
  readiness: ReadyStart;
}>;

/** Coordinates exact-target durable Message Start publication and recovery. */
export class MessageStartPublicationService {
  readonly #dependencies: MessageStartPublicationServiceDependencies;
  readonly #reportFailure: FailureReport;
  /** How many requests of each publication this process has under way, those included whose caller got no answer in time. No other server knows of them. */
  readonly #underWay = new Map<string, number>();

  constructor(dependencies: MessageStartPublicationServiceDependencies) {
    this.#dependencies = dependencies;
    this.#reportFailure = guardedFailureReport(dependencies.reportFailure);
  }

  /** `actorId` is who asks: the publication keeps it, and where it is known, a repeat by another person is a conflict. */
  async put(
    publicationId: string,
    input: PutMessageStartPublicationRequest,
    actorId: string | null = null,
  ): Promise<PutMessageStartPublicationResult> {
    requirePublicationId(publicationId);
    const request = { ...clonePutMessageStartPublicationRequest(input), ...(actorId === null ? {} : { startedBy: actorId }) };
    this.#underWay.set(publicationId, (this.#underWay.get(publicationId) ?? 0) + 1);
    try {
      return await this.#put(publicationId, request);
    } finally {
      const others = this.#underWay.get(publicationId)! - 1;
      if (others === 0) this.#underWay.delete(publicationId);
      else this.#underWay.set(publicationId, others);
    }
  }

  /**
   * The stored publication; that of a deleted instance throws, whether it is still stored or not. The note of the instance is read after it, because
   * the note is there before the publication goes: without both, a repeat would be a first request.
   */
  async #stored(publicationId: string): Promise<MessageStartPublicationRecord | null> {
    const record = await this.#dependencies.publications.get(publicationId);
    await this.#dependencies.confirmedInstances.find(messageStartPrivateIdentity(publicationId, this.#dependencies.identities).processInstanceId);
    return record;
  }

  async #put(publicationId: string, request: AskedStart): Promise<PutMessageStartPublicationResult> {
    const previous = await this.#stored(publicationId);
    if (previous !== null) {
      return { created: false, publication: await this.#answer(previous, request) };
    }
    let fresh;
    try {
      fresh = await this.#readyNew(publicationId, request);
    } catch (error: unknown) {
      if (!(error instanceof StartKeptBackError)) throw error;
      // As for a direct start: first the engine, then the row, which is stored before a start is sent.
      const { workflowId } = messageStartPrivateIdentity(publicationId, this.#dependencies.identities);
      const { status } = await this.#dependencies.host.describe({ workflowId, expectedIntent: null });
      const held = await this.#dependencies.publications.get(publicationId);
      if (held !== null) return { created: false, publication: await this.#answer(held, request) };
      throw status === "missing" ? new StartKeptBackError(KeptBackStart.None, error.cause) : error;
    }
    const { start, readiness } = fresh;
    const { definition, intent } = start;
    if (readiness.status !== "ready") throw unreadyPublication(readiness);
    const reservation = await this.#dependencies.publications.reserve(structuredClone(start));
    return {
      created: reservation.inserted,
      publication: await this.#answer(reservation.record, request, { definition, intent, readiness }),
    };
  }

  /** The start `request` asks for and whether it can be sent now. A stored publication may be dispatched once only, so one the engine would refuse for now is not stored. */
  async #readyNew(publicationId: string, request: AskedStart) {
    const { start, request: prepared } = await this.#prepareNew(publicationId, request);
    const asked = this.#dependencies.host.ready({ ...prepared, expectedIntent: { ...start.intent } });
    return { start, readiness: await unlessKeptBack(KeptBackStart.Unknown, asked) };
  }

  /** Prepares the start `request` asks for, throwing the engine's refusal. */
  async #prepareNew(publicationId: string, request: AskedStart):
    Promise<Readonly<{ start: NewMessageStartPublicationRecord; request: MessageStartPublicationHostRequest }>> {
    const definition = await this.#loadDefinition(request);
    const messageStart = this.#requireSelectedMessageStart(definition, request);
    const identity = messageStartPrivateIdentity(publicationId, this.#dependencies.identities);
    const { businessKey, startedBy } = request;
    const target = { definition, messageStart, identity, ...(businessKey === undefined ? {} : { businessKey }), ...(startedBy === undefined ? {} : { startedBy }) };
    const prepared = await unlessKeptBack(KeptBackStart.Unknown, this.#prepare(target));
    if ("refused" in prepared) {
      throw prepared.refused === "rejected"
        ? new MessageStartPublicationValidationError(prepared.evidence)
        : new MessageStartPublicationIntegrityError(prepared.evidence);
    }
    return { start: { publicationId, ...target, intent: prepared.intent }, request: prepared.request };
  }

  /**
   * The publication as far as it can be told now; one whose address another start holds is none. Throws where nothing is
   * stored and a request for it had not ended as the look began, or has not now: it asks the engine before it stores the publication.
   */
  async get(publicationId: string): Promise<MessageStartPublication | null> {
    requirePublicationId(publicationId);
    const wasUnderWay = this.#underWay.has(publicationId);
    const record = await this.#stored(publicationId);
    if (record === null && (wasUnderWay || this.#underWay.has(publicationId))) throw new MessageStartPublicationUnderWayError();
    if (record === null || record.state === MessageStartPublicationState.AddressTaken) return null;
    try {
      return projectMessageStartPublication(await this.#settle(record));
    } catch (error: unknown) {
      if (error instanceof MessageStartPublicationConflictError) return null;
      if (error instanceof MessageStartPublicationRefusedError) return refusedMessageStartPublication(error);
      throw error;
    }
  }

  /**
   * Recovers every open publication of a local platform once, at its start, within a bounded wait. A row that cannot be
   * recovered is reported and stays as it is stored, and the platform starts.
   */
  async reconcileAll(options: StartRecoveryOptions): Promise<void> {
    await recoverAtStart(
      await this.#dependencies.publications.listForReconciliation(options.reportFailure),
      async (publicationId) => {
        try {
          await this.reconcilePublication(publicationId);
        } catch (error: unknown) {
          this.#dependencies.unsent?.add(publicationId);
          throw error;
        }
      },
      options,
    );
  }

  /** Re-reads one exact publication identity before performing any host work; a start that still cannot be sent throws. */
  async reconcilePublication(publicationId: string): Promise<void> {
    requirePublicationId(publicationId);
    const current = await this.#dependencies.publications.get(publicationId);
    if (
      current !== null &&
      current.state !== MessageStartPublicationState.AddressTaken &&
      !(
        current.state === MessageStartPublicationState.Accepted &&
        await this.#dependencies.confirmedInstances.isConfirmed(current.identity.processInstanceId)
      )
    ) {
      try {
        await this.#settle(current);
      } catch (error: unknown) {
        throw error instanceof StartKeptBackError ? error.cause : error;
      }
    }
  }

  /** As `sendReserved` of a direct start: sends the publication if nobody has yet, and leaves a row alone that another request moved. */
  async sendReserved(publicationId: string): Promise<void> {
    const held = await this.#dependencies.publications.get(publicationId);
    if (held?.state !== MessageStartPublicationState.Reserved) return;
    try {
      await this.#advance(held, null);
    } catch (error: unknown) {
      throw error instanceof StartKeptBackError ? error.cause : error;
    }
  }

  async #answer(
    record: MessageStartPublicationRecord,
    request: AskedStart,
    fresh: FreshReading | null = null,
  ): Promise<MessageStartPublication> {
    try {
      return await this.#settledAnswer(record, request, fresh);
    } catch (error: unknown) {
      if (error instanceof MessageStartPublicationRefusedError) return refusedMessageStartPublication(error);
      throw error;
    }
  }

  async #settledAnswer(
    record: MessageStartPublicationRecord,
    request: AskedStart,
    fresh: FreshReading | null,
  ): Promise<MessageStartPublication> {
    if (record.state === MessageStartPublicationState.IntegrityFailure || record.state === MessageStartPublicationState.AddressTaken) {
      return await this.#contest(record, request);
    }
    // A row that contradicts itself says nothing about the request it once answered, so that is no conflict.
    const corrupt = messageStartRowFault(record, this.#dependencies.identities);
    if (corrupt?.proven === true) {
      await this.#invalidate(record, corrupt.evidence);
      return await this.#answer(await this.#requireCurrent(record.publicationId), request, fresh);
    }
    if (!asksFor(record, request)) return await this.#contest(record, request);
    if (isAnotherPersons(record, request)) throw new MessageStartPublicationConflictError(HeldStartAddress.OtherPerson);
    let settled: MessageStartPublicationRecord;
    try {
      settled = await this.#settle(record, fresh);
    } catch (error: unknown) {
      if (!(error instanceof MessageStartPublicationConflictError) || request.startedBy === undefined) throw error;
      // The address turned out to be another start's, which may be this one without the name.
      const current = await this.#requireCurrent(record.publicationId);
      if (current.state !== MessageStartPublicationState.AddressTaken) throw error;
      return await this.#contest(current, request);
    }
    // The start that the engine holds may have taken the place of this one meanwhile.
    if (!asksFor(settled, request) || isAnotherPersons(settled, request)) throw new MessageStartPublicationConflictError(otherStart(settled, request));
    return projectMessageStartPublication(settled);
  }

  /**
   * Decides between the stored publication `held` and `request` by what the engine holds at their address, and sends nothing. Only a
   * chain that retained the intent of `request` proves the address to be its, whatever was published there since: after a restored
   * database lost a publication, a wrong repeat of it may stand in its row. An address once seen with another start is never sent to
   * again, because the engine forgets an ended instance and would begin a second one. A start that the engine accepted before the name
   * of its starter went along has the intent without it, which is asked for next, as `unnamed`.
   */
  async #contest(held: MessageStartPublicationRecord, request: AskedStart, unnamed: NewMessageStartPublicationRecord | null = null): Promise<MessageStartPublication> {
    if (held.state === MessageStartPublicationState.Accepted) throw new MessageStartPublicationConflictError(otherStart(held, request));
    const start = unnamed ?? (await this.#prepareNew(held.publicationId, request)).start;
    const isOwn = asksFor(held, request);
    const found = await this.#describe(start);
    switch (found.status) {
      case "matching": {
        // Whoever asks proves only that the engine holds this very start, and that it was theirs only where it holds their name.
        const { startedBy: asking, ...same } = start;
        const isTheirs = await this.#withoutStarter(start, request) !== null;
        const startedBy = isTheirs ? asking : sameIntent(held.intent, start.intent) ? held.startedBy : undefined;
        const accepted = await this.#dependencies.publications.takeOver(held, { ...same, ...(startedBy === undefined ? {} : { startedBy }) });
        if (accepted === null) return await this.#answer(await this.#requireCurrent(held.publicationId), request);
        await this.#publishAccepted(accepted);
        if (isAnotherPersons(accepted, request)) throw new MessageStartPublicationConflictError(HeldStartAddress.OtherPerson);
        return projectMessageStartPublication(accepted);
      }
      case "divergent": {
        const accepted = unnamed === null ? await this.#withoutStarter(start, request) : null;
        if (accepted !== null) return await this.#contest(held, request, accepted);
        if (isOwn && held.state === MessageStartPublicationState.IntegrityFailure) await this.#move(held, MessageStartPublicationState.AddressTaken);
        if (await this.#isRefused(held, isOwn)) throw new MessageStartPublicationConflictError(HeldStartAddress.Refused);
        const holder = heldStartAddress(found.held, start.definition);
        throw new MessageStartPublicationConflictError(holder === HeldStartAddress.OtherStart ? otherStart(held, request) : holder);
      }
      case "missing":
        if (held.state === MessageStartPublicationState.AddressTaken) throw new MessageStartPublicationConflictError(HeldStartAddress.Gone);
        if (!isOwn) throw new MessageStartPublicationConflictError(await this.#isRefused(held, isOwn) ? HeldStartAddress.Refused : otherStart(held, request));
        throw await this.#failure(held, found);
      case "notCommitted":
        throw new MessageStartPublicationRefusedError(start, found.refusal ?? null);
      case "pending":
      case "failing":
      case "unavailable":
        throw new MessageStartPublicationDeliveryUnavailableError();
      default:
        return assertNever(found.status);
    }
  }

  /** The start `request` asks for as the engine accepted it before the name of its starter went along; `null` where that is `start` itself. */
  async #withoutStarter({ publicationId, intent }: NewMessageStartPublicationRecord, request: AskedStart): Promise<NewMessageStartPublicationRecord | null> {
    if (request.startedBy === undefined) return null;
    const { startedBy: _starter, ...unnamed } = request;
    const { start } = await this.#prepareNew(publicationId, unnamed);
    return sameIntent(start.intent, intent) ? null : start;
  }

  async #prepare(
    target: Pick<MessageStartPublicationRecord, "definition" | "messageStart" | "businessKey" | "startedBy" | "identity">,
  ): Promise<PreparedStart | Readonly<{ refused: "rejected" | "integrityFailure"; evidence: string }>> {
    const retained = await readRetainedDefinitionArtifacts(this.#dependencies.artifacts, this.#dependencies.definitions, target.definition);
    const request = () => messageStartPublicationHostRequest(retained, target);
    const preparation = await this.#dependencies.host.prepare(request());
    switch (preparation.status) {
      case "admitted":
        requireIntent(preparation.intent);
        return { request: request(), intent: { ...preparation.intent } };
      case "rejected":
      case "integrityFailure":
        return { refused: preparation.status, evidence: preparation.evidence };
      default:
        return assertNever(preparation);
    }
  }

  async #hostRequest(
    target: Pick<MessageStartPublicationRecord, "definition" | "messageStart" | "businessKey" | "startedBy" | "identity">,
  ): Promise<MessageStartPublicationHostRequest> {
    const retained = await readRetainedDefinitionArtifacts(this.#dependencies.artifacts, this.#dependencies.definitions, target.definition);
    return messageStartPublicationHostRequest(retained, target);
  }

  async #loadDefinition(
    request: PutMessageStartPublicationRequest,
  ): Promise<DefinitionMetadata> {
    const stored = await this.#dependencies.definitions.get(request.definition);
    if (stored === null) {
      throw new MessageStartPublicationNotFoundError(request.definition);
    }
    const definition = cloneDefinitionMetadata(stored);
    if (
      definition.processId !== request.definition.processId ||
      definition.version !== request.definition.version
    ) {
      throw new MessageStartPublicationIntegrityError(
        "definition repository did not preserve the exact version binding",
      );
    }
    return definition;
  }

  #requireSelectedMessageStart(
    definition: DefinitionMetadata,
    request: PutMessageStartPublicationRequest,
  ): DefinitionMessageStartCapability {
    const matches = definition.startCapabilities.messageStarts.filter(
      (candidate) => sameMessageStart(candidate, request.messageStart),
    );
    if (matches.length !== 1) {
      throw new MessageStartPublicationValidationError(
        "definition must publish the selected Message Start capability exactly once",
      );
    }
    const selected = matches[0];
    if (selected === undefined) {
      throw new MessageStartPublicationIntegrityError(
        "selected Message Start capability disappeared",
      );
    }
    return cloneMessageStart(selected);
  }

  /**
   * Takes the row as far as the evidence at hand carries it. Each step judges the row it observed and writes only that
   * row; a step that lost its row to another process drops its finding, and the newer row is judged anew. The states
   * only advance, so this ends.
   */
  async #settle(
    observed: MessageStartPublicationRecord,
    fresh: FreshReading | null = null,
  ): Promise<MessageStartPublicationRecord> {
    let record = observed;
    for (;;) {
      let settled: MessageStartPublicationRecord | null;
      try {
        settled = await this.#advance(record, fresh);
      } catch (error: unknown) {
        // Whatever kept it from being sent, as a locked database, whoever looks for unsent ones judges the row anew.
        if (record.state === MessageStartPublicationState.Reserved) this.#dependencies.unsent?.add(record.publicationId);
        throw error;
      }
      if (settled !== null) return settled;
      record = await this.#requireCurrent(record.publicationId);
    }
  }

  /** The row after one step, `null` when another process moved it meanwhile. */
  async #advance(
    record: MessageStartPublicationRecord,
    fresh: FreshReading | null,
  ): Promise<MessageStartPublicationRecord | null> {
    if (record.state === MessageStartPublicationState.IntegrityFailure) throw await this.#failure(record);
    if (record.state === MessageStartPublicationState.AddressTaken) throw await this.#addressTaken(record);
    const corrupt = messageStartRowFault(record, this.#dependencies.identities);
    if (corrupt !== null) return await this.#refuse(record, corrupt);
    // An acceptance is final: neither the catalog nor the engine is asked about it again.
    if (record.state === MessageStartPublicationState.Accepted) return await this.#publishAccepted(record);
    const drifted = messageStartDefinitionFault(
      record,
      fresh?.definition ?? await this.#dependencies.definitions.get({
        processId: record.definition.processId,
        version: record.definition.version,
      }),
    );
    if (drifted !== null) return await this.#refuse(record, drifted);
    switch (record.state) {
      case MessageStartPublicationState.Reserved:
        return await this.#send(record, fresh);
      case MessageStartPublicationState.Starting:
      case MessageStartPublicationState.Indeterminate:
        return await this.#observe(record);
      default:
        return assertNever(record.state);
    }
  }

  /**
   * Sends a reserved start, which only here depends on what the engine compiles the version to now. A start the
   * deployment keeps back is not sent and throws, so its row stays `reserved` and the next request or recovery asks again, unless
   * another one sent it while this one asked.
   */
  async #send(
    record: MessageStartPublicationRecord,
    fresh: FreshReading | null,
  ): Promise<MessageStartPublicationRecord | null> {
    let readiness: MessageStartPublicationReadiness;
    try {
      readiness = fresh !== null && sameIntent(fresh.intent, record.intent)
        ? fresh.readiness
        : await unlessKeptBack(KeptBackStart.Unsent, this.#dependencies.host.ready({ ...await this.#hostRequest(record), expectedIntent: { ...record.intent } }));
      if (readiness.status === "undecided") throw new StartKeptBackError(KeptBackStart.Unsent, new DiagnosedFailure(FailureDiagnosis.EngineStartUndecided));
    } catch (error: unknown) {
      if ((await this.#requireCurrent(record.publicationId)).state !== MessageStartPublicationState.Reserved) return null;
      this.#dependencies.unsent?.add(record.publicationId);
      throw error;
    }
    if (readiness.status !== "ready") return await this.#invalidate(record, readiness.failure.evidence);
    const starting = await this.#move(record, MessageStartPublicationState.Starting);
    if (starting === null) return null;
    let result;
    try {
      result = await readiness.send();
    } catch (error: unknown) {
      this.#reportFailure(error);
      return await this.#observe(starting);
    }
    switch (result.status) {
      case "started": {
        const accepted = isStarterLost(result) ? await this.#acceptFound(starting) : await this.#endDispatched(starting, MessageStartPublicationState.Accepted);
        return accepted === null ? null : await this.#publishAccepted(accepted);
      }
      case "addressTaken":
        if (await this.#endDispatched(starting, MessageStartPublicationState.AddressTaken) === null) return null;
        throw await this.#addressTaken(starting);
      case "rejected":
      case "integrityFailure":
        if (await this.#endDispatched(starting, MessageStartPublicationState.IntegrityFailure) === null) return null;
        if (result.refusal !== undefined) throw new MessageStartPublicationRefusedError(starting, result.refusal);
        throw new MessageStartPublicationIntegrityError(result.evidence);
      default:
        return assertNever(result);
    }
  }

  /**
   * Ends the row by the answer to its one dispatch, this request's, also when a reader who found no start yet moved it on
   * meanwhile: only this process sent one, and it knows its fate. `null` when the row is no longer the one it sent.
   */
  async #endDispatched(
    starting: MessageStartPublicationRecord,
    next: Exclude<MessageStartPublicationState, "reserved" | "starting" | "indeterminate">,
  ): Promise<MessageStartPublicationRecord | null> {
    const ended = await this.#move(starting, next);
    if (ended !== null) return ended;
    const current = await this.#requireCurrent(starting.publicationId);
    return isOnlyUndecidedSince(starting, current) ? await this.#move(current, next) : null;
  }

  /**
   * As `#endDispatched`, for a start that the engine held already, as after a loss of its row, where whoever sent it again is not known to
   * have begun it (`isStarterLost`), so the publication names no starter any more.
   */
  async #acceptFound(starting: MessageStartPublicationRecord): Promise<MessageStartPublicationRecord | null> {
    const { startedBy: _sender, state: _state, ...start } = starting;
    const accepted = await this.#dependencies.publications.takeOver(starting, start);
    if (accepted !== null) return accepted;
    const current = await this.#requireCurrent(starting.publicationId);
    return isOnlyUndecidedSince(starting, current) ? await this.#dependencies.publications.takeOver(current, start) : null;
  }

  /** Judges a start that may have been sent, by what the host retains of the stored intent alone. */
  async #observe(record: MessageStartPublicationRecord): Promise<MessageStartPublicationRecord | null> {
    const result = await this.#describe(record);
    switch (result.status) {
      case "matching":
        return await this.#accept(record);
      case "pending":
      case "failing":
        return record;
      case "notCommitted":
        if (await this.#move(record, MessageStartPublicationState.IntegrityFailure) === null) return null;
        throw new MessageStartPublicationRefusedError(record, result.refusal ?? null);
      case "missing":
        return record.state === MessageStartPublicationState.Indeterminate
          ? record
          : await this.#move(record, MessageStartPublicationState.Indeterminate);
      case "divergent":
        if (await this.#move(record, MessageStartPublicationState.AddressTaken) === null) return null;
        throw new MessageStartPublicationConflictError(heldStartAddress(result.held, record.definition));
      case "unavailable":
        throw new MessageStartPublicationDeliveryUnavailableError();
      default:
        return assertNever(result.status);
    }
  }

  async #describe({ identity, intent }: NewMessageStartPublicationRecord): Promise<MessageStartPublicationDescriptionResult> {
    return await this.#dependencies.host.describe({ workflowId: identity.workflowId, expectedIntent: { ...intent } });
  }

  async #addressTaken(record: NewMessageStartPublicationRecord): Promise<MessageStartPublicationConflictError> {
    return new MessageStartPublicationConflictError(heldStartAddress((await this.#describe(record)).held, record.definition));
  }

  async #accept(record: MessageStartPublicationRecord): Promise<MessageStartPublicationRecord | null> {
    const accepted = await this.#move(record, MessageStartPublicationState.Accepted);
    return accepted === null ? null : await this.#publishAccepted(accepted);
  }

  async #publishAccepted(record: MessageStartPublicationRecord): Promise<MessageStartPublicationRecord> {
    await this.#dependencies.confirmedInstances.publishConfirmed({
      instance: {
        processInstanceId: record.identity.processInstanceId,
        definition: toPublicDefinition(record.definition),
      },
      locator: this.#dependencies.locators.canonicalLocator(record.identity.processInstanceId),
    }, record.startedBy === undefined ? undefined : { person: record.startedBy }, record.businessKey);
    return record;
  }

  /** The observed row in its next state, `null` when the stored one is no longer the observed one. */
  async #move(
    record: MessageStartPublicationRecord,
    next: MessageStartPublicationState,
  ): Promise<MessageStartPublicationRecord | null> {
    return await this.#dependencies.publications.compareAndSet(record, next);
  }

  async #refuse(record: MessageStartPublicationRecord, fault: MessageStartRowFault): Promise<null> {
    if (!fault.proven) throw new MessageStartPublicationIntegrityError(fault.evidence);
    return await this.#invalidate(record, fault.evidence);
  }

  /** Ends the observed row and throws its evidence, or answers `null` when another process moved it, whose newer row this evidence did not judge. */
  async #invalidate(record: MessageStartPublicationRecord, evidence: string): Promise<null> {
    if (await this.#move(record, MessageStartPublicationState.IntegrityFailure) === null) return null;
    throw new MessageStartPublicationIntegrityError(evidence);
  }

  async #requireCurrent(
    publicationId: string,
  ): Promise<MessageStartPublicationRecord> {
    const current = await this.#dependencies.publications.get(publicationId);
    if (current === null) {
      throw new MessageStartPublicationIntegrityError(
        "publication disappeared during reconciliation",
      );
    }
    return current;
  }

  /**
   * What became of a publication whose row ended as `integrityFailure`: the engine refused its start, and nobody knows why once the
   * engine keeps nothing of it, or the row contradicts itself or the catalog and says nothing of the start.
   */
  async #failure(record: MessageStartPublicationRecord, found?: MessageStartPublicationDescriptionResult): Promise<Error> {
    const { processId, version } = record.definition;
    if (
      messageStartRowFault(record, this.#dependencies.identities) !== null ||
      messageStartDefinitionFault(record, await this.#dependencies.definitions.get({ processId, version })) !== null
    ) {
      return this.#integrityError();
    }
    const { status, refusal } = found ?? await this.#describe(record);
    if (status === "notCommitted" || status === "missing") return new MessageStartPublicationRefusedError(record, refusal ?? null);
    return status === "unavailable" ? new MessageStartPublicationDeliveryUnavailableError() : this.#integrityError();
  }

  /** Whether the engine refused the stored start of another request, as a repeat of it would be told. */
  async #isRefused(held: MessageStartPublicationRecord, isOwn: boolean): Promise<boolean> {
    return !isOwn && held.state === MessageStartPublicationState.IntegrityFailure && await this.#failure(held) instanceof MessageStartPublicationRefusedError;
  }

  #integrityError(): MessageStartPublicationIntegrityError {
    return new MessageStartPublicationIntegrityError(
      "Message Start publication has a durable integrity failure",
    );
  }
}

/** Whether the publication is the one `request` asks for. */
function asksFor(record: MessageStartPublicationRecord, request: PutMessageStartPublicationRequest): boolean {
  return record.definition.processId === request.definition.processId &&
    record.definition.version === request.definition.version &&
    sameMessageStart(record.messageStart, request.messageStart) && record.businessKey === request.businessKey;
}

/** Whether the publication is known to be of another person than the one who asks. */
function isAnotherPersons(record: MessageStartPublicationRecord, request: AskedStart): boolean {
  return record.startedBy !== undefined && request.startedBy !== undefined && record.startedBy !== request.startedBy;
}

/** What `request` is told of `held`, another start at its address: of one that failed there nothing tells whose the address is. */
function otherStart(held: MessageStartPublicationRecord, request: AskedStart): HeldStartAddress {
  const hasFailed = held.state === MessageStartPublicationState.IntegrityFailure || held.state === MessageStartPublicationState.AddressTaken;
  return !hasFailed && isAnotherPersons(held, request) ? HeldStartAddress.OtherPerson : HeldStartAddress.OtherStart;
}

/** The refusal of a new publication, thrown before it is stored, as a refused preparation is. */
function unreadyPublication({ status, failure }: Exclude<MessageStartPublicationReadiness, ReadyStart>): Error {
  switch (failure.code) {
    case definitionUnregisteredCode:
      return new MessageStartPublicationUnregisteredError();
    case definitionProgramChangedCode:
      return new MessageStartPublicationProgramChangedError(failure.evidence);
    default:
      return status === "integrityFailure"
        ? new MessageStartPublicationIntegrityError(failure.evidence)
        : new MessageStartPublicationValidationError(failure.evidence);
  }
}

function sameIntent(left: MessageStartPublicationIntent, right: MessageStartPublicationIntent): boolean {
  return left.protocol === right.protocol && left.intentSha256 === right.intentSha256;
}

function requireIntent(intent: MessageStartPublicationIntent): void {
  if (intent.protocol.length === 0 || !intent.protocol.isWellFormed()) {
    throw new MessageStartPublicationIntegrityError("intent protocol must be nonempty well-formed Unicode");
  }
  if (!/^[0-9a-f]{64}$/u.test(intent.intentSha256)) {
    throw new MessageStartPublicationIntegrityError("intent digest must be lowercase SHA-256");
  }
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported Message Start publication variant: ${String(value)}`);
}
