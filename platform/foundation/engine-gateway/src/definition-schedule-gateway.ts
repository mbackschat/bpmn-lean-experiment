/**
 * Product 2's representation-free Timer start Schedule host: a Schedule fires one occurrence of a stored version's
 * Timer start, named by its canonical UTC due instant, which must be one of the engine's occurrences
 * (`timer-occurrence-unknown`); the instance it starts takes the engine's identity, which `occurrences` reports. Only
 * `occurrences`, which every reservation is made from, compiles the stored bytes; the operations on a reserved Schedule
 * go by the version's registration, so they stay possible after the engine compiles the bytes otherwise.
 */
import {
  EngineDefinitionCompilationStatus,
  EngineDefinitionScheduleIntegrityCode,
  EngineDefinitionScheduleStatus,
  EngineTimerStartOccurrencesStatus,
  compileStoredBpmnDefinition,
  deleteBpmnDefinitionSchedule,
  holdBpmnDefinitionSchedule,
  inspectBpmnDefinitionSchedule,
  listEngineTimerStartOccurrences,
  pauseBpmnDefinitionSchedule,
  recoverBpmnDefinitionSchedule,
  serializeEngineProcessLocator,
  type EngineDefinitionScheduleResult,
  type EngineReservedDefinitionScheduleRequest,
  type EngineResourceSelection,
  type EngineSourceOverlayIdentity,
  type EngineSourceOverlaySelection,
  type EngineTimerStartDefinitionRequest,
} from "@bpmn-lean/engine-api";
import { publicInstant, type ExactPublicSourceIdentity } from "@bpmn-lean/platform-contracts";

import {
  engineTimerSchedule,
  mapDefinitionStartCapabilities,
  type DefinitionStartCapabilities,
  type DefinitionTimerStartCapability,
} from "./definition-capabilities.js";
import { platformSource, resolveProfile, storedProfile, type GatewayContext } from "./gateway-context.js";
import { recompileStoredDefinition, type StoredDefinitionVersion } from "./stored-definition.js";

export type DefinitionScheduleValidationRequest = Readonly<{
  bytes: Uint8Array;
  sourceId: string;
  expectedSha256: string;
  semanticProfile: string;
  expectedProcessId: string;
  sourceOverlay?: EngineSourceOverlaySelection | null;
  /** The version's DMN files. */
  resources: readonly EngineResourceSelection[];
}>;

export type DefinitionScheduleValidationResult =
  | Readonly<{
      status: "accepted";
      source: ExactPublicSourceIdentity;
      processId: string;
      semanticProfile: string;
      startCapabilities: DefinitionStartCapabilities;
      sourceOverlay: EngineSourceOverlayIdentity | null;
    }>
  | Readonly<{ status: "rejected"; evidence: string }>;

/** A stored version and the Timer start selected on it. */
export type DefinitionTimerStartRequest = Readonly<{
  bytes: Uint8Array;
  sourceOverlay?: EngineSourceOverlaySelection | null;
  definition: StoredDefinitionVersion;
  timerStart: DefinitionTimerStartCapability;
}>;

export type DefinitionScheduleHostRequest = DefinitionTimerStartRequest & Readonly<{
  /** The occurrence the Schedule fires, a canonical UTC instant. */
  dueAt: string;
  /** The engine's identity of the instance the occurrence starts, as `occurrences` reported it. */
  processInstanceId: string;
  hostScheduleId: string;
}>;

export type DefinitionTimerOccurrencesRequest = DefinitionTimerStartRequest & Readonly<{
  /** The version's DMN files. */
  resources: readonly EngineResourceSelection[];
  /** The first canonical UTC instant a listed occurrence may be due at. */
  from: string;
  /** At most `engineTimerOccurrenceListLimit`. */
  limit: number;
}>;

/** One occurrence: its canonical UTC due instant and the engine's identity of the instance it starts. */
export type DefinitionTimerOccurrence = Readonly<{ dueAt: string; processInstanceId: string }>;

export type DefinitionTimerOccurrencesResult =
  | Readonly<{ kind: "listed"; occurrences: readonly DefinitionTimerOccurrence[] }>
  /** The engine refused the version: it is not registered, or the deployment does not serve it. */
  | Readonly<{ kind: "refused"; code: string; evidence: string }>
  | Readonly<{ kind: "integrityFailure"; evidence: string }>;

export const DefinitionScheduleHostPhase = {
  Pending: "pending",
  /** The action ran and the engine has not answered its firing yet. */
  Firing: "firing",
  Started: "started",
  /** The action ran and the engine refused the occurrence, such as after a redeploy superseded the version. */
  Refused: "refused",
  Missed: "missed",
  /** The deployment does not serve now what the version needs, so nothing was created; it may serve it again. */
  Unserved: "unserved",
  /** Nothing the engine can still ask tells whether the occurrence fired. */
  OutcomeUnknown: "outcomeUnknown",
  /** Another installation holds the Schedule's identifier in the engine, so this one's is not there. It can be free again later. */
  IdTaken: "idTaken",
  IntegrityFailure: "integrityFailure",
} as const;

export type DefinitionScheduleHostResult =
  | Readonly<{ phase: typeof DefinitionScheduleHostPhase.Pending | typeof DefinitionScheduleHostPhase.Firing; paused: boolean }>
  | Readonly<{ phase: typeof DefinitionScheduleHostPhase.Started; processInstanceId: string; processLocator: string }>
  | Readonly<{ phase: typeof DefinitionScheduleHostPhase.Refused; code: string }>
  | Readonly<{ phase: typeof DefinitionScheduleHostPhase.Missed | typeof DefinitionScheduleHostPhase.IdTaken }>
  /** `firingFailed`: Temporal still has the firing, which ended without an answer; otherwise nothing of it is left. */
  | Readonly<{ phase: typeof DefinitionScheduleHostPhase.OutcomeUnknown; evidence: string; firingFailed: boolean }>
  | Readonly<{
      phase: typeof DefinitionScheduleHostPhase.Unserved | typeof DefinitionScheduleHostPhase.IntegrityFailure;
      evidence: string;
    }>;

export interface DefinitionScheduleHost {
  validateDefinition(request: DefinitionScheduleValidationRequest): Promise<DefinitionScheduleValidationResult>;
  occurrences(request: DefinitionTimerOccurrencesRequest): Promise<DefinitionTimerOccurrencesResult>;
  /**
   * Creates the Schedule of a reserved occurrence, or finds it already created. A Schedule another process stopped in the
   * meantime is found paused, so the caller reads its row again before it judges the answer.
   */
  createOrCompare(request: DefinitionScheduleHostRequest): Promise<DefinitionScheduleHostResult>;
  inspect(request: DefinitionScheduleHostRequest): Promise<DefinitionScheduleHostResult>;
  /** Stops an existing Schedule. */
  pause(request: DefinitionScheduleHostRequest): Promise<DefinitionScheduleHostResult>;
  /** Stops the Schedule of a creation nobody answered: a missing one is created paused, so a late create finds it. */
  hold(request: DefinitionScheduleHostRequest): Promise<DefinitionScheduleHostResult>;
  /**
   * Deletes the Schedule and answers `true` once it is gone, or `false` while a stopped one must stay: until its instant
   * has passed, only the identifier it holds keeps a create still under way from making a Schedule that fires.
   */
  delete(request: DefinitionScheduleHostRequest): Promise<boolean>;
}

type ScheduleOperation = (request: EngineReservedDefinitionScheduleRequest) => Promise<EngineDefinitionScheduleResult>;

export class BpmnDefinitionScheduleGateway implements DefinitionScheduleHost {
  readonly #context: GatewayContext;

  constructor(context: GatewayContext) {
    this.#context = context;
  }

  async validateDefinition(request: DefinitionScheduleValidationRequest): Promise<DefinitionScheduleValidationResult> {
    const profile = resolveProfile(this.#context, request.semanticProfile);
    if (profile === null) return { status: "rejected", evidence: `The profile catalog does not hold ${request.semanticProfile}.` };
    const result = await compileStoredBpmnDefinition({
      host: this.#context.host,
      bytes: request.bytes,
      sourceId: request.sourceId,
      expectedSha256: request.expectedSha256,
      profile,
      sourceOverlay: request.sourceOverlay ?? null,
      resources: request.resources,
      limits: this.#context.limits,
    });
    if (result.status === EngineDefinitionCompilationStatus.Rejected) {
      return { status: "rejected", evidence: result.diagnostics[0].evidence };
    }
    if (result.definition.ref.definitionKey !== request.expectedProcessId) {
      return { status: "rejected", evidence: "Compiled Process identity did not match the stored definition." };
    }
    const mapped = mapDefinitionStartCapabilities(result.capabilities);
    if (mapped.kind === "refused") return { status: "rejected", evidence: mapped.evidence };
    return {
      status: "accepted",
      source: platformSource(result.source),
      processId: result.definition.ref.definitionKey,
      semanticProfile: result.definition.profile,
      startCapabilities: mapped.capabilities,
      sourceOverlay: result.definition.sourceOverlay,
    };
  }

  async occurrences(request: DefinitionTimerOccurrencesRequest): Promise<DefinitionTimerOccurrencesResult> {
    const fromEpochMs = parseUtcInstant(request.from, "from");
    const selected = await this.#selected(request);
    if ("evidence" in selected) return { kind: "integrityFailure", evidence: selected.evidence };
    const result = await listEngineTimerStartOccurrences({ ...selected, fromEpochMs, limit: request.limit });
    switch (result.status) {
      case EngineTimerStartOccurrencesStatus.Listed:
        return {
          kind: "listed",
          occurrences: result.occurrences.flatMap(({ dueAtEpochMs, processInstanceId }) => {
            const dueAt = publicInstant(dueAtEpochMs);
            return dueAt === null ? [] : [{ dueAt, processInstanceId }];
          }),
        };
      case EngineTimerStartOccurrencesStatus.Rejected:
        return { kind: "refused", code: result.failure.code, evidence: result.failure.evidence };
      case EngineTimerStartOccurrencesStatus.IntegrityFailure:
        return { kind: "integrityFailure", evidence: result.failure.evidence };
    }
  }

  createOrCompare(request: DefinitionScheduleHostRequest): Promise<DefinitionScheduleHostResult> {
    return this.#bound(request, recoverBpmnDefinitionSchedule);
  }

  inspect(request: DefinitionScheduleHostRequest): Promise<DefinitionScheduleHostResult> {
    return this.#bound(request, inspectBpmnDefinitionSchedule);
  }

  pause(request: DefinitionScheduleHostRequest): Promise<DefinitionScheduleHostResult> {
    return this.#bound(request, pauseBpmnDefinitionSchedule);
  }

  hold(request: DefinitionScheduleHostRequest): Promise<DefinitionScheduleHostResult> {
    return this.#bound(request, holdBpmnDefinitionSchedule);
  }

  delete(request: DefinitionScheduleHostRequest): Promise<boolean> {
    return deleteBpmnDefinitionSchedule({ host: this.#context.host, scheduleId: request.hostScheduleId });
  }

  async #bound(request: DefinitionScheduleHostRequest, operation: ScheduleOperation): Promise<DefinitionScheduleHostResult> {
    const dueAtEpochMs = parseUtcInstant(request.dueAt, "dueAt");
    const { definition } = request;
    const result = mapHostResult(await operation({
      host: this.#context.host,
      expectedProcessId: definition.processId,
      version: definition.version,
      expectedSha256: definition.source.sha256,
      profile: { id: definition.semanticProfile },
      sourceOverlay: request.sourceOverlay ?? null,
      timerStart: { startEventId: request.timerStart.startEventId },
      scheduleId: request.hostScheduleId,
      dueAtEpochMs,
      processInstanceId: request.processInstanceId,
    }));
    if (result.phase === DefinitionScheduleHostPhase.Started && result.processInstanceId !== request.processInstanceId) {
      return {
        phase: DefinitionScheduleHostPhase.IntegrityFailure,
        evidence: "The engine started another instance identity than the occurrence names.",
      };
    }
    return result;
  }

  /** The engine request for the stored version and its selected Timer start, after the stored bytes recompile. */
  async #selected(request: DefinitionTimerOccurrencesRequest): Promise<EngineTimerStartDefinitionRequest | Readonly<{ evidence: string }>> {
    const overlay = request.sourceOverlay ?? null;
    const resolved = await recompileStoredDefinition(this.#context, request.bytes, overlay, request.resources, request.definition);
    if (resolved.kind === "integrityFailure") return { evidence: resolved.evidence };
    const definition = request.definition;
    const timer = engineTimerSchedule(resolved.compilation.capabilities, request.timerStart.startEventId);
    if (timer === null) return { evidence: "The definition publishes no Timer start with the selected identity." };
    return {
      host: this.#context.host,
      bytes: request.bytes,
      sourceOverlay: overlay,
      resources: request.resources,
      sourceId: definition.source.id,
      expectedSha256: definition.source.sha256,
      expectedByteLength: definition.source.byteLength,
      profile: storedProfile(this.#context, definition.semanticProfile),
      expectedProcessId: definition.processId,
      version: definition.version,
      expectedStarts: resolved.compilation.capabilities.starts,
      timerStart: { startEventId: request.timerStart.startEventId, schedule: timer },
      limits: this.#context.limits,
    };
  }
}

function mapHostResult(result: EngineDefinitionScheduleResult): DefinitionScheduleHostResult {
  switch (result.status) {
    case EngineDefinitionScheduleStatus.Pending:
      return { phase: DefinitionScheduleHostPhase.Pending, paused: result.paused };
    case EngineDefinitionScheduleStatus.Firing:
      return { phase: DefinitionScheduleHostPhase.Firing, paused: result.paused };
    case EngineDefinitionScheduleStatus.Started:
      return {
        phase: DefinitionScheduleHostPhase.Started,
        processInstanceId: result.processInstanceId,
        processLocator: serializeEngineProcessLocator(result.locator),
      };
    case EngineDefinitionScheduleStatus.Refused:
      return { phase: DefinitionScheduleHostPhase.Refused, code: result.failure.code };
    case EngineDefinitionScheduleStatus.Missed:
      return { phase: DefinitionScheduleHostPhase.Missed };
    case EngineDefinitionScheduleStatus.Unserved:
      return { phase: DefinitionScheduleHostPhase.Unserved, evidence: result.failure.evidence };
    case EngineDefinitionScheduleStatus.OutcomeUnknown:
      return {
        phase: DefinitionScheduleHostPhase.OutcomeUnknown,
        evidence: result.failure.evidence,
        firingFailed: result.failure.code === EngineDefinitionScheduleIntegrityCode.FiringFailed,
      };
    case EngineDefinitionScheduleStatus.Rejected:
    case EngineDefinitionScheduleStatus.IntegrityFailure:
      if (result.failure.code === EngineDefinitionScheduleIntegrityCode.ScheduleIdTaken) return { phase: DefinitionScheduleHostPhase.IdTaken };
      return { phase: DefinitionScheduleHostPhase.IntegrityFailure, evidence: result.failure.evidence };
  }
}

/** A canonical UTC instant, as `Date.prototype.toISOString` renders it. */
function parseUtcInstant(value: string, name: string): number {
  const epochMs = Date.parse(value);
  if (!Number.isSafeInteger(epochMs) || epochMs < 0 || new Date(epochMs).toISOString() !== value) {
    throw new TypeError(`${name} must be a canonical UTC instant`);
  }
  return epochMs;
}
