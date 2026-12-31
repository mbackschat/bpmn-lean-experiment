/**
 * Product 2's representation-free entry into one process's committed execution and flow-node-occurrence facts, in
 * the platform publication contracts' shapes. The engine's batches already have the contract's form; the gateway adds
 * the page's identity and cursor and names each engine status by its contract result kind.
 */
import {
  EnginePublicationStatus,
  EngineStop,
  EngineStopReason,
  observeEngineProcessExecution,
  observeEngineProcessFlowNodeOccurrences,
  parseEngineProcessLocator,
  type EngineCommittedState,
  type EngineExecutionPublicationResult,
  type EngineHost,
  type EngineOccurrenceBatch,
  type EnginePublicationRequest,
  type EnginePublicationResult,
} from "@bpmn-lean/engine-api";
import {
  ExecutionPublicationResultKind,
  FlowNodeOccurrencePublicationResultKind,
  ProcessStop,
  ProcessStopReason,
  type CommittedTransitionBatch,
  type CurrentCommittedExecution,
  type ExecutionPublicationResult,
  type FlowNodeOccurrenceBatch,
  type FlowNodeOccurrencePublicationResult,
  type PublicationDefinitionIdentity,
} from "@bpmn-lean/platform-contracts";

import { engineDefinitionIdentity } from "./gateway-context.js";

export type SerializedProcessPublicationLocator = string;

export type ProcessPublicationObservationRequest = Readonly<{
  locator: SerializedProcessPublicationLocator;
  definition: PublicationDefinitionIdentity;
  processInstanceId: string;
  afterRevision: number;
  limit?: number;
}>;

export type ProcessExecutionPublicationObservationResult = ExecutionPublicationResult;
export type ProcessFlowNodeOccurrenceObservationResult = FlowNodeOccurrencePublicationResult;

export function engineRequest(host: EngineHost, request: ProcessPublicationObservationRequest): EnginePublicationRequest {
  return {
    host,
    locator: parseEngineProcessLocator(request.locator),
    definition: engineDefinitionIdentity(request.definition),
    processInstanceId: request.processInstanceId,
    afterRevision: request.afterRevision,
    ...(request.limit === undefined ? {} : { limit: request.limit }),
  };
}

/** The page frame both publications share: identity, cursor and head. */
function pageFrame(
  request: ProcessPublicationObservationRequest,
  headRevision: number,
  batches: readonly Readonly<{ throughRevision: number }>[],
) {
  return {
    definition: structuredClone(request.definition),
    processInstanceId: request.processInstanceId,
    requestedAfterRevision: request.afterRevision,
    pageThroughRevision: batches.at(-1)?.throughRevision ?? request.afterRevision,
    headRevision,
  };
}

/** The contract's result, in either publication, for an engine's answer without a page. */
function withoutPage(result: Exclude<EnginePublicationResult<never>, { status: EnginePublicationStatus.Available }>) {
  switch (result.status) {
    case EnginePublicationStatus.Gap:
      return { kind: ExecutionPublicationResultKind.Gap, retainedAfterRevision: result.retainedAfterRevision, early: result.early };
    case EnginePublicationStatus.Unknown:
      return { kind: ExecutionPublicationResultKind.NotFound };
    case EnginePublicationStatus.Unavailable:
      return {
        kind: ExecutionPublicationResultKind.Unavailable,
        ...(result.stopped === undefined ? {} : { stopped: ProcessStop.EndedOutsideEngine }),
        ...(result.paused === undefined ? {} : { paused: true as const }),
      };
    case EnginePublicationStatus.IntegrityFailure:
      return { kind: ExecutionPublicationResultKind.IntegrityFailure };
  }
}

/** The answer for a chain that has not committed a step: Temporal knows it, but there is no page to give. */
const nothingCommitted = { kind: ExecutionPublicationResultKind.Unavailable, paused: true } as const;

const processStops: Readonly<Record<EngineStop, ProcessStop>> = {
  [EngineStop.StoppedByEngine]: ProcessStop.StoppedByEngine,
  [EngineStop.EndedOutsideEngine]: ProcessStop.EndedOutsideEngine,
  [EngineStop.StoppedUnknown]: ProcessStop.StoppedUnknown,
};

const processStopReasons: Readonly<Record<EngineStopReason, ProcessStopReason>> = {
  [EngineStopReason.WaitingInstancesFull]: ProcessStopReason.WaitingInstancesFull,
  [EngineStopReason.WaitedAddressesFull]: ProcessStopReason.WaitedAddressesFull,
  [EngineStopReason.RecordPartFull]: ProcessStopReason.RecordPartFull,
  [EngineStopReason.EarlierEntry]: ProcessStopReason.EarlierEntry,
  [EngineStopReason.IdentityTooLong]: ProcessStopReason.IdentityTooLong,
};

function currentExecution({ revision, state, stopped, stopReason }: EngineCommittedState): CurrentCommittedExecution {
  return {
    revision,
    state: structuredClone(state) as unknown as CurrentCommittedExecution["state"],
    ...(stopped === undefined ? {} : { stopped: processStops[stopped] }),
    ...(stopReason === undefined ? {} : { stopReason: processStopReasons[stopReason] }),
  };
}

/** The execution page that `result` answers `request` with. */
export function processExecution(result: EngineExecutionPublicationResult, request: ProcessPublicationObservationRequest): ProcessExecutionPublicationObservationResult {
  if (result.status !== EnginePublicationStatus.Available) return withoutPage(result);
  if (result.headRevision === 0) return nothingCommitted;
  const batches = structuredClone(result.batches) as unknown as CommittedTransitionBatch[];
  return {
    kind: ExecutionPublicationResultKind.Available,
    page: {
      ...pageFrame(request, result.headRevision, batches),
      batches,
      current: result.current === null ? null : currentExecution(result.current),
    },
  };
}

/** The page of flow-node occurrences that `result` answers `request` with. */
export function processOccurrences(
  result: EnginePublicationResult<EngineOccurrenceBatch>, request: ProcessPublicationObservationRequest,
): ProcessFlowNodeOccurrenceObservationResult {
  if (result.status !== EnginePublicationStatus.Available) return withoutPage(result);
  if (result.headRevision === 0) return nothingCommitted;
  const batches = structuredClone(result.batches) as unknown as FlowNodeOccurrenceBatch[];
  return {
    kind: FlowNodeOccurrencePublicationResultKind.Available,
    page: { ...pageFrame(request, result.headRevision, batches), batches },
  };
}

export class BpmnProcessExecutionPublicationGateway {
  readonly #host: EngineHost;

  constructor(host: EngineHost) {
    this.#host = host;
  }

  async observe(request: ProcessPublicationObservationRequest): Promise<ProcessExecutionPublicationObservationResult> {
    return processExecution(await observeEngineProcessExecution(engineRequest(this.#host, request)), request);
  }
}

export class BpmnProcessFlowNodeOccurrenceGateway {
  readonly #host: EngineHost;

  constructor(host: EngineHost) {
    this.#host = host;
  }

  async observe(request: ProcessPublicationObservationRequest): Promise<ProcessFlowNodeOccurrenceObservationResult> {
    return processOccurrences(await observeEngineProcessFlowNodeOccurrences(engineRequest(this.#host, request)), request);
  }
}
