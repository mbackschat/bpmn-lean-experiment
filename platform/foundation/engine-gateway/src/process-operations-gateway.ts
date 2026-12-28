/** Product 2's representation-free gateway for current incident operations. */
import {
  EngineIncidentObservationStatus,
  EngineIncidentOperationKind,
  observeEngineProcessIncidents,
  parseEngineProcessLocator,
  submitEngineIncidentOperation,
  type EngineHost,
  type EngineIncidentWait,
  type EngineObservationIntegrityError,
  type EngineOccurrenceId,
} from "@bpmn-lean/engine-api";
import type {
  PublicCancelIncidentProcessInteraction,
  PublicEffectIncident,
  PublicRetryIncidentInteraction,
  UnsupportedIncident,
} from "@bpmn-lean/platform-contracts";

import { unsupportedEntry, unsupportedIncidentReason } from "./entry-facts.js";
import { occurrenceId } from "./gateway-context.js";
import { processCommandResult, type ProcessCommandResult } from "./process-command-result.js";

export const ProcessIncidentObservationStatus = EngineIncidentObservationStatus;

/** One open incident and the operations the engine accepts on it: Retry always, Cancel when cancellable. */
export type ProcessIncident = Readonly<{
  incident: PublicEffectIncident;
  interactions:
    | readonly [PublicRetryIncidentInteraction]
    | readonly [PublicRetryIncidentInteraction, PublicCancelIncidentProcessInteraction];
}>;

export type ProcessIncidentObservationResult =
  | Readonly<{
      status: EngineIncidentObservationStatus.Observed;
      incidents: readonly ProcessIncident[];
      unsupportedIncidents: readonly UnsupportedIncident[];
    }>
  | Readonly<{ status: EngineIncidentObservationStatus.Unreadable; cause: EngineObservationIntegrityError }>
  | Readonly<{
      status: EngineIncidentObservationStatus.Closed | EngineIncidentObservationStatus.Unknown |
        EngineIncidentObservationStatus.Unavailable;
    }>;

/** Private persisted locator bytes with no publicly inspectable host field shape. */
export type SerializedProcessOperationsLocator = string;

export type ProcessIncidentObservationRequest = Readonly<{
  locator: SerializedProcessOperationsLocator;
  hostingProcessInstanceId: string;
}>;

export type ProcessIncidentId = Readonly<{ effectId: EngineOccurrenceId; generation: number }>;

export type ProcessIncidentOperationStimulus =
  | Readonly<{ kind: "retryIncident"; commandId: string; incidentId: ProcessIncidentId }>
  | Readonly<{ kind: "cancelIncidentProcess"; commandId: string; processInstanceId: string; incidentId: ProcessIncidentId }>;

export type ProcessIncidentOperationRequest = ProcessIncidentObservationRequest & Readonly<{
  stimulus: ProcessIncidentOperationStimulus;
}>;

export type ProcessIncidentOperationResult = ProcessCommandResult;

/** The incident of one open incident wait, or the notice of one Product 2 cannot present (`entry-facts.ts`). */
export function processIncident(wait: EngineIncidentWait, hostingProcessInstanceId: string): ProcessIncident | UnsupportedIncident {
  const { detail } = wait;
  const reason = unsupportedIncidentReason(wait.id, detail, hostingProcessInstanceId);
  if (reason !== null) return unsupportedEntry(wait.id, reason);
  if (detail.effect === undefined) throw new TypeError("an incident of a job or Timer passed for presentable");
  const incidentId = { effectId: occurrenceId(wait.id), generation: detail.generation };
  const retry: PublicRetryIncidentInteraction = { kind: "retryIncident", incidentId };
  return {
    incident: {
      kind: "effectExecutionFailed",
      id: incidentId,
      effect: {
        id: occurrenceId(wait.id),
        descriptor: { protocol: detail.effect.protocol, operation: detail.effect.operation },
        arguments: [],
      },
    },
    interactions: detail.cancellable
      ? [retry, { kind: "cancelIncidentProcess", processInstanceId: hostingProcessInstanceId, incidentId }]
      : [retry],
  };
}

export class BpmnProcessOperationsGateway {
  readonly #host: EngineHost;

  constructor(host: EngineHost) {
    this.#host = host;
  }

  async observeIncidents(request: ProcessIncidentObservationRequest): Promise<ProcessIncidentObservationResult> {
    const result = await observeEngineProcessIncidents({
      host: this.#host,
      locator: parseEngineProcessLocator(request.locator),
      hostingProcessInstanceId: request.hostingProcessInstanceId,
    });
    if (result.status !== EngineIncidentObservationStatus.Observed) return result;
    const incidents: ProcessIncident[] = [];
    const unsupportedIncidents: UnsupportedIncident[] = [];
    for (const wait of result.incidents) {
      const incident = processIncident(wait, request.hostingProcessInstanceId);
      if ("reason" in incident) unsupportedIncidents.push(incident);
      else incidents.push(incident);
    }
    return { status: result.status, incidents, unsupportedIncidents };
  }

  /** From `sendBeforeEpochMs` on nothing is sent any more; `Infinity` for a caller that never gives up (`submitCommand`). */
  async submitIncidentOperation(request: ProcessIncidentOperationRequest, sendBeforeEpochMs: number): Promise<ProcessIncidentOperationResult> {
    const stimulus = request.stimulus;
    return processCommandResult(await submitEngineIncidentOperation({
      host: this.#host,
      locator: parseEngineProcessLocator(request.locator),
      hostingProcessInstanceId: request.hostingProcessInstanceId,
      operation: {
        kind: operationKind(stimulus),
        commandId: stimulus.commandId,
        incident: { occurrence: stimulus.incidentId.effectId, generation: stimulus.incidentId.generation },
      },
    }, sendBeforeEpochMs));
  }
}

function operationKind(stimulus: ProcessIncidentOperationStimulus): EngineIncidentOperationKind {
  switch (stimulus.kind) {
    case "retryIncident":
      return EngineIncidentOperationKind.RetryIncident;
    case "cancelIncidentProcess":
      return EngineIncidentOperationKind.CancelIncidentProcess;
  }
}
