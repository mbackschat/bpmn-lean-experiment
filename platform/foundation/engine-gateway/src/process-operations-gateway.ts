/** Product 2's representation-free gateway for current incident operations. */
import {
  EngineIncidentObservationStatus,
  EngineIncidentOperationKind,
  cancelEngineProcess,
  engineDeployedVersion,
  engineHistoryRetentionMs,
  engineSighting,
  engineInstanceStart,
  engineInstanceTooLargeCode,
  engineIncidentOfScript,
  engineInstancesSince,
  engineEndedInstances,
  engineRunningInstances,
  engineScriptFailure,
  failingEngineInstances,
  observeEngineProcessIncidents,
  parseEngineProcessLocator,
  releaseEngineHold,
  submitEngineIncidentOperation,
  type EngineFailing,
  type EngineHeldStep,
  type EngineHoldReleaseResult,
  type EngineHost,
  type EngineInstanceStartAnswer,
  type EngineListedInstances,
  type EngineIncidentObservationResult,
  type EngineIncidentWait,
  type EngineObservationIntegrityError,
  type EngineSighting,
  type EngineOccurrenceId,
  type EngineUntakenReading,
  EngineWaitingCause,
  type EngineWaitingStep,
  type EngineWaitingSteps,
} from "@bpmn-lean/engine-api";
import { DiagnosedFailure, FailureDiagnosis, WaitingCause, readAlone, unknownUntakenSteps, waitingStepsNotKnown } from "@bpmn-lean/platform-contracts";
import type {
  InstanceWaitingSteps,
  StepNoticeFailure,
  HeldStep,
  PublicCancelIncidentProcessInteraction,
  PublicEffectIncident,
  PublicHeldStepId,
  PublicRetryIncidentInteraction,
  UnsupportedIncident,
  UntakenSteps,
  UntakenStepsReading,
  WaitingStep,
  WaitingStepsReading,
} from "@bpmn-lean/platform-contracts";

import { isUnanswered } from "./asked-for-a-person.js";
import { calledProcessOf, unsupportedEntry, unsupportedIncidentReason } from "./entry-facts.js";
import { occurrenceId } from "./gateway-context.js";
import { processCommandResult, type ProcessCommandResult } from "./process-command-result.js";
import { recordedVersion, registeredVersion, type NumberedDefinition, type RecordedDefinitionVersion, type RegisteredDefinitionVersion } from "./registered-versions.js";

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
      heldSteps: readonly HeldStep[];
      untakenSteps: UntakenStepsReading;
      /** Absent where no step waits. */
      waitingSteps?: InstanceWaitingSteps;
      /** Why the untaken or the waiting steps are told as not known. */
      stepsFailure?: StepNoticeFailure;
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

export type ProcessHeldStepReleaseRequest = ProcessIncidentObservationRequest & Readonly<{
  commandId: string;
  heldStepId: PublicHeldStepId;
}>;

export type ProcessCancellationRequest = ProcessIncidentObservationRequest & Readonly<{ commandId: string }>;

/** What became of a cancellation; `tooManyOpenSteps` left the instance as it was, too large to publish its end at once. */
export type ProcessCancellationResult =
  | ProcessCommandResult
  | Readonly<{ kind: "tooManyOpenSteps"; commandId: string }>;

/** The step of one hold as the engine tells it, which is all of it: no value and no text of its handler reaches Product 2. */
export function processHeldStep({ id: { life, number, occurrence }, atMs, ...rest }: EngineHeldStep): HeldStep {
  return { id: { life, number, occurrence: occurrenceId(occurrence) }, heldAt: new Date(atMs).toISOString(), ...rest };
}

/** The steps no Worker has taken, by the handler they wait for. */
function processUntakenSteps({ known, untaken }: EngineUntakenReading): UntakenStepsReading {
  return { known, untaken: untaken.map(({ handler, reason, steps, sinceMs, elements, among }): UntakenSteps => {
    const [first, ...rest] = elements.map(({ elementId, calledProcessId }) => ({ elementId, calledProcessId }));
    if (first === undefined) throw new TypeError("untaken steps name no step");
    return {
      handler: handler === null ? null : { protocol: handler.protocol, operation: handler.operation },
      reason, steps, since: new Date(sinceMs).toISOString(), elements: [first, ...rest], among,
    };
  }) };
}

/** The steps that are due and wait, each with why it does. */
function processWaitingSteps({ steps: [first, ...rest], moreSteps, awaitedCalls, moreAwaitedCalls }: EngineWaitingSteps): WaitingStepsReading {
  return { steps: [processWaitingStep(first), ...rest.map(processWaitingStep)], moreSteps, awaitedCalls: awaitedCalls.map(occurrenceId), moreAwaitedCalls };
}

function processWaitingStep(step: EngineWaitingStep): WaitingStep {
  const told = { occurrence: occurrenceId(step.occurrence), dueAt: new Date(step.dueMs).toISOString() };
  switch (step.cause) {
    case EngineWaitingCause.Calls:
      return { ...told, cause: WaitingCause.Calls };
    case EngineWaitingCause.EarlierDates:
      return { ...told, cause: WaitingCause.EarlierDates, follows: occurrenceId(step.follows) };
    case EngineWaitingCause.EarlierSignals:
      return { ...told, cause: WaitingCause.EarlierSignals };
    default:
      step satisfies never;
      throw new TypeError("a cause of waiting that this platform does not know");
  }
}

/** The incident of one open incident wait, or the notice of one Product 2 cannot present (`entry-facts.ts`). */
export function processIncident(wait: EngineIncidentWait, hostingProcessInstanceId: string): ProcessIncident | UnsupportedIncident {
  const { detail } = wait;
  const reason = unsupportedIncidentReason(wait.id, detail);
  const failure = engineScriptFailure(detail);
  const scriptFailure = failure === null ? {} : { scriptFailure: failure };
  if (reason !== null) return { ...unsupportedEntry(wait, reason), ...scriptFailure };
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
        withheldInputs: detail.effect.arguments.length,
      },
      ...calledProcessOf(wait),
      ...(engineIncidentOfScript(detail) ? { script: true } : {}),
      ...scriptFailure,
    },
    interactions: detail.cancellable
      ? [retry, { kind: "cancelIncidentProcess", processInstanceId: hostingProcessInstanceId, incidentId }]
      : [retry],
  };
}

export function processIncidents(result: EngineIncidentObservationResult, hostingProcessInstanceId: string): ProcessIncidentObservationResult {
  if (result.status !== EngineIncidentObservationStatus.Observed) return result;
  const incidents: ProcessIncident[] = [];
  const unsupportedIncidents: UnsupportedIncident[] = [];
  for (const wait of result.incidents) {
    const incident = processIncident(wait, hostingProcessInstanceId);
    if ("reason" in incident) unsupportedIncidents.push(incident);
    else incidents.push(incident);
  }
  const heldSteps = result.holds.map(processHeldStep).toSorted((left, right) => left.id.number - right.id.number);
  let stepsFailure: StepNoticeFailure | undefined;
  const failed = (failure: StepNoticeFailure): void => { stepsFailure ??= failure; };
  const { waitingSteps } = result;
  const untakenSteps = readAlone(() => processUntakenSteps(result.untaken), unknownUntakenSteps, failed);
  const waiting = waitingSteps === undefined ? {} : { waitingSteps: readAlone<InstanceWaitingSteps>(() => processWaitingSteps(waitingSteps), waitingStepsNotKnown, failed) };
  return { status: result.status, incidents, unsupportedIncidents, heldSteps, untakenSteps, ...waiting, ...(stepsFailure === undefined ? {} : { stepsFailure }) };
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
    return processIncidents(result, request.hostingProcessInstanceId);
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

  /** Allows a held step one more attempt, sent before `sendBeforeEpochMs` or not at all. A lost answer is thrown. */
  async releaseHeldStep(request: ProcessHeldStepReleaseRequest, sendBeforeEpochMs: number): Promise<EngineHoldReleaseResult> {
    return await releaseEngineHold({
      host: this.#host,
      locator: parseEngineProcessLocator(request.locator),
      hostingProcessInstanceId: request.hostingProcessInstanceId,
      commandId: request.commandId,
      hold: request.heldStepId,
    }, sendBeforeEpochMs);
  }

  /**
   * The instances and the engine's own Workflows whose step the engine fails to carry out again and again; none of them is asked. That
   * Temporal does not tell them is thrown as `EngineQuestionUnanswered`.
   */
  async failingInstances(): Promise<EngineFailing> {
    try {
      return await failingEngineInstances(this.#host);
    } catch (error: unknown) {
      throw isUnanswered(error) && !(error instanceof DiagnosedFailure) ? new DiagnosedFailure(FailureDiagnosis.EngineQuestionUnanswered, { cause: error }) : error;
    }
  }

  /** Which engine Temporal shows at the configured address, told without an engine Worker. What gives no answer is thrown. */
  sighting(): Promise<EngineSighting> {
    return engineSighting(this.#host);
  }

  /** One page of the engine's instances that began at `sinceEpochMs` or later, told without an engine Worker (`engineInstancesSince`). */
  instancesSince(sinceEpochMs: number | null, page: string | null, sendBeforeEpochMs: number, running = false): Promise<EngineListedInstances> {
    return engineInstancesSince(this.#host, sinceEpochMs, page, sendBeforeEpochMs, running);
  }

  /** One page of the running instances, asked for with one request (`engineRunningInstances`). */
  runningInstances(page: string | null, sendBeforeEpochMs: number): Promise<EngineListedInstances> {
    return engineRunningInstances(this.#host, page, sendBeforeEpochMs);
  }

  /** One page of the instances that Temporal closed at `sinceEpochMs` or later, asked for with one request (`engineEndedInstances`). */
  endedInstances(sinceEpochMs: number, page: string | null, sendBeforeEpochMs: number): Promise<EngineListedInstances> {
    return engineEndedInstances(this.#host, sinceEpochMs, page, sendBeforeEpochMs);
  }

  /** The version that the engine registered under a number, `null` where nobody can tell it: its Workflow is lost, or it names no version (`engineDeployedVersion`). */
  async deployedVersion(deploymentId: number, sendBeforeEpochMs: number): Promise<RegisteredDefinitionVersion | null> {
    const deployed = await engineDeployedVersion(this.#host, deploymentId, sendBeforeEpochMs);
    return deployed === null ? null : registeredVersion(deployed);
  }

  /** What the engine recorded for a version, `null` where it has no record of it; it needs no deployment that names its version. */
  recordedVersion(version: NumberedDefinition, sendBeforeEpochMs: number): Promise<RecordedDefinitionVersion | null> {
    return recordedVersion(this.#host, version, sendBeforeEpochMs);
  }

  /** What the engine says of the start of one of them (`engineInstanceStart`). */
  instanceStart(processInstanceId: string, committed: boolean, sendBeforeEpochMs: number): Promise<EngineInstanceStartAnswer> {
    return engineInstanceStart(this.#host, processInstanceId, committed, sendBeforeEpochMs);
  }

  /** For how long the engine can still tell the steps of a section of an instance that ended, `null` where it does not say. */
  historyRetentionMs(): Promise<number | null> {
    return engineHistoryRetentionMs(this.#host);
  }

  /** Ends the hosting instance with everything in it, sent before `sendBeforeEpochMs` or not at all. A lost answer is thrown. */
  async cancelInstance(request: ProcessCancellationRequest, sendBeforeEpochMs: number): Promise<ProcessCancellationResult> {
    const result = processCommandResult(await cancelEngineProcess({
      host: this.#host,
      locator: parseEngineProcessLocator(request.locator),
      hostingProcessInstanceId: request.hostingProcessInstanceId,
      commandId: request.commandId,
    }, sendBeforeEpochMs));
    return result.kind === "semantic" && result.code === engineInstanceTooLargeCode
      ? { kind: "tooManyOpenSteps", commandId: result.commandId }
      : result;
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
