/**
 * What a person does about an instance as a whole or a step of it that failed. The cancellation of a running instance.
 * Incident operations: the open incident waits of a process, and Retry or Cancel as the kernel's `retryIncident` and
 * `cancelIncidentProcess` commands on the failed effect's occurrence. And the release of a held step, whose work the host
 * could not commit and which the kernel knows nothing of.
 *
 * An operation names the incident by occurrence and generation, and the command carries both: the kernel rejects a
 * generation that is not the open incident's (`incident-generation-stale`) in the same step that would apply the
 * command, so no check here can go stale between a read and the command's arrival. The Workflow judges a release the same
 * way, by the life, the number and the occurrence it names.
 */
import { scriptProtocol } from "@bpmn-lean/kernel";
import { CapacityBound, NotTakenError, PopulationStandCause, capacityCode, scriptFailureReason, workflowClosed, workflowUnknown, type FailingPart, type FailingReason, type InstanceAsk, type PopulationSighting, type PopulationStand, type ReleaseReceipt, type ScriptFailureReason, type UntakenReading, type WaitingRoom, type WaitingSteps } from "@bpmn-lean/temporal-host/host";

import { commandIdentifierRefusal } from "./command-identifier.js";
import { requireWireString, type EngineOccurrenceId } from "./common.js";
import { engineFailedSignal, type EngineFailedSignal } from "./failed-signals.js";
import { engineProcessWorkflowId, reportUnanswered, type EngineHost } from "./host.js";
import {
  ObservedKind,
  closed,
  confirmationLimitMs,
  observeProcess,
  requireOccurrence,
  submitCommand,
  untakenSteps,
  within,
  type EngineCommandResult,
  type EngineHeldStep,
  type EngineHoldId,
  type Observed,
} from "./process-observation.js";
import type { EngineIncidentDetail, EngineIncidentWait, EngineObservationIntegrityError } from "./open-waits.js";
import { engineProcessLocatorWorkflowId, parseEngineProcessLocator, type EngineProcessLocator } from "./process-locator.js";
import { retainedInstanceId } from "./start-dispatch.js";

export enum EngineIncidentObservationStatus {
  Observed = "observed",
  Closed = "closed",
  Unknown = "unknown",
  Unavailable = "unavailable",
  Unreadable = "unreadable",
}

export type EngineIncidentObservationResult =
  | Readonly<{ status: EngineIncidentObservationStatus.Observed; incidents: readonly EngineIncidentWait[]; holds: readonly EngineHeldStep[]; untaken: UntakenReading;
      /** The service steps that start once another one of the instance ended or gave its slot back. */
      waitingForSlot: number;
      /** The due steps that wait until calls of the instance have ended, absent where none does. */
      waitingSteps?: WaitingSteps }>
  | Readonly<{ status: EngineIncidentObservationStatus.Unreadable; cause: EngineObservationIntegrityError }>
  | Readonly<{
      status: EngineIncidentObservationStatus.Closed | EngineIncidentObservationStatus.Unknown |
        EngineIncidentObservationStatus.Unavailable;
    }>;

export type EngineScriptFailure = `${ScriptFailureReason}`;

/** Whether the step of an open incident is a Script, which has no handler and writes nothing outside its Process. */
export function engineIncidentOfScript({ effect }: EngineIncidentDetail): boolean {
  return effect?.protocol === scriptProtocol;
}

/**
 * How the Script of an open incident failed, `null` for any other incident and for a cause that is not the engine's own: a
 * cause can hold what somebody wrote, and none of that is told on.
 */
export function engineScriptFailure(detail: EngineIncidentDetail): EngineScriptFailure | null {
  return engineIncidentOfScript(detail) && detail.cause !== undefined ? scriptFailureReason(detail.cause) : null;
}

export type EngineIncidentObservationRequest = Readonly<{
  host: EngineHost;
  locator: EngineProcessLocator;
  hostingProcessInstanceId: string;
}>;

export enum EngineIncidentOperationKind {
  RetryIncident = "retryIncident",
  CancelIncidentProcess = "cancelIncidentProcess",
}

export type EngineIncidentId = Readonly<{ occurrence: EngineOccurrenceId; generation: number }>;

export type EngineIncidentOperation = Readonly<{
  kind: EngineIncidentOperationKind;
  commandId: string;
  incident: EngineIncidentId;
}>;

export type EngineIncidentOperationRequest = EngineIncidentObservationRequest & Readonly<{ operation: EngineIncidentOperation }>;

/** Everything that wants somebody's attention in one open instance; `nowEpochMs` decides how long a step has waited for a Worker. */
export async function observeEngineProcessIncidents(
  request: EngineIncidentObservationRequest,
  nowEpochMs: number = Date.now(),
): Promise<EngineIncidentObservationResult> {
  return await openIncidents(request.host, await observeProcess(request.host, parseEngineProcessLocator(request.locator), request.hostingProcessInstanceId), nowEpochMs);
}

export async function openIncidents(host: EngineHost, observed: Observed, nowEpochMs: number): Promise<EngineIncidentObservationResult> {
  switch (observed.kind) {
    case ObservedKind.Running: {
      const waitingSteps = lateSteps(observed.snapshot.waitingSteps, nowEpochMs);
      return { status: EngineIncidentObservationStatus.Observed, incidents: observed.waits.incidents, holds: observed.holds,
        untaken: await untakenSteps(host, observed, nowEpochMs), waitingForSlot: observed.snapshot.slots.waiting,
        ...(waitingSteps === undefined ? {} : { waitingSteps }) };
    }
    case ObservedKind.Closed:
      return { status: EngineIncidentObservationStatus.Closed };
    case ObservedKind.Unknown:
      return { status: EngineIncidentObservationStatus.Unknown };
    case ObservedKind.Unavailable:
      return { status: EngineIncidentObservationStatus.Unavailable };
    case ObservedKind.Unreadable:
      return { status: EngineIncidentObservationStatus.Unreadable, cause: observed.cause };
  }
}

/** A step that is due and waits is told once it is this late: what waits for a moment is nothing to act on. */
const waitingToldAfterMs = 60_000;

/**
 * The waiting steps that are late enough to be told. The host tells every one at once, since its answer has no clock of its own.
 * It sorts them by date, so where a listed step is left out, so is every step beyond the list. A date that is no number is not
 * left out, so that whoever reads it tells the steps as not known.
 */
function lateSteps(waiting: WaitingSteps | undefined, nowEpochMs: number): WaitingSteps | undefined {
  if (waiting === undefined) return undefined;
  const [first, ...rest] = waiting.steps.filter(({ dueMs }) => !(nowEpochMs - dueMs < waitingToldAfterMs));
  if (first === undefined) return undefined;
  return { ...waiting, steps: [first, ...rest], moreSteps: rest.length + 1 === waiting.steps.length ? waiting.moreSteps : 0 };
}

/** An instance whose step the engine fails to carry out, five times in a row or more; `sinceEpochMs` is `null` where it is not known since when. */
export type EngineFailingInstance = Readonly<{ processInstanceId: string; reason: FailingReason; sinceEpochMs: number | null }>;

/** One of the engine's own Workflows whose step fails so, by what it is for (`PopulationPart`). */
export type EngineFailingPart = Readonly<{ part: FailingPart["part"]; reason: FailingReason; sinceEpochMs: number | null }>;

/**
 * That Signals of an instance were not brought to everybody they were for (CIB-LIM-0144): to instances that wait on, or to a
 * Process that one would have started. Its thrower was told nothing. `reached` counts everybody that was reached until then, by the
 * Signals thrown before in the same cascade too; how many were left out nobody counted. `processInstanceId` is `null` for an
 * identity too long to remember.
 */
export type EngineCutSignal = Readonly<{ atEpochMs: number; processInstanceId: string | null; reached: number }>;

/** A Message by the version it was sent to, `null` for one sent to every current one, and its ID in the model, `null` for one sent by its name. */
export type EngineToldMessage = Readonly<{ deploymentId: number | null; messageId: string | null }>;

/**
 * How often a Message was refused because an instance did not answer, `processInstanceId` `null` for one that the engine did not
 * start. `answeredEpochMs` tells when the engine got past it, `null` while it did not since the last refusal.
 */
export type EngineUnansweredMessage = EngineToldMessage & Readonly<{
  processInstanceId: string | null;
  refused: number;
  firstEpochMs: number;
  lastEpochMs: number;
  answeredEpochMs: number | null;
}>;

/**
 * One cause. An instance that does not answer the engine is named, `null` for one that the engine did not start, with what the
 * engine wants of it, how many more it knows by now not to answer, and the Message that waits for it, `null` where a
 * Signal, a Timer or a Condition is the cause.
 */
export type EngineStand =
  | Readonly<{ cause: Exclude<PopulationStand["cause"], PopulationStandCause.InstanceSilent>; sinceEpochMs: number | null }>
  | Readonly<{ cause: PopulationStandCause.InstanceSilent; sinceEpochMs: number; asked: InstanceAsk; processInstanceId: string | null; others: number; message: EngineToldMessage | null }>;

/**
 * What the engine says of itself (`PopulationHost.standing`); `known` is false where it gave no answer, and the rest then empty.
 */
export type EngineIngressReading = Readonly<{
  known: boolean;
  /** Why it takes no Message, Signal or new start although none of its steps fails, nothing while it goes on. */
  stands: readonly EngineStand[];
  /** How near it is to stopping each further instance that begins to wait, `null` where it ended or was never created. */
  waiting: WaitingRoom | null;
  /** The newest ones, the oldest of them first. A broadcast from outside is not among them: its answer told its caller. */
  cutSignals: readonly EngineCutSignal[];
  /** The newest causes, the one that was silent longest first, of Signals that instances threw. */
  failedSignals: readonly EngineFailedSignal[];
  /** The Messages refused for an instance that did not answer since `unansweredSinceEpochMs`, `null` where nobody counts them, the newest last. */
  unansweredMessages: readonly EngineUnansweredMessage[];
  unansweredSinceEpochMs: number | null;
}>;

export type EngineFailing = Readonly<{
  instances: readonly EngineFailingInstance[];
  more: boolean;
  /** The engine's own Workflows: while one stands, so does what the instances need of it. */
  engine: Readonly<{ parts: readonly EngineFailingPart[]; more: boolean; ingress: EngineIngressReading }>;
}>;

/**
 * The instances of the engine whose step fails again and again, at most `failingChainsShown` of them, and whether there are
 * more, and beside them the engine's own Workflows in the same state. The engine repeats such a step by itself, and what
 * stands answers nobody meanwhile. An instance that neither the engine nor its population started is left out. That question
 * takes no Worker, and a failure of it is thrown. The population's ingress is asked beside it, which takes one, and its
 * silence takes nothing from the rest.
 */
export async function failingEngineInstances(host: EngineHost): Promise<EngineFailing> {
  const [{ chains, more, population }, ingress] = await Promise.all([host.processes.failing(host.taskQueue), ingressReading(host)]);
  return {
    more,
    instances: chains.flatMap(({ memo, reason, sinceMs }) => {
      const processInstanceId = retainedInstanceId(memo);
      return processInstanceId === null ? [] : [{ processInstanceId, reason, sinceEpochMs: sinceMs }];
    }),
    engine: { more: population.more, parts: population.parts.map(({ part, reason, sinceMs }) => ({ part, reason, sinceEpochMs: sinceMs })), ingress },
  };
}

async function ingressReading(host: EngineHost): Promise<EngineIngressReading> {
  try {
    const { stands, waiting, notices, unanswered } = await host.population.standing();
    return {
      known: true, stands: stands.map(engineStand), waiting,
      cutSignals: notices.cut.map(({ processInstanceId, atMs, reached }) => ({ atEpochMs: atMs, processInstanceId, reached })),
      failedSignals: notices.failed.map(engineFailedSignal),
      unansweredSinceEpochMs: unanswered.sinceMs,
      unansweredMessages: unanswered.messages.map(({ chain, deploymentId, messageId, refused, firstMs, lastMs, answeredMs }) => ({
        processInstanceId: retainedInstanceId(chain.memo), deploymentId, messageId, refused, firstEpochMs: firstMs, lastEpochMs: lastMs, answeredEpochMs: answeredMs,
      })),
    };
  } catch (error) {
    reportUnanswered(host, error);
    return { known: false, stands: [], waiting: null, cutSignals: [], failedSignals: [], unansweredMessages: [], unansweredSinceEpochMs: null };
  }
}

function engineStand(stand: PopulationStand): EngineStand {
  if (stand.cause !== PopulationStandCause.InstanceSilent) return { cause: stand.cause, sinceEpochMs: stand.sinceMs };
  const { cause, sinceMs, asked, chain, others, message } = stand;
  return { cause, sinceEpochMs: sinceMs, asked, processInstanceId: retainedInstanceId(chain.memo), others, message };
}

/**
 * Which population the engine's address leads to, told by the server alone, so that a wrong address, another Namespace and an
 * emptied server show (`PopulationHost.sighting`). What gives no answer is thrown.
 */
export function engineSighting(host: EngineHost): Promise<PopulationSighting> {
  return host.population.sighting();
}

/** For how long the engine can still tell the steps of a section of an instance that ended, `null` where it does not say. */
export function engineHistoryRetentionMs(host: EngineHost): Promise<number | null> {
  return host.processes.retentionMs();
}

/** Submits Retry or Cancel for the named incident generation; the kernel decides whether it is still open (`submitCommand`). */
export async function submitEngineIncidentOperation(request: EngineIncidentOperationRequest, sendBeforeEpochMs: number):
  Promise<EngineCommandResult> {
  const locator = parseEngineProcessLocator(request.locator);
  const commandId = requireWireString(request.operation.commandId, "commandId");
  const occurrence = requireOccurrence(request.operation.incident.occurrence, "incident.occurrence");
  const generation = request.operation.incident.generation;
  if (!Number.isSafeInteger(generation) || generation < 1) throw new RangeError("incident.generation must be a positive safe integer");
  return submitCommand(request.host, locator, request.hostingProcessInstanceId,
    { kind: "command", commandId, occurrence, action: { kind: request.operation.kind, generation } }, sendBeforeEpochMs);
}

/** The refusal code of `cancelEngineProcess` for an instance in which too much is open to publish its end at once. */
export const engineInstanceTooLargeCode = capacityCode(CapacityBound.PublicationBatch);

export type EngineProcessCancellationRequest = EngineIncidentObservationRequest & Readonly<{ commandId: string }>;

/**
 * Ends the running instance the locator addresses, with everything open in it and in the instances it called, whether it
 * has an incident or not. A called instance answers `processUnknown`: it cannot be ended alone, and ending its root ends
 * everything in it. What handlers did stays done, and Signals thrown before are still delivered. An instance whose open
 * work is too much for one publication is refused as `engineInstanceTooLargeCode` and left as it was: complete some of
 * its open steps, then cancel it again. A lost answer is thrown, never told as a refusal, and the same request sent again
 * gets the first answer. From `sendBeforeEpochMs` on nothing is sent any more (`submitCommand`).
 */
export async function cancelEngineProcess(request: EngineProcessCancellationRequest, sendBeforeEpochMs: number): Promise<EngineCommandResult> {
  const { host, hostingProcessInstanceId: processInstanceId } = request;
  const commandId = requireWireString(request.commandId, "commandId");
  // The form CIB's REST interface sends, and the only one the kernel takes (CIB-EXT-0077).
  return submitCommand(host, parseEngineProcessLocator(request.locator), processInstanceId,
    { kind: "cancelInstance", commandId, processInstanceId, externallyTerminated: true }, sendBeforeEpochMs);
}

export type EngineHoldReleaseRequest = EngineIncidentObservationRequest & Readonly<{ commandId: string; hold: EngineHoldId }>;

/**
 * What became of a release: its receipt, `released` once it used the permission and `over` when no such hold was there to
 * use; the instance having ended, that address holding no such instance, or the chain having no room at that moment, each
 * as `EngineCommandResult` tells it of a command; or the chain's refusal of the request itself, which used nothing.
 */
export type EngineHoldReleaseResult =
  | ReleaseReceipt
  | Extract<EngineCommandResult, { kind: "processClosed" | "processUnknown" | "notTaken" }>
  | Readonly<{ kind: "refused"; commandId: string; code: string }>;

/**
 * Permits one more attempt of the held step `request.hold`, and says nothing of what the attempt will do: a step that fails
 * the same way is held again, under another number. Sent again under its command identifier it is one release and told its
 * first receipt, for as long as the chain remembers it (`submitCommand`). A lost answer is thrown and never told as a
 * refusal. From `sendBeforeEpochMs` on nothing is sent any more; `Infinity` for a caller nobody takes over from (`submitCommand`).
 */
export async function releaseEngineHold(request: EngineHoldReleaseRequest, sendBeforeEpochMs: number): Promise<EngineHoldReleaseResult> {
  const { host, hostingProcessInstanceId: processInstanceId, hold } = request;
  const workflowId = engineProcessLocatorWorkflowId(parseEngineProcessLocator(request.locator));
  const commandId = requireWireString(request.commandId, "commandId");
  const life = requireWireString(hold.life, "hold.life");
  const occurrence = requireOccurrence(hold.occurrence, "hold.occurrence");
  if (!Number.isSafeInteger(hold.number) || hold.number < 1) throw new RangeError("hold.number must be a positive safe integer");
  const unknown = { kind: "processUnknown", commandId, processInstanceId } as const;
  if (workflowId !== engineProcessWorkflowId(host.population.population, processInstanceId)) return unknown;
  const refusal = commandIdentifierRefusal(commandId);
  if (refusal !== null) return { kind: "refused", commandId, code: refusal.code };
  let answer;
  try {
    answer = await host.processes.release(workflowId, { life, number: hold.number, occurrence, commandId }, sendBeforeEpochMs);
  } catch (error) {
    if (error instanceof NotTakenError) return { kind: "notTaken", commandId, code: error.code };
    throw error;
  }
  if (answer.kind !== "refused") return answer;
  switch (answer.code) {
    case workflowClosed: return closed(host, workflowId, commandId, processInstanceId);
    case workflowUnknown: return unknown;
    default: return { kind: "refused", commandId, code: answer.code };
  }
}
