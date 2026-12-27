/**
 * Timer Start Schedules: one Temporal Schedule per platform Schedule fires one occurrence of the selected root Timer
 * start of a registered definition version through the population, whose kernel decides whether it starts an instance
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)). The occurrence is named by its
 * due instant, which must be one of the kernel's occurrences counted from the deployment's deploy time
 * (`timer-occurrence-unknown`). Creating a Schedule afresh recompiles the stored bytes and needs the compiled program to
 * be the registered one. A Schedule once reserved fires the registered program whatever the engine compiles later, so
 * recovering, reading and pausing it compile nothing: they compare the stored Schedule with the version's registration,
 * whose program digest its memo's intent carries.
 *
 * A Schedule whose action ran reports the firing's verdict: the instance it started under the kernel-derived identity,
 * or the kernel's refusal (a redeploy supersedes the deployment, `timer-start-superseded`; another firing consumed the
 * occurrence, `timer-start-occurrence-consumed`). From the action's start until the firing answers, the Schedule is
 * `firing`.
 */
import { timerInstanceId } from "@bpmn-lean/kernel";
import {
  SchedulePhase,
  ScheduleCreation,
  assessSchedule,
  canonicalJson,
  timerFiringWorkflowId,
  timerFiringWorkflowType,
  type CommandAnswer,
  type ExpectedSchedule,
  type TimerFiringArgs,
} from "@bpmn-lean/temporal-host/host";

import {
  member,
  requireWireString,
  sha256Hex,
  type EngineDefinitionIdentity,
  type EngineFailure,
  type EngineSourceOverlayIdentity,
  type JsonValue,
} from "./common.js";
import { engineDeployment, type EngineRegisteredDeployment } from "./definition-deployment.js";
import {
  EngineDefinitionScheduleIntegrityCode,
  occurrenceAt,
  prepareTimerStart,
  type EngineTimerStartDefinitionRequest,
  type TimerStartRefusal,
} from "./definition-timer-occurrences.js";
import { engineHostConfig, type EngineHost } from "./host.js";
import { engineProcessLocatorForCanonicalProcess, type EngineProcessLocator } from "./process-locator.js";

export const engineTimerStartProtocol = "bpmn-kernel-timer-start";

export enum EngineDefinitionScheduleStatus {
  Pending = "pending",
  /** The action ran and its firing has not been answered yet. */
  Firing = "firing",
  Started = "started",
  /** The action ran and the population refused the occurrence with the kernel's code; no instance started. */
  Refused = "refused",
  Missed = "missed",
  Rejected = "rejected",
  IntegrityFailure = "integrityFailure",
}

export type EngineDefinitionScheduleBindingRequest = EngineTimerStartDefinitionRequest & Readonly<{
  scheduleId: string;
  /** The occurrence's due instant: one of the selected Timer start's occurrences (`listEngineTimerStartOccurrences`). */
  dueAtEpochMs: number;
}>;

/** A Schedule already reserved, named by what the platform stored of it: its version, start event and due instant. */
export type EngineStoredDefinitionScheduleRequest = Readonly<{
  host: EngineHost;
  expectedProcessId: string;
  /** The deployed version the platform stored the definition under. */
  version: number;
  expectedSha256: string;
  profile: Readonly<{ id: string }>;
  sourceOverlay?: EngineSourceOverlayIdentity | null;
  timerStart: Readonly<{ startEventId: string }>;
  scheduleId: string;
  dueAtEpochMs: number;
}>;

export type EngineReservedDefinitionScheduleRequest = EngineStoredDefinitionScheduleRequest & Readonly<{
  /** The instance identity the reservation holds, as `listEngineTimerStartOccurrences` reported it. */
  processInstanceId: string;
}>;

export type EngineDefinitionScheduleResult =
  | Readonly<{ status: EngineDefinitionScheduleStatus.Pending | EngineDefinitionScheduleStatus.Firing; paused: boolean }>
  | Readonly<{
      status: EngineDefinitionScheduleStatus.Started;
      paused: boolean;
      /** The kernel's identity of the started instance (`timer:…`). */
      processInstanceId: string;
      locator: EngineProcessLocator;
    }>
  | Readonly<{ status: EngineDefinitionScheduleStatus.Refused; paused: boolean; failure: EngineFailure }>
  | Readonly<{ status: EngineDefinitionScheduleStatus.Missed; paused: boolean }>
  | Readonly<{
      status: EngineDefinitionScheduleStatus.Rejected | EngineDefinitionScheduleStatus.IntegrityFailure;
      failure: EngineFailure;
    }>;

export type EngineDefinitionScheduleAddressRequest = Readonly<{ host: EngineHost; scheduleId: string }>;

/** Creates the Schedule, or finds the one already created under its identifier, and reports its phase. */
export async function createBpmnDefinitionSchedule(
  request: EngineDefinitionScheduleBindingRequest,
): Promise<EngineDefinitionScheduleResult> {
  const { host } = request;
  const scheduleId = requireWireString(request.scheduleId, "scheduleId");
  const dueAtEpochMs = requireInstant(request.dueAtEpochMs);
  const prepared = await prepareTimerStart(request);
  if ("refusal" in prepared) return refused(prepared);
  const occurrence = occurrenceAt(prepared, dueAtEpochMs);
  if ("code" in occurrence) return { status: EngineDefinitionScheduleStatus.Rejected, failure: occurrence };
  return createOrCompare(host, expectSchedule(
    host, scheduleId, prepared.compiled.compilation.definition, prepared.deployment, prepared.startEventId, dueAtEpochMs));
}

/**
 * Creates the Schedule a reservation was made for, or finds it already created, after an interruption between the two.
 * It computes no occurrence: a reservation holds the instance identity of an occurrence the registered program listed,
 * so a due instant, start event or registration that does not give this identity is not the reserved one, and nothing is
 * created.
 */
export async function recoverBpmnDefinitionSchedule(
  request: EngineReservedDefinitionScheduleRequest,
): Promise<EngineDefinitionScheduleResult> {
  const { host } = request;
  const processInstanceId = requireWireString(request.processInstanceId, "processInstanceId");
  const reserved = await storedSchedule(request);
  if ("status" in reserved) return reserved;
  const { deploymentId, startEvent, dueMs } = reserved.firing;
  if (timerInstanceId(deploymentId, startEvent, dueMs) !== processInstanceId) {
    return integrityFailure(EngineDefinitionScheduleIntegrityCode.OccurrenceDrift,
      "The reserved instance identity is not the one the version's registration gives the start event and due instant, so " +
      "no Schedule was created for it. One created earlier was left as it is and can still fire.");
  }
  return createOrCompare(host, reserved);
}

export async function inspectBpmnDefinitionSchedule(
  request: EngineStoredDefinitionScheduleRequest,
): Promise<EngineDefinitionScheduleResult> {
  const { host } = request;
  const stored = await storedSchedule(request);
  return "status" in stored ? stored : inspect(host, stored, false);
}

/** Pauses the Schedule once its immutable part is the expected one, so that no other Schedule is ever paused. */
export async function pauseBpmnDefinitionSchedule(
  request: EngineStoredDefinitionScheduleRequest,
): Promise<EngineDefinitionScheduleResult> {
  const { host } = request;
  const stored = await storedSchedule(request);
  if ("status" in stored) return stored;
  const found = await host.schedules.describe(stored.expected.scheduleId);
  if (found === null) return scheduleMissing();
  const assessment = assessSchedule(found, stored.expected);
  if (assessment.phase === SchedulePhase.Drift) {
    return integrityFailure(EngineDefinitionScheduleIntegrityCode.ScheduleDrift,
      `${assessment.evidence} The Schedule was not paused and can still fire.`);
  }
  await host.schedules.pause(stored.expected.scheduleId);
  return inspect(host, stored, true);
}

export function deleteBpmnDefinitionSchedule(request: EngineDefinitionScheduleAddressRequest): Promise<void> {
  return request.host.schedules.delete(requireWireString(request.scheduleId, "scheduleId"));
}

type PreparedSchedule = Readonly<{ firing: TimerFiringArgs; expected: ExpectedSchedule }>;

/** The Schedule the version's registration and the stored occurrence determine, whatever the stored bytes compile to now. */
async function storedSchedule(request: EngineStoredDefinitionScheduleRequest):
  Promise<PreparedSchedule | EngineDefinitionScheduleResult> {
  const { host } = request;
  const scheduleId = requireWireString(request.scheduleId, "scheduleId");
  const dueAtEpochMs = requireInstant(request.dueAtEpochMs);
  const startEventId = requireWireString(request.timerStart.startEventId, "timerStart.startEventId");
  const overlay = request.sourceOverlay ?? null;
  const definition: EngineDefinitionIdentity = {
    ref: {
      definitionKey: requireWireString(request.expectedProcessId, "expectedProcessId"),
      version: request.version,
      sha256: requireWireString(request.expectedSha256, "expectedSha256"),
    },
    profile: requireWireString(request.profile.id, "profile.id"),
    sourceOverlay: overlay === null ? null : { id: overlay.id, sha256: overlay.sha256 },
  };
  const deployment = await engineDeployment(host, definition);
  if ("code" in deployment) {
    return { status: EngineDefinitionScheduleStatus.Rejected, failure: {
      code: deployment.code,
      evidence: "No population registration holds the Schedule's definition version, so there is nothing to compare the " +
        "Schedule with. It was left as it is and can still fire.",
    } };
  }
  return expectSchedule(host, scheduleId, definition, deployment, startEventId, dueAtEpochMs);
}

/** The one Schedule that fires the occurrence of `startEventId` due at `dueAtEpochMs` under `deployment`. */
function expectSchedule(host: EngineHost, scheduleId: string, definition: EngineDefinitionIdentity,
  deployment: EngineRegisteredDeployment, startEventId: string, dueAtEpochMs: number): PreparedSchedule {
  const firing: TimerFiringArgs = {
    population: host.population.population,
    config: engineHostConfig(host),
    deploymentId: deployment.deploymentId,
    startEvent: startEventId,
    dueMs: dueAtEpochMs,
  };
  const workflowIdBase = timerFiringWorkflowId(firing.population, firing.deploymentId, firing.startEvent, firing.dueMs);
  const content = {
    protocol: engineTimerStartProtocol,
    workflowIdBase,
    workflowType: timerFiringWorkflowType,
    taskQueue: host.taskQueue,
    definition,
    programSha256: deployment.programSha256,
    firing,
  };
  return {
    firing,
    expected: {
      scheduleId,
      dueAtEpochMs,
      workflowIdBase,
      taskQueue: host.taskQueue,
      memo: {
        intent: { protocol: engineTimerStartProtocol, intentSha256: sha256Hex(canonicalJson(content)) },
        definition: definition as unknown as JsonValue,
      },
    },
  };
}

function requireInstant(dueAtEpochMs: number): number {
  if (!Number.isSafeInteger(dueAtEpochMs) || dueAtEpochMs < 0) throw new RangeError("dueAtEpochMs must be a non-negative safe integer");
  return dueAtEpochMs;
}

async function createOrCompare(host: EngineHost, prepared: PreparedSchedule): Promise<EngineDefinitionScheduleResult> {
  const created = await host.schedules.create({
    scheduleId: prepared.expected.scheduleId,
    firing: prepared.firing,
    memo: prepared.expected.memo,
  });
  switch (created) {
    case ScheduleCreation.Created:
    case ScheduleCreation.AlreadyExists:
      return inspect(host, prepared, false);
  }
}

async function inspect(host: EngineHost, prepared: PreparedSchedule, expectedPaused: boolean): Promise<EngineDefinitionScheduleResult> {
  const stored = await host.schedules.describe(prepared.expected.scheduleId);
  if (stored === null) return scheduleMissing();
  const assessment = assessSchedule(stored, prepared.expected);
  switch (assessment.phase) {
    case SchedulePhase.Drift:
      return integrityFailure(EngineDefinitionScheduleIntegrityCode.ScheduleDrift, assessment.evidence);
    case SchedulePhase.InvalidPhase:
      return integrityFailure(EngineDefinitionScheduleIntegrityCode.InvalidSchedulePhase, assessment.evidence);
    case SchedulePhase.Pending:
    case SchedulePhase.Firing:
    case SchedulePhase.Started:
    case SchedulePhase.Missed:
      break;
  }
  if (assessment.paused !== expectedPaused) {
    return integrityFailure(EngineDefinitionScheduleIntegrityCode.InvalidSchedulePhase,
      `The Schedule's paused state was not ${String(expectedPaused)}.`);
  }
  const paused = assessment.paused;
  switch (assessment.phase) {
    case SchedulePhase.Pending:
      return { status: EngineDefinitionScheduleStatus.Pending, paused };
    case SchedulePhase.Firing:
      return { status: EngineDefinitionScheduleStatus.Firing, paused };
    case SchedulePhase.Missed:
      return { status: EngineDefinitionScheduleStatus.Missed, paused };
    case SchedulePhase.Started: {
      const outcome = await host.schedules.firing(assessment.workflowId);
      if (outcome === null) {
        return integrityFailure(EngineDefinitionScheduleIntegrityCode.FiringUnanswered, "No firing Workflow of the action is retained.");
      }
      switch (outcome.kind) {
        case "running":
          return { status: EngineDefinitionScheduleStatus.Firing, paused };
        case "failed":
          return integrityFailure(EngineDefinitionScheduleIntegrityCode.FiringUnanswered, outcome.evidence);
        case "answered":
          return fired(host.population.population, outcome.answer, paused);
      }
    }
  }
}

/** The firing's verdict: the root start entry of a committed fan-out, its failure, or the command's rejection. */
function fired(population: string, answer: CommandAnswer, paused: boolean): EngineDefinitionScheduleResult {
  const resolution = answer.resolution;
  const code = (json: unknown): string | null => {
    const value = member(json, "code");
    return typeof value === "string" ? value : null;
  };
  switch (member(resolution, "kind")) {
    case "rejected": {
      const rejection = code(resolution);
      if (rejection === null) break;
      return { status: EngineDefinitionScheduleStatus.Refused, paused, failure: { code: rejection, evidence: "The population refused the occurrence." } };
    }
    case "fanOut": {
      const entries = member(resolution, "entries");
      const entry: unknown = Array.isArray(entries) ? entries[0] : undefined;
      const instanceId = member(entry, "instanceId");
      if (member(entry, "kind") === "started" && typeof instanceId === "string") {
        return {
          status: EngineDefinitionScheduleStatus.Started,
          paused,
          processInstanceId: instanceId,
          locator: engineProcessLocatorForCanonicalProcess(population, instanceId),
        };
      }
      const failure = code(entry);
      if (member(entry, "kind") === "failed" && failure !== null) {
        return { status: EngineDefinitionScheduleStatus.Refused, paused, failure: { code: failure, evidence: "The occurrence's start failed." } };
      }
      break;
    }
  }
  return integrityFailure(EngineDefinitionScheduleIntegrityCode.FiringAnswerInvalid, "The firing's answer is no Timer start resolution.");
}

function refused(prepared: TimerStartRefusal): EngineDefinitionScheduleResult {
  return {
    status: prepared.refusal === "rejected" ? EngineDefinitionScheduleStatus.Rejected : EngineDefinitionScheduleStatus.IntegrityFailure,
    failure: prepared.failure,
  };
}

function scheduleMissing(): EngineDefinitionScheduleResult {
  return integrityFailure(EngineDefinitionScheduleIntegrityCode.ScheduleMissing, "No Temporal Schedule holds the identifier.");
}

function integrityFailure(code: EngineDefinitionScheduleIntegrityCode, evidence: string): EngineDefinitionScheduleResult {
  return { status: EngineDefinitionScheduleStatus.IntegrityFailure, failure: { code, evidence } };
}
