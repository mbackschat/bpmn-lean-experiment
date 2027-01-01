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
 * or, where no instance of the occurrence is found, the kernel's refusal (a redeploy supersedes the deployment,
 * `timer-start-superseded`; another firing consumed the occurrence, `timer-start-occurrence-consumed`). From the action's start until the firing answers, the Schedule is
 * `firing`. An occurrence has one firing, whichever of its Schedules Temporal let begin it, so one that names none is told
 * by that firing as well (`occurrenceOutcome`).
 */
import { timerInstanceId } from "@bpmn-lean/kernel";
import {
  ScheduleHold,
  SchedulePhase,
  assessSchedule,
  canonicalJson,
  deploymentLostCode,
  isForeignSchedule,
  scheduleHold,
  sendingBefore,
  timerCommandId,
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
import { engineHostRefusal } from "./definition.js";
import { engineDeployment, registeredProgram, type EngineRegisteredDeployment } from "./definition-deployment.js";
import {
  EngineDefinitionScheduleIntegrityCode,
  occurrenceAt,
  prepareTimerStart,
  type EngineTimerStartDefinitionRequest,
  type TimerStartRefusal,
} from "./definition-timer-occurrences.js";
import { engineHostConfig, type EngineHost } from "./host.js";
import { EngineStartDescriptionStatus, populationInstanceStart } from "./start-dispatch.js";
import { engineProcessLocatorForCanonicalProcess, type EngineProcessLocator } from "./process-locator.js";

export const engineTimerStartProtocol = "bpmn-kernel-timer-start";

export enum EngineDefinitionScheduleStatus {
  Pending = "pending",
  /** The action ran and its firing has not been answered yet. */
  Firing = "firing",
  Started = "started",
  /** The action ran and the population refused the occurrence with the kernel's code; no instance started. */
  Refused = "refused",
  /** The service passed the action instant without starting anything, nothing is left to fire, and no instance of the occurrence is known. */
  Missed = "missed",
  /** The deployment does not serve now what the registered program needs, so nothing was created; it may serve it again. */
  Unserved = "unserved",
  /** Nothing Temporal still holds tells whether the occurrence fired, and no instance of it is retained. */
  OutcomeUnknown = "outcomeUnknown",
  Rejected = "rejected",
  IntegrityFailure = "integrityFailure",
}

export type EngineDefinitionScheduleBindingRequest = EngineTimerStartDefinitionRequest & Readonly<{
  scheduleId: string;
  /** The occurrence's due instant: one of the selected Timer start's occurrences (`listEngineTimerStartOccurrences`). */
  dueAtEpochMs: number;
}>;

/**
 * A Schedule already reserved, named by what the platform stored of it: its version, start event and due instant, and the
 * identity of the instance the occurrence starts.
 */
export type EngineReservedDefinitionScheduleRequest = Readonly<{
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
      status: EngineDefinitionScheduleStatus.Unserved | EngineDefinitionScheduleStatus.OutcomeUnknown |
        EngineDefinitionScheduleStatus.Rejected | EngineDefinitionScheduleStatus.IntegrityFailure;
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
  return createServed(host, expectSchedule(
    host, scheduleId, prepared.compiled.compilation.definition, prepared.deployment, prepared.startEventId, dueAtEpochMs));
}

/**
 * Creates the Schedule a reservation was made for, or finds it already created, after an interruption between the two.
 * It computes no occurrence (`storedSchedule` checks the reserved one).
 */
export async function recoverBpmnDefinitionSchedule(
  request: EngineReservedDefinitionScheduleRequest,
): Promise<EngineDefinitionScheduleResult> {
  const { host } = request;
  const reserved = await storedSchedule(request);
  if ("status" in reserved) return reserved;
  return createServed(host, reserved);
}

/**
 * Creates a missing Schedule only while its deployment can be read and this one serves what the registered program needs.
 * An existing one is read whatever became of either, and never created again: one gone by the time it is read was deleted
 * on purpose, and is reported missing (`temporalScheduleMissing`) unless the occurrence's firing or its instance tells more.
 */
async function createServed(host: EngineHost, schedule: PreparedSchedule): Promise<EngineDefinitionScheduleResult> {
  if (await host.schedules.describe(schedule.expected.scheduleId) === null) {
    const refusal = await unservedProgram(host, schedule.firing.deploymentId);
    if (refusal !== null) return refusal;
    await create(host, schedule, false);
  }
  return inspect(host, schedule, false);
}

/**
 * Stops the Schedule of a reservation whose create was never answered. A missing one is created paused: it fires nothing,
 * and its identifier refuses a create of the reservation that is still under way somewhere (`deleteBpmnDefinitionSchedule`
 * keeps it as long as one could still fire). It therefore needs nothing from the deployment.
 */
export async function holdBpmnDefinitionSchedule(
  request: EngineReservedDefinitionScheduleRequest,
): Promise<EngineDefinitionScheduleResult> {
  const { host } = request;
  const reserved = await storedSchedule(request);
  if ("status" in reserved) return reserved;
  await create(host, reserved, true);
  return pause(host, reserved);
}

export async function inspectBpmnDefinitionSchedule(
  request: EngineReservedDefinitionScheduleRequest,
): Promise<EngineDefinitionScheduleResult> {
  const { host } = request;
  const stored = await storedSchedule(request);
  return "status" in stored ? stored : inspect(host, stored, false);
}

/**
 * Pauses the Schedule once its immutable part is the expected one, so that no other Schedule is ever paused. One already
 * paused is the answer of an earlier call that was lost.
 */
export async function pauseBpmnDefinitionSchedule(
  request: EngineReservedDefinitionScheduleRequest,
): Promise<EngineDefinitionScheduleResult> {
  const { host } = request;
  const stored = await storedSchedule(request);
  return "status" in stored ? stored : pause(host, stored);
}

async function pause(host: EngineHost, stored: PreparedSchedule): Promise<EngineDefinitionScheduleResult> {
  const found = await host.schedules.describe(stored.expected.scheduleId);
  if (found === null) return inspect(host, stored, true);
  const assessment = assessSchedule(found, stored.expected);
  if (assessment.phase === SchedulePhase.Foreign) return scheduleIdTaken();
  if (assessment.phase === SchedulePhase.Drift) {
    return integrityFailure(EngineDefinitionScheduleIntegrityCode.ScheduleDrift,
      `${assessment.evidence} The Schedule was not paused and can still fire.`);
  }
  if (!found.paused) await host.schedules.pause(stored.expected.scheduleId);
  return inspect(host, stored, true);
}

/**
 * Deletes a Schedule that is no longer needed, and answers whether it is gone. A stopped Schedule whose action instant the
 * service has not passed is kept: a create of the same reservation may still be under way, and only the taken identifier
 * keeps it from making a Schedule that fires. It is asked for only once nobody needs the Schedule, perhaps by the caller
 * whose create ended with its time and which alone knows of it, so it has no time, whatever time its caller has.
 *
 * One of another installation counts as gone and is left alone: it took the identifier after ours was deleted, and a
 * clean-up that is repeated would else delete a start that somebody there still waits for. A Schedule that cannot be read
 * fails the call, so nothing is deleted unseen.
 */
export async function deleteBpmnDefinitionSchedule(request: EngineDefinitionScheduleAddressRequest): Promise<boolean> {
  return await sendingBefore(Infinity, () => deleteSchedule(request));
}

async function deleteSchedule(request: EngineDefinitionScheduleAddressRequest): Promise<boolean> {
  const { schedules, taskQueue } = request.host;
  const scheduleId = requireWireString(request.scheduleId, "scheduleId");
  /** `null` when a Schedule of another installation stands under the identifier. */
  const held = async (): Promise<ScheduleHold | null> => {
    const stored = await schedules.describe(scheduleId);
    if (stored === null) return ScheduleHold.None;
    return isForeignSchedule(stored, taskQueue) ? null : scheduleHold(stored);
  };
  let hold = await held();
  if (hold === ScheduleHold.Unprocessed) {
    await schedules.pause(scheduleId);
    hold = await held();
  }
  if (hold === null) return true;
  if (hold !== ScheduleHold.None) return false;
  await schedules.delete(scheduleId);
  return true;
}

type PreparedSchedule = Readonly<{ firing: TimerFiringArgs; expected: ExpectedSchedule }>;

/**
 * The Schedule the version's registration and the stored occurrence determine, whatever the stored bytes compile to now.
 * A reservation holds the instance identity of an occurrence the registered program listed, so a due instant, start event
 * or registration that does not give this identity is not the reserved one, and no Schedule is created, read or stopped.
 */
async function storedSchedule(request: EngineReservedDefinitionScheduleRequest):
  Promise<PreparedSchedule | EngineDefinitionScheduleResult> {
  const { host } = request;
  const scheduleId = requireWireString(request.scheduleId, "scheduleId");
  const dueAtEpochMs = requireInstant(request.dueAtEpochMs);
  const startEventId = requireWireString(request.timerStart.startEventId, "timerStart.startEventId");
  const processInstanceId = requireWireString(request.processInstanceId, "processInstanceId");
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
  if (timerInstanceId(deployment.deploymentId, startEventId, dueAtEpochMs) !== processInstanceId) {
    return integrityFailure(EngineDefinitionScheduleIntegrityCode.OccurrenceDrift,
      "The reserved instance identity is not the one the version's registration gives the start event and due instant, so " +
      "nothing was done for it. A Schedule created earlier was left as it is and can still fire.");
  }
  return expectSchedule(host, scheduleId, definition, deployment, startEventId, dueAtEpochMs);
}

/** Why the deployment may not host the program `deploymentId` registered, or `null`. */
async function unservedProgram(host: EngineHost, deploymentId: number): Promise<EngineDefinitionScheduleResult | null> {
  const registered = await registeredProgram(host, deploymentId);
  if (registered === null) {
    return { status: EngineDefinitionScheduleStatus.Rejected, failure: { code: deploymentLostCode,
      evidence: "The registered deployment can no longer be asked for its program, because Temporal no longer holds its Workflow or " +
        "holds it closed in a state that answers nothing. The occurrence could start nothing, so no Schedule was created. " +
        "Deploy the document again and create the Schedule for the new version.",
    } };
  }
  const code = engineHostRefusal(registered.requirements, host.served);
  return code === null ? null : { status: EngineDefinitionScheduleStatus.Unserved, failure: {
    code, evidence: `The deployment does not serve what the registered program requires (${code}), so no Schedule was created.`,
  } };
}

/** The one Schedule that fires the occurrence of `startEventId` due at `dueAtEpochMs` under `deployment`. */
function expectSchedule(host: EngineHost, scheduleId: string, definition: EngineDefinitionIdentity,
  deployment: EngineRegisteredDeployment, startEventId: string, dueAtEpochMs: number): PreparedSchedule {
  const firing: TimerFiringArgs = {
    population: host.population.population,
    config: engineHostConfig,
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

/** Creates the Schedule unless its identifier is taken; either way the caller compares the one that is there. */
async function create(host: EngineHost, prepared: PreparedSchedule, paused: boolean): Promise<void> {
  await host.schedules.create({
    scheduleId: prepared.expected.scheduleId,
    firing: prepared.firing,
    memo: prepared.expected.memo,
    paused,
  });
}

async function inspect(host: EngineHost, prepared: PreparedSchedule, paused: boolean): Promise<EngineDefinitionScheduleResult> {
  const stored = await host.schedules.describe(prepared.expected.scheduleId);
  if (stored === null) return await occurrenceOutcome(host, prepared, paused) ?? scheduleMissing();
  const assessment = assessSchedule(stored, prepared.expected);
  switch (assessment.phase) {
    case SchedulePhase.Foreign:
      return scheduleIdTaken();
    case SchedulePhase.Drift:
      return integrityFailure(EngineDefinitionScheduleIntegrityCode.ScheduleDrift, assessment.evidence);
    case SchedulePhase.InvalidPhase:
      return integrityFailure(EngineDefinitionScheduleIntegrityCode.InvalidSchedulePhase, assessment.evidence);
    case SchedulePhase.Unrecorded:
      return await occurrenceOutcome(host, prepared, paused) ??
        integrityFailure(EngineDefinitionScheduleIntegrityCode.InvalidSchedulePhase, assessment.evidence);
    case SchedulePhase.Pending:
    case SchedulePhase.Firing:
    case SchedulePhase.Started:
    case SchedulePhase.Missed:
    case SchedulePhase.Lapsed:
    case SchedulePhase.Unwitnessed:
      break;
  }
  // Temporal pauses a Schedule whose firing failed (`pauseOnFailure`), so a pause says nothing against an action it took.
  if (assessment.phase !== SchedulePhase.Started && assessment.paused !== paused) {
    return integrityFailure(EngineDefinitionScheduleIntegrityCode.InvalidSchedulePhase,
      `The Schedule's paused state was not ${String(paused)}.`);
  }
  switch (assessment.phase) {
    case SchedulePhase.Pending:
      return { status: EngineDefinitionScheduleStatus.Pending, paused };
    case SchedulePhase.Firing:
      return { status: EngineDefinitionScheduleStatus.Firing, paused };
    case SchedulePhase.Missed:
      return await missed(host, prepared, paused);
    case SchedulePhase.Lapsed:
      // Paused across its instant, the action was never missed: the Schedule was stopped before it could fire.
      return paused ? { status: EngineDefinitionScheduleStatus.Pending, paused } : await missed(host, prepared, paused);
    case SchedulePhase.Unwitnessed:
      return await occurrenceOutcome(host, prepared, paused) ?? outcomeUnknown(EngineDefinitionScheduleIntegrityCode.FiringUnwitnessed,
        "The Schedule was created after Temporal may have forgotten an earlier one of its identifier, and neither an answer " +
        "of the occurrence's firing nor an instance of it is retained, so nothing tells whether it fired.");
    case SchedulePhase.Started: {
      const outcome = await host.schedules.firing(assessment.workflowId);
      if (outcome === null) {
        return await startedInstance(host, prepared, paused) ?? outcomeUnknown(EngineDefinitionScheduleIntegrityCode.FiringUnanswered, "No firing Workflow of the action is retained.");
      }
      switch (outcome.kind) {
        case "running":
          return { status: EngineDefinitionScheduleStatus.Firing, paused };
        case "failed":
          return await startedInstance(host, prepared, paused) ?? outcomeUnknown(EngineDefinitionScheduleIntegrityCode.FiringFailed, outcome.evidence);
        case "answered":
          return await answered(host, prepared, paused, outcome.answer);
      }
    }
  }
}

/** Another Schedule of the occurrence may fire it still, and that one or the version's own timer may have begun the instance that this one did not. */
const missed = async (host: EngineHost, prepared: PreparedSchedule, paused: boolean): Promise<EngineDefinitionScheduleResult> =>
  await occurrenceOutcome(host, prepared, paused) ?? { status: EngineDefinitionScheduleStatus.Missed, paused };

/**
 * What became of an occurrence whose own Schedule names no firing Workflow: what the one firing Workflow of the occurrence
 * answers, and without an answer what the occurrence's instance tells. `null` when neither says anything. A read that Temporal
 * does not answer fails the call, so nothing is concluded from it.
 */
async function occurrenceOutcome(host: EngineHost, prepared: PreparedSchedule, paused: boolean): Promise<EngineDefinitionScheduleResult | null> {
  const outcome = await host.schedules.firing(timerCommandId(prepared.firing, prepared.firing.dueMs));
  switch (outcome?.kind) {
    case "running":
      return { status: EngineDefinitionScheduleStatus.Firing, paused };
    case "answered": {
      const told = await answered(host, prepared, paused, outcome.answer);
      if (told.status !== EngineDefinitionScheduleStatus.IntegrityFailure) return told;
      break;
    }
    case "failed":
    case undefined:
      break;
  }
  return await startedInstance(host, prepared, paused);
}

/**
 * The firing's verdict, where the occurrence's instance comes before a refusal: a refusal speaks of one command and stands for
 * good, and another command can have begun the instance, as an active timer's does after `timer-not-due` (`commandOf` in
 * `packages/temporal-host/src/timer-driver.ts`).
 */
async function answered(host: EngineHost, prepared: PreparedSchedule, paused: boolean, answer: CommandAnswer): Promise<EngineDefinitionScheduleResult> {
  const told = fired(host.population.population, answer, paused);
  return told.status === EngineDefinitionScheduleStatus.Refused ? await startedInstance(host, prepared, paused) ?? told : told;
}

/**
 * What the instance of the occurrence says of its firing when the Schedule cannot: the kernel names it, so its chain is
 * found whatever Temporal still knows of the Schedule. `null` when no committed or open start of it is retained, which
 * proves nothing, since a chain is forgotten too.
 */
async function startedInstance(host: EngineHost, { firing }: PreparedSchedule, paused: boolean): Promise<EngineDefinitionScheduleResult | null> {
  const processInstanceId = timerInstanceId(firing.deploymentId, firing.startEvent, firing.dueMs);
  switch (await populationInstanceStart(host, processInstanceId)) {
    case EngineStartDescriptionStatus.Matching:
      return {
        status: EngineDefinitionScheduleStatus.Started,
        paused,
        processInstanceId,
        locator: engineProcessLocatorForCanonicalProcess(host.population.population, processInstanceId),
      };
    case EngineStartDescriptionStatus.Pending:
      return { status: EngineDefinitionScheduleStatus.Firing, paused };
    case EngineStartDescriptionStatus.NotCommitted:
    case EngineStartDescriptionStatus.Missing:
      return null;
  }
}

/** The firing's verdict: the root start entry of a committed fan-out, its failure, or the command's rejection. */
function fired(population: string, answer: CommandAnswer, paused: boolean): EngineDefinitionScheduleResult {
  const resolution = member(answer, "resolution");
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
  return outcomeUnknown(EngineDefinitionScheduleIntegrityCode.ScheduleMissing, "No Temporal Schedule holds the identifier.");
}

function scheduleIdTaken(): EngineDefinitionScheduleResult {
  return integrityFailure(EngineDefinitionScheduleIntegrityCode.ScheduleIdTaken,
    "Another installation in this Namespace holds the Schedule ID: its Schedule starts Workflows on another Task Queue.");
}

function outcomeUnknown(code: EngineDefinitionScheduleIntegrityCode, evidence: string): EngineDefinitionScheduleResult {
  return { status: EngineDefinitionScheduleStatus.OutcomeUnknown, failure: { code, evidence } };
}

function integrityFailure(code: EngineDefinitionScheduleIntegrityCode, evidence: string): EngineDefinitionScheduleResult {
  return { status: EngineDefinitionScheduleStatus.IntegrityFailure, failure: { code, evidence } };
}
