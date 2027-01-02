/**
 * Test support for the engine API's consumers: an `EngineHost` whose processes and population run in-process on the
 * kernel through the Temporal host's own pure core, and whose Schedules are kept in memory and fire through that
 * population, so Product 2's tests exercise real engine verdicts without a Temporal server.
 */
import {
  ScheduleCreation,
  scheduleActionAtMs,
  timerFiringWorkflowId,
  timerFiringWorkflowType,
  type CommandAnswer,
  type OneShotScheduleRequest,
  type PopulationHost,
  type ScheduleHost,
  type StoredSchedule,
  type TimerFiringOutcome,
} from "@bpmn-lean/temporal-host/host";
import { createMemoryProcessHost, type MemoryProcessHost, type MemoryTimerHost } from "@bpmn-lean/temporal-host/memory-host";

import type { EngineServedRequirements } from "./definition.js";
import { engineHostConfig, type EngineHost } from "./host.js";

export { ChainState, EndedUnreadableError, FailingReason as EngineFailingReason, PopulationPart as EnginePart, PopulationSightingKind as EngineSightingKind, PopulationStandCause as EngineStandCause } from "@bpmn-lean/temporal-host/host";

/** For a test over a connection to an address where no Temporal is: the SDK repeats a refused request ten times over about twenty seconds (measured 2026-12-31). */
export { sendingOnce } from "@bpmn-lean/temporal-host/host";
/** For a test of how long the questions of somebody may be sent. */
export { sendLimitEpochMs, sendingBefore } from "@bpmn-lean/temporal-host/host";

/**
 * A Schedule host that keeps what it was asked to do and fires an action only when its test says so (`fire`), through
 * the population as the firing Workflow does; `stored` decides what `describe` reports.
 */
export interface MemoryScheduleHost extends ScheduleHost {
  readonly created: readonly OneShotScheduleRequest[];
  readonly paused: readonly string[];
  readonly deleted: readonly string[];
  /**
   * Takes the Schedule's action at the host clock, which must have reached its action instant: the firing Workflow,
   * named as Temporal names it, submits the occurrence's `timerStart` and keeps the population's answer. A refusal
   * before acceptance fails it, as it fails the firing Workflow, and the action is taken and the Schedule paused then, as
   * `pauseOnFailure` makes Temporal do.
   */
  fire(scheduleId: string): Promise<CommandAnswer>;
  stored: (request: OneShotScheduleRequest) => ScheduleRecord | null;
}

export type MemoryEngineHost = EngineHost & {
  readonly processes: MemoryProcessHost;
  readonly schedules: MemoryScheduleHost;
  readonly timers: MemoryTimerHost;
};

export type MemoryEngineHostOptions = Readonly<{
  served?: EngineServedRequirements;
  taskQueue?: string;
  /** Workflow time in epoch milliseconds. */
  now?: () => number;
  /** Whether the deployment's population was created, as whoever sets one up does; it was unless told otherwise. */
  created?: boolean;
  /** Nobody is told when absent. */
  reportFailure?: EngineHost["reportFailure"];
}>;

export const servesEverything: EngineServedRequirements = {
  timers: true,
  messages: true,
  effects: true,
  userTasks: true,
  calls: true,
};

/** What a stored Schedule holds, whenever it is read. */
export type ScheduleRecord = Omit<StoredSchedule, "createdAtEpochMs" | "observedAtEpochMs">;

/** A stored Schedule exactly as `request` created it, before its action instant. */
export function pendingSchedule(request: OneShotScheduleRequest, taskQueue: string, paused = false): ScheduleRecord {
  const { firing } = request;
  const actionAt = scheduleActionAtMs(firing.dueMs);
  return {
    scheduleId: request.scheduleId,
    workflowType: timerFiringWorkflowType,
    taskQueue,
    workflowId: timerFiringWorkflowId(firing.population, firing.deploymentId, firing.startEvent, firing.dueMs),
    memo: request.memo,
    startAtEpochMs: actionAt,
    endAtEpochMs: actionAt,
    overlapSkip: true,
    catchupWindowMs: 60_000,
    paused,
    remainingActions: 1,
    actionsTaken: 0,
    actionsMissed: 0,
    actionsSkipped: 0,
    nextActionEpochMs: [actionAt],
    recentWorkflowIds: [],
    runningWorkflowIds: [],
  };
}

/** The Workflow ID Temporal gives the action of `request`: its base with the action instant appended. */
export function firingWorkflowId(request: OneShotScheduleRequest): string {
  const { firing } = request;
  const actionAt = new Date(scheduleActionAtMs(firing.dueMs)).toISOString().replace(".000Z", "Z");
  return `${timerFiringWorkflowId(firing.population, firing.deploymentId, firing.startEvent, firing.dueMs)}-${actionAt}`;
}

function memoryScheduleHost(taskQueue: string, population: PopulationHost, now: () => number): MemoryScheduleHost {
  /** `processedAtMs` is Temporal's `LastProcessedTime`: a Schedule has no action at or before it. */
  const live = new Map<string, {
    readonly request: OneShotScheduleRequest; readonly createdAtMs: number; paused: boolean; processedAtMs: number; fired: boolean;
  }>();
  const created: OneShotScheduleRequest[] = [];
  const paused: string[] = [];
  const deleted: string[] = [];
  const outcomes = new Map<string, TimerFiringOutcome>();
  const host: MemoryScheduleHost = {
    created,
    paused,
    deleted,
    stored: (request) => {
      const held = live.get(request.scheduleId);
      const pending = pendingSchedule(request, taskQueue, held?.paused);
      const workflowId = firingWorkflowId(request);
      return held?.fired === true
        ? { ...pending, remainingActions: 0, actionsTaken: 1, nextActionEpochMs: [], recentWorkflowIds: [workflowId] }
        : (held?.processedAtMs ?? 0) >= scheduleActionAtMs(request.firing.dueMs) ? { ...pending, nextActionEpochMs: [] } : pending;
    },
    async create(request) {
      if (live.has(request.scheduleId)) return ScheduleCreation.AlreadyExists;
      created.push(request);
      const createdAtMs = now();
      live.set(request.scheduleId, { request, createdAtMs, paused: request.paused ?? false, processedAtMs: createdAtMs, fired: false });
      return ScheduleCreation.Created;
    },
    async describe(scheduleId) {
      const held = live.get(scheduleId);
      if (held === undefined) return null;
      const stored = host.stored(held.request);
      return stored === null ? null : { ...stored, createdAtEpochMs: held.createdAtMs, observedAtEpochMs: now() };
    },
    async firing(workflowId) {
      return outcomes.get(workflowId) ?? null;
    },
    async fire(scheduleId) {
      const held = live.get(scheduleId);
      if (held === undefined || held.paused) throw new Error(`no active Schedule ${scheduleId}`);
      const { request } = held;
      const { firing } = request;
      if (now() < scheduleActionAtMs(firing.dueMs)) throw new Error(`the action of ${scheduleId} is not due yet`);
      const workflowId = firingWorkflowId(request);
      const answer = await population.command("timerStart",
        { commandId: workflowId, deploymentId: firing.deploymentId, startEvent: firing.startEvent, dueMs: firing.dueMs });
      held.fired = true;
      if ("refused" in answer) {
        held.paused = true;
        outcomes.set(workflowId, { kind: "failed", evidence: "The firing Workflow closed as FAILED." });
        throw new Error(`the population refused the firing of ${scheduleId} (${answer.refused})`);
      }
      outcomes.set(workflowId, { kind: "answered", answer });
      return answer;
    },
    async pause(scheduleId) {
      paused.push(scheduleId);
      const held = live.get(scheduleId);
      if (held === undefined) return;
      // The time a Schedule spends paused is processed when a signal wakes it; an action due before the pause is not lost.
      if (held.paused) held.processedAtMs = now();
      held.paused = true;
    },
    async delete(scheduleId) {
      deleted.push(scheduleId);
      live.delete(scheduleId);
    },
  };
  return host;
}

export function createMemoryEngineHost(options: MemoryEngineHostOptions = {}): MemoryEngineHost {
  const taskQueue = options.taskQueue ?? "engine-memory";
  const now = options.now ?? Date.now;
  const processes = createMemoryProcessHost({ taskQueue, now });
  const population = options.created === false ? processes.population(taskQueue, engineHostConfig) : processes.createPopulation(taskQueue, engineHostConfig);
  return {
    processes,
    schedules: memoryScheduleHost(taskQueue, population, now),
    timers: processes.timers,
    population,
    taskQueue,
    served: options.served ?? servesEverything,
    reportFailure: options.reportFailure ?? (() => undefined),
  };
}

export { EngineObservationIntegrityError, engineObservation } from "./open-waits.js";
