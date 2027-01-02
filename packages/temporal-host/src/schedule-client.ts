/**
 * The Temporal realization of `ScheduleHost`: one-shot Schedules created, described, paused and deleted through the
 * SDK, each firing one Timer-start occurrence, and the outcome of a firing Workflow read back by its ID.
 */
import {
  ScheduleAlreadyRunning,
  ScheduleOverlapPolicy,
  ValueError,
  type Client,
  type ScheduleDescription,
} from "@temporalio/client";

import { isAbsent, isScheduleAbsent } from "./not-found.js";
import { timerFiringWorkflowId } from "./population-address.js";
import { timerFiringWorkflowType, type CommandAnswer, type TimerFiringArgs } from "./population-contract.js";
import type { JsonValue } from "./port.js";
import {
  ScheduleCreation,
  scheduleActionAtMs,
  scheduleCatchupWindowMs,
  type OneShotScheduleRequest,
  type ScheduleHost,
  type StoredSchedule,
  type TimerFiringOutcome,
} from "./schedules.js";

export class ScheduleClient implements ScheduleHost {
  constructor(private readonly client: Client, private readonly taskQueue: string) {}

  async create(request: OneShotScheduleRequest): Promise<ScheduleCreation> {
    const { firing } = request;
    const due = new Date(scheduleActionAtMs(firing.dueMs));
    try {
      await this.client.schedule.create({
        scheduleId: request.scheduleId,
        spec: {
          calendars: [{
            second: due.getUTCSeconds(),
            minute: due.getUTCMinutes(),
            hour: due.getUTCHours(),
            dayOfMonth: due.getUTCDate(),
            month: monthNames[due.getUTCMonth()] ?? "JANUARY",
            year: due.getUTCFullYear(),
          }],
          startAt: due,
          endAt: due,
          timezone: "UTC",
        },
        action: {
          type: "startWorkflow",
          workflowType: timerFiringWorkflowType,
          taskQueue: this.taskQueue,
          workflowId: timerFiringWorkflowId(firing.population, firing.deploymentId, firing.startEvent, firing.dueMs),
          args: [firing satisfies TimerFiringArgs],
          memo: request.memo,
        },
        policies: {
          overlap: ScheduleOverlapPolicy.SKIP,
          catchupWindow: scheduleCatchupWindowMs,
          pauseOnFailure: true,
        },
        state: { remainingActions: 1, paused: request.paused ?? false },
      });
      return ScheduleCreation.Created;
    } catch (error) {
      if (error instanceof ScheduleAlreadyRunning) return ScheduleCreation.AlreadyExists;
      throw error;
    }
  }

  async describe(scheduleId: string): Promise<StoredSchedule | null> {
    try {
      return storedSchedule(await this.client.schedule.getHandle(scheduleId).describe());
    } catch (error) {
      if (await isScheduleAbsent(this.client, scheduleId, error)) return null;
      throw error;
    }
  }

  async firing(workflowId: string): Promise<TimerFiringOutcome | null> {
    const handle = this.client.workflow.getHandle<(args: TimerFiringArgs) => Promise<CommandAnswer>>(workflowId);
    try {
      const status = (await handle.describe()).status.name;
      switch (status) {
        case "RUNNING":
          return { kind: "running" };
        case "COMPLETED":
          return await handle.result().then((answer): TimerFiringOutcome => ({ kind: "answered", answer }), unreadable);
        default:
          return { kind: "failed", evidence: `The firing Workflow closed as ${status}.` };
      }
    } catch (error) {
      if (await isAbsent(this.client, workflowId, error)) return null;
      throw error;
    }
  }

  async pause(scheduleId: string): Promise<void> {
    await this.client.schedule.getHandle(scheduleId).pause();
  }

  async delete(scheduleId: string): Promise<void> {
    try {
      await this.client.schedule.getHandle(scheduleId).delete();
    } catch (error) {
      if (await isScheduleAbsent(this.client, scheduleId, error)) return;
      throw error;
    }
  }
}

/** An answer that the payload converter cannot decode: the server handed it out, and reading it again reads the same. Every other failure is thrown. */
function unreadable(error: unknown): TimerFiringOutcome {
  if (error instanceof ValueError || error instanceof SyntaxError) return { kind: "failed", evidence: "The firing Workflow's answer cannot be read." };
  throw error;
}

const monthNames = [
  "JANUARY", "FEBRUARY", "MARCH", "APRIL", "MAY", "JUNE",
  "JULY", "AUGUST", "SEPTEMBER", "OCTOBER", "NOVEMBER", "DECEMBER",
] as const;

function storedSchedule(description: ScheduleDescription): StoredSchedule {
  const { action, info, policies, spec, state } = description;
  return {
    scheduleId: description.scheduleId,
    workflowType: action.workflowType,
    taskQueue: action.taskQueue,
    workflowId: action.workflowId,
    memo: (action.memo ?? null) as JsonValue,
    startAtEpochMs: spec.startAt?.getTime() ?? null,
    endAtEpochMs: spec.endAt?.getTime() ?? null,
    overlapSkip: policies.overlap === ScheduleOverlapPolicy.SKIP,
    catchupWindowMs: policies.catchupWindow,
    paused: state.paused,
    remainingActions: state.remainingActions ?? null,
    actionsTaken: info.numActionsTaken,
    actionsMissed: info.numActionsMissedCatchupWindow,
    actionsSkipped: info.numActionsSkippedOverlap,
    nextActionEpochMs: info.nextActionTimes.map((time) => time.getTime()),
    recentWorkflowIds: info.recentActions.map((result) => result.action.workflow.workflowId),
    runningWorkflowIds: info.runningActions.map((result) => result.workflow.workflowId),
    createdAtEpochMs: info.createdAt.getTime(),
    observedAtEpochMs: Date.now(),
  };
}
