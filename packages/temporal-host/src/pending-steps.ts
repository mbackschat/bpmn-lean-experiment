/** The pending Activities of a chain as Temporal's description of its Run lists them, read for `untaken-steps.ts`. */
import type { WorkflowExecutionDescription } from "@temporalio/client";

import { scriptNotBegunType } from "./activity-retry.js";
import { handlerTimeoutType } from "./handler-failures.js";
import type { EffectRun } from "./host-machine.js";
import type { PopulationActivities } from "./population-contract.js";
import type { HostActivities } from "./protocol.js";
import { PendingStand, type PendingStep } from "./untaken-steps.js";

type RawActivities = WorkflowExecutionDescription["raw"]["pendingActivities"];

/**
 * What the Activities a chain schedules do: the work of a step, or `null` for those that serve its population. Every
 * Activity that is none of the population's has its entry, so a new one that does a step's work cannot be forgotten.
 */
type ChainActivity = Exclude<keyof HostActivities, keyof PopulationActivities> | "registerPopulation" | "offerEmit";
const stepWork: Readonly<{ [Name in ChainActivity]: Name extends EffectRun["activity"] ? Name : null }> = {
  executeEffect: "executeEffect",
  evaluateScript: "evaluateScript",
  registerPopulation: null,
  offerEmit: null,
};

/** `temporal.api.enums.v1.PendingActivityState`, whose names the SDK's client does not export; one it adds has no entry. */
const stands: Readonly<Record<number, PendingStand>> = {
  0: PendingStand.Unknown, // UNSPECIFIED
  1: PendingStand.Waiting, // SCHEDULED
  2: PendingStand.Taken, // STARTED
  3: PendingStand.Over, // CANCEL_REQUESTED
  4: PendingStand.Unknown, // PAUSED
  5: PendingStand.Taken, // PAUSE_REQUESTED: paused while a Worker has it
};

/**
 * `temporal.api.enums.v1.TimeoutType` of a missed heartbeat. The server keeps it as the last failure through the pause and the next
 * attempt, for a Worker that ended as for one that hangs (Server 1.31.2, `service/history/timer_queue_active_task_executor.go`, `processSingleActivityTimeoutTask`).
 */
const heartbeatTimeout = 4;

/**
 * The Activities among `raw` that do the work of a step, all of them, since the server leaves none out (1.31.2,
 * `service/history/api/describeworkflow/api.go`); `null` when one lacks what this reads or is of a kind this host does not schedule.
 */
export function pendingSteps(raw: RawActivities): readonly PendingStep[] | null {
  const steps: PendingStep[] = [];
  for (const { activityId, activityType, state, attempt, scheduledTime, activityOptions, lastFailure } of raw ?? []) {
    const name = activityType?.name ?? "";
    if (!Object.hasOwn(stepWork, name)) return null;
    const activity = stepWork[name as ChainActivity];
    if (activity === null) continue;
    const taskQueue = activityOptions?.taskQueue?.name;
    const seconds = scheduledTime?.seconds;
    const failed = lastFailure?.applicationFailureInfo?.type;
    if (!activityId || !taskQueue || seconds == null || !attempt) return null;
    steps.push({ id: activityId, activity, taskQueue, stand: stands[state ?? 0] ?? PendingStand.Unknown, attempt,
      scheduledAtMs: seconds.toNumber() * 1_000 + Math.floor((scheduledTime?.nanos ?? 0) / 1_000_000),
      notBegun: activity === "evaluateScript" && failed === scriptNotBegunType, unanswered: activity === "executeEffect" && failed === handlerTimeoutType,
      lost: activity === "executeEffect" && lastFailure?.timeoutFailureInfo?.timeoutType === heartbeatTimeout });
  }
  return steps;
}
