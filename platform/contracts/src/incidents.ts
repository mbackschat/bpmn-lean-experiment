import type { DeepReadonly } from "@bpmn-lean/contract-types";

import type { PublicAgedReadings } from "./aged-readings.js";
import type { PublicCalledProcess } from "./called-process.js";
import { compareStrings } from "./decoder-primitives.js";
import type { PublicListedHeldStep, PublicReleaseHeldStepInteraction } from "./held-steps.js";
import type { IncidentAuditPage } from "./incident-audit.js";
import type {
  IncidentActionApiErrorResponse,
  IncidentAuditApiErrorResponse,
  IncidentDetailApiErrorResponse,
  IncidentListApiErrorResponse,
} from "./incident-errors.js";
import type { LaterActionMark } from "./later-action-mark.js";
import type { ListedStepTexts } from "./listed-step-texts.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";
import type { ScriptFailure } from "./script-failures.js";
import type { PublicUnreadInstances } from "./unread-instances.js";
import type { PublicUnsupportedIncident } from "./unsupported-entries.js";
import type { PublicUntakenSteps } from "./untaken-steps.js";
import type { PublicWaitingSteps } from "./waiting-steps.js";

/** Exact semantic identity of one engine-published effect occurrence, in the hosting instance or in one it called. */
export type PublicEffectOccurrenceId = DeepReadonly<{
  processInstanceId: string;
  elementId: string;
  activation: number;
}>;

/** Exact identity of one incident: its effect occurrence and the failure generation the engine counts from 1. */
export type PublicEffectIncidentId = DeepReadonly<{
  effectId: PublicEffectOccurrenceId;
  generation: number;
}>;

/**
 * Exact failed effect published by the engine, without a value. `withheldInputs` counts the input values its step was given,
 * a Script's variables in sight included, of which neither value nor name is told; a Retry gives the step the same ones.
 * `script` is present exactly when the step is a Script, so that a Retry calls no handler, and `scriptFailure` when the
 * engine told besides how it failed: an engine before the reasons kept none. `calledProcess` is present exactly when the step
 * belongs to a called process of another file; of one of the caller's own file the engine names the instance alone.
 */
export type PublicEffectIncident = DeepReadonly<{
  kind: "effectExecutionFailed";
  id: PublicEffectIncidentId;
  effect: {
    id: PublicEffectOccurrenceId;
    descriptor: { protocol: string; operation: string };
    withheldInputs: number;
  };
  calledProcess?: PublicCalledProcess;
  script?: true;
  scriptFailure?: ScriptFailure;
}>;

export type PublicRetryIncidentInteraction = DeepReadonly<{
  kind: "retryIncident";
  incidentId: PublicEffectIncidentId;
}>;

/** Ends the hosting instance, which `processInstanceId` names, also where the incident is in an instance it called. */
export type PublicCancelIncidentProcessInteraction = DeepReadonly<{
  kind: "cancelIncidentProcess";
  processInstanceId: string;
  incidentId: PublicEffectIncidentId;
}>;

/**
 * Ends a running root instance with everything in it and in the instances it called, whatever it waits for. Unlike the
 * Cancel of an incident it names no step and no generation, so it ends an instance that somebody has repaired meanwhile too.
 */
export type PublicCancelInstanceInteraction = DeepReadonly<{ kind: "cancelInstance"; processInstanceId: string }>;

/** The actions of the operations group. A held step and a healthy instance are no incidents, and share their route and audit. */
export type IncidentActionRequest =
  | PublicRetryIncidentInteraction
  | PublicCancelIncidentProcessInteraction
  | PublicCancelInstanceInteraction
  | PublicReleaseHeldStepInteraction;

/** One exact current incident and only its engine-published interactions. */
export type PublicIncident = DeepReadonly<{
  hostingInstance: PublicProcessInstanceIdentity;
  incident: PublicEffectIncident;
  availableInteractions:
    | [PublicRetryIncidentInteraction]
    | [PublicRetryIncidentInteraction, PublicCancelIncidentProcessInteraction];
}>;

export type PublicListedIncident = PublicIncident & LaterActionMark & ListedStepTexts;

/**
 * `unsupportedIncidents` is present exactly when an open incident cannot be presented; `incidents` never holds it.
 * `heldSteps` is present exactly when an open instance has a held step.
 * `untakenSteps` is present exactly when no Worker has taken a step of an open instance, or when that is not known of one that was read.
 * `waitingSteps` is present exactly when due steps of an open instance wait for other steps of it to finish, or when that cannot be
 * told of one; no search narrows it.
 * `unread` is present exactly when an open instance could not be read, so its incidents, held steps, untaken and waiting steps are
 * missing here, or has changed since.
 * `lostRecords` counts the instances whose own record the platform has lost, ended ones included; it is present exactly when
 * there are any that nobody has dealt with, and what they have may be missing here without a name. `lostTaskRecords` counts in the
 * same way those that the list of open tasks lacks: the two have records of their own.
 * `aged` is present exactly when an instance was read longer ago than the permitted age.
 * `everyInstanceAskedSinceEpochMs` is no warning: where the list follows the changes that the engine reports, it says since when each of the
 * open instances that were read was asked itself, too. It is absent where every reading is such a question, and where none was read.
 * `omittedIncidents` and `omittedHeldSteps` count those not shown, and are present exactly when there are any. Shown are those
 * of the instances registered first.
 * In the answer to a search the incidents, `unsupportedIncidents` and held steps are the matches, `omittedIncidents` and
 * `omittedHeldSteps` count further ones, and the rest is as without it. `unsearchedBusinessKeys` and `unsearchedStepNames` are there only,
 * exactly when a key or the name of a step could not be read just now, so that a match by it may be missing. `lostStepNames` is there
 * exactly when the file with the name of a step is lost, damaged or not known, so that no later search finds the step by it either.
 */
export type PublicIncidentSnapshot = DeepReadonly<{
  incidents: PublicListedIncident[];
  unsupportedIncidents?: [PublicUnsupportedIncident, ...PublicUnsupportedIncident[]];
  heldSteps?: [PublicListedHeldStep, ...PublicListedHeldStep[]];
  untakenSteps?: PublicUntakenSteps;
  waitingSteps?: PublicWaitingSteps;
  unread?: PublicUnreadInstances;
  lostRecords?: number;
  lostTaskRecords?: number;
  aged?: PublicAgedReadings;
  everyInstanceAskedSinceEpochMs?: number;
  omittedIncidents?: number;
  omittedHeldSteps?: number;
  lostStepNames?: true;
  unsearchedBusinessKeys?: true;
  unsearchedStepNames?: true;
}>;

/**
 * `indeterminate` is open: the action is submitted again until the engine answers. `outcomeUnknown` is final for the
 * action, not for the step: an earlier submission's answer was lost, the engine no longer holds it and refuses the
 * command by now, so the action may have taken effect or not. `heldStepOver` refuses only a release: its hold stands no more.
 * `tooManyOpenSteps` refuses only the cancellation of an instance, which goes on unchanged and can be cancelled once some of
 * its steps are completed. `processStopped` is what `processClosed` is for an instance that stopped without a BPMN end: the
 * engine halted it, or it was ended outside the engine, and it takes nothing more.
 */
export type IncidentActionResult =
  | DeepReadonly<{
      state: "committed";
      actionId: string;
      interaction: IncidentActionRequest;
    }>
  | DeepReadonly<{
      state: "rejected";
      actionId: string;
      interaction: IncidentActionRequest;
      engineResult:
        | {
            kind: "semantic";
            outcome: "rolledBack" | "rejected" | "semanticFailure" | "unsupported";
          }
        | {
            kind: "processClosed";
            status: "completed" | "cancelled" | "failed" | "terminated";
          }
        | { kind: "processStopped" | "heldStepOver" | "tooManyOpenSteps" };
    }>
  | DeepReadonly<{
      state: "indeterminate" | "outcomeUnknown";
      actionId: string;
      interaction: IncidentActionRequest;
    }>;

export type IncidentListApiResponse =
  | PublicIncidentSnapshot
  | IncidentListApiErrorResponse;
export type IncidentDetailApiResponse =
  | PublicIncident
  | IncidentDetailApiErrorResponse;
export type IncidentActionApiResponse =
  | IncidentActionResult
  | IncidentActionApiErrorResponse;
export type IncidentAuditApiResponse =
  | IncidentAuditPage
  | IncidentAuditApiErrorResponse;

/** Canonical aggregate order over exact Unicode scalar identities. */
export function comparePublicIncidents(
  left: PublicIncident,
  right: PublicIncident,
): number {
  return compareStrings(
    left.hostingInstance.processInstanceId,
    right.hostingInstance.processInstanceId,
  ) || compareStrings(
    left.incident.id.effectId.processInstanceId,
    right.incident.id.effectId.processInstanceId,
  ) || compareStrings(
    left.incident.id.effectId.elementId,
    right.incident.id.effectId.elementId,
  ) || left.incident.id.effectId.activation - right.incident.id.effectId.activation ||
    left.incident.id.generation - right.incident.id.generation;
}
