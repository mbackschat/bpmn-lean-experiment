/** Why a Signal that an instance threw failed at a receiver, in words that hold no engine code. */
import { chainGoneCode, deploymentLostCode, instanceIdentityBoundCode, instanceIdentityInUseCode, receiverUnansweredCode, type FailedSignal } from "@bpmn-lean/temporal-host/host";

import {
  engineComputedValueCodes, engineInstanceFullCodes, engineKeyEmptyCode, engineKeyMissingCode, engineKeyNotTextCode, engineTooManyStepsCodes, engineTooManyTimersCode, engineTooMuchDataCodes,
  engineTooMuchForScriptCode,
} from "./completion-refusal.js";

export enum EngineSignalFailureReason {
  /** A step after the Event reads a variable, or a part of one, that the instance does not have. */
  DataMissing = "dataMissing",
  /** A step after the Event computes something that the engine cannot compute or store. */
  ResultNotStorable = "resultNotStorable",
  /** The receiver would hold or pass on more data at once than the engine takes. */
  TooMuchData = "tooMuchData",
  /** The receiver leads to a Script that names more data than the engine hands to one. */
  TooMuchForScript = "tooMuchForScript",
  TooManySteps = "tooManySteps",
  TooManyTimers = "tooManyTimers",
  /** The receiver would wait for a Message by a correlation key that has no value, an empty one or no text. */
  KeyMissing = "keyMissing",
  KeyEmpty = "keyEmpty",
  KeyNotText = "keyNotText",
  /** The receiver had taken as much as the engine lets an instance take at one stretch, and takes the next once a service it waits for has answered, or a moment later where it waits for none. */
  InstanceFull = "instanceFull",
  /** The new instance got no identity: it is too long, or an instance has it already. */
  NoIdentity = "noIdentity",
  /** The engine no longer has the version that the Signal starts, or may start. */
  VersionLost = "versionLost",
  /** The new instance was ended from outside before it took a step. */
  EndedFromOutside = "endedFromOutside",
  /** The instance gave the engine no answer in time, so nobody knows whether it waited for the Signal. */
  NoAnswer = "noAnswer",
  /** Anything else that a step after the Event failed with. */
  StepFailed = "stepFailed",
}

/** Every code that has a reason of its own. A Signal that is itself too large has none, since the step that throws it is refused. */
const reasons: ReadonlyMap<string, EngineSignalFailureReason> = new Map([
  ["unknown-variable", EngineSignalFailureReason.DataMissing],
  ["juel.propertyNotFound", EngineSignalFailureReason.DataMissing],
  ...engineComputedValueCodes.map((code) => [code, EngineSignalFailureReason.ResultNotStorable] as const),
  ...engineTooMuchDataCodes.map((code) => [code, EngineSignalFailureReason.TooMuchData] as const),
  [engineTooMuchForScriptCode, EngineSignalFailureReason.TooMuchForScript],
  ...engineTooManyStepsCodes.map((code) => [code, EngineSignalFailureReason.TooManySteps] as const),
  [engineTooManyTimersCode, EngineSignalFailureReason.TooManyTimers],
  [engineKeyMissingCode, EngineSignalFailureReason.KeyMissing],
  [engineKeyEmptyCode, EngineSignalFailureReason.KeyEmpty],
  [engineKeyNotTextCode, EngineSignalFailureReason.KeyNotText],
  ...engineInstanceFullCodes.map((code) => [code, EngineSignalFailureReason.InstanceFull] as const),
  [instanceIdentityBoundCode, EngineSignalFailureReason.NoIdentity],
  [instanceIdentityInUseCode, EngineSignalFailureReason.NoIdentity],
  [deploymentLostCode, EngineSignalFailureReason.VersionLost],
  [chainGoneCode, EngineSignalFailureReason.EndedFromOutside],
  [receiverUnansweredCode, EngineSignalFailureReason.NoAnswer],
]);

/**
 * A cause for which Signals that instances threw failed at a receiver: the instance that waited at `elementId` still waits,
 * or the Process that the start Event `elementId` begins was not started, or, without an `elementId`, one may have had to
 * start whose lost version could not be asked, or an instance may have waited that gave no answer. The throwers were told nothing and went on. The receiver and the sender are
 * the newest of `count`; a name is `null` where it was too long to remember.
 */
export type EngineFailedSignal = Readonly<{
  /** The version of the instance or the Process that failed (`engineDeployedVersion`), of several lost ones the lowest. */
  deploymentId: number | null;
  elementId: string | null;
  reason: EngineSignalFailureReason;
  count: number;
  firstEpochMs: number;
  lastEpochMs: number;
  receiver: Readonly<{ kind: "waits" | "mayWait"; processInstanceId: string | null }> | Readonly<{ kind: "start"; processId: string | null }> | Readonly<{ kind: "mayStart" }>;
  senderId: string | null;
}>;

export function engineFailedSignal({ deploymentId, elementId, code, count, firstMs, lastMs, receiver, senderId }: FailedSignal): EngineFailedSignal {
  return { deploymentId, elementId, reason: reasons.get(code) ?? EngineSignalFailureReason.StepFailed, count, firstEpochMs: firstMs, lastEpochMs: lastMs, receiver, senderId };
}
