/** Why a Signal that an instance threw failed at a receiver, in words that hold no engine code. */
import { CapacityBound, capacityCode, deploymentLostCode, instanceIdentityBoundCode, instanceIdentityInUseCode, type FailedSignal } from "@bpmn-lean/temporal-host/host";

import { engineComputedValueCodes, engineTooManyStepsCodes, engineTooManyTimersCode, engineTooMuchDataCodes, engineValueTooLargeCodes } from "./completion-refusal.js";

export enum EngineSignalFailureReason {
  /** A step after the Event reads a variable, or a part of one, that the instance does not have. */
  DataMissing = "dataMissing",
  /** A step after the Event computes something that the engine cannot compute or store. */
  ResultNotStorable = "resultNotStorable",
  /** The receiver would hold or pass on more data at once than the engine takes. */
  TooMuchData = "tooMuchData",
  TooManySteps = "tooManySteps",
  TooManyTimers = "tooManyTimers",
  /** The new instance got no identity: it is too long, or an instance has it already. */
  NoIdentity = "noIdentity",
  /** The engine no longer has the version that the Signal starts. */
  VersionLost = "versionLost",
  /** Anything else that a step after the Event failed with. */
  StepFailed = "stepFailed",
}

/** Every code that has a reason of its own. */
const reasons: ReadonlyMap<string, EngineSignalFailureReason> = new Map([
  ["unknown-variable", EngineSignalFailureReason.DataMissing],
  ["juel.propertyNotFound", EngineSignalFailureReason.DataMissing],
  ...engineComputedValueCodes.map((code) => [code, EngineSignalFailureReason.ResultNotStorable] as const),
  ...[...engineTooMuchDataCodes, ...engineValueTooLargeCodes, capacityCode(CapacityBound.Start)].map((code) => [code, EngineSignalFailureReason.TooMuchData] as const),
  ...engineTooManyStepsCodes.map((code) => [code, EngineSignalFailureReason.TooManySteps] as const),
  [engineTooManyTimersCode, EngineSignalFailureReason.TooManyTimers],
  [instanceIdentityBoundCode, EngineSignalFailureReason.NoIdentity],
  [instanceIdentityInUseCode, EngineSignalFailureReason.NoIdentity],
  [deploymentLostCode, EngineSignalFailureReason.VersionLost],
]);

/**
 * A cause for which Signals that instances threw failed at a receiver: the instance that waited at `elementId` still waits,
 * or the Process that the start Event `elementId` begins was not started. The throwers were told nothing and went on. The
 * receiver and the sender are the newest of `count`; a name is `null` where it was too long to remember.
 */
export type EngineFailedSignal = Readonly<{
  elementId: string;
  reason: EngineSignalFailureReason;
  count: number;
  firstEpochMs: number;
  lastEpochMs: number;
  receiver: Readonly<{ kind: "waits"; processInstanceId: string | null }> | Readonly<{ kind: "start"; processId: string | null }>;
  senderId: string | null;
}>;

export function engineFailedSignal({ elementId, code, count, firstMs, lastMs, receiver, senderId }: FailedSignal): EngineFailedSignal {
  return { elementId, reason: reasons.get(code) ?? EngineSignalFailureReason.StepFailed, count, firstEpochMs: firstMs, lastEpochMs: lastMs, receiver, senderId };
}
