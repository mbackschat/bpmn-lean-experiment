import type { DeployedDefinitionVersion } from "./definitions.js";
import type { EngineRefusal } from "./engine-refusals.js";

/** Public outcomes of starting one exact deployed definition version. */
export const ProcessInstanceStartStatus = {
  Started: "started",
  /** Refused before the engine was given the start: nothing is stored, and the same start identity may be sent again. */
  Rejected: "rejected",
  /** The engine took the start and refused it: nothing runs, and the start identity is used up. */
  Refused: "refused",
} as const;

export type ProcessInstanceStartStatus =
  typeof ProcessInstanceStartStatus[keyof typeof ProcessInstanceStartStatus];

/** Public identity of one semantic Process instance and its exact definition version. */
export type PublicProcessInstanceIdentity = Readonly<{
  processInstanceId: string;
  definition: DeployedDefinitionVersion;
}>;

/** Opaque engine or host failure returned before a Process instance starts. */
export type ProcessInstanceStartFailure = Readonly<{
  code: string;
  evidence: string;
}>;

export type StartedProcessInstanceResult = Readonly<{
  status: typeof ProcessInstanceStartStatus.Started;
  /**
   * Whether the values of this request were compared with those the instance began with. `false` only where the platform found an
   * instance under this start identity and does not know its values, as after a restored backup; the identity is unique for good,
   * so the instance is the caller's own earlier start, and a caller who used the identity for other values too compares its variables.
   */
  contentCompared: boolean;
  instance: PublicProcessInstanceIdentity;
}>;

export type RejectedProcessInstanceStartResult = Readonly<{
  status: typeof ProcessInstanceStartStatus.Rejected;
  definition: DeployedDefinitionVersion;
  failure: ProcessInstanceStartFailure;
}>;

export type RefusedProcessInstanceStartResult = Readonly<{
  status: typeof ProcessInstanceStartStatus.Refused;
  definition: DeployedDefinitionVersion;
  /** `null` once the engine keeps nothing of the start any more, so that nobody can tell why it was refused. */
  refusal: EngineRefusal | null;
}>;

export type ProcessInstanceStartResult =
  | StartedProcessInstanceResult
  | RefusedProcessInstanceStartResult
  | RejectedProcessInstanceStartResult;
