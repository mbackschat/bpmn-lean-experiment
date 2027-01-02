import { LegacyPublicApiErrorCodes, PublicApiErrorCode } from "./definitions.js";
import type {
  DeployedDefinitionVersion,
  PublicMessageStartCapability,
} from "./definitions.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";
import type { EngineRefusal } from "./engine-refusals.js";

/** The error codes of the Message Start routes: `startUndecided` and `operatorNeeded` (both 503) and `instanceDeleted` (410) as of a direct start. */
export const MessageStartApiErrorCodes = [
  ...LegacyPublicApiErrorCodes, PublicApiErrorCode.StartUndecided, PublicApiErrorCode.OperatorNeeded, PublicApiErrorCode.InstanceDeleted,
] as const;

/** Public lifecycle states of one immutable Message Start publication. */
export const MessageStartPublicationStatus = {
  Pending: "pending",
  Accepted: "accepted",
  Indeterminate: "indeterminate",
  /** The engine took the start and refused it: nothing runs, and the publication ID is used up. */
  Refused: "refused",
} as const;

export type MessageStartPublicationStatus =
  typeof MessageStartPublicationStatus[keyof typeof MessageStartPublicationStatus];

/**
 * Closed exact-target request for one Message Start publication. `businessKey` is what the caller's business calls the instance, as at
 * a direct start; the publication does not repeat it, since everybody may read one.
 */
export type PutMessageStartPublicationRequest = Readonly<{
  definition: Readonly<{
    processId: string;
    version: number;
  }>;
  messageStart: PublicMessageStartCapability;
  businessKey?: string;
}>;

/** Facts shared by every public Message Start publication state. */
export type MessageStartPublicationBase = Readonly<{
  publicationId: string;
  definition: DeployedDefinitionVersion;
  messageStart: PublicMessageStartCapability;
}>;

export type MessageStartPublication =
  | (MessageStartPublicationBase & Readonly<{
      status: typeof MessageStartPublicationStatus.Pending;
      instance: null;
    }>)
  | (MessageStartPublicationBase & Readonly<{
      status: typeof MessageStartPublicationStatus.Accepted;
      instance: PublicProcessInstanceIdentity;
    }>)
  | (MessageStartPublicationBase & Readonly<{
      status: typeof MessageStartPublicationStatus.Indeterminate;
      instance: null;
    }>)
  | (MessageStartPublicationBase & Readonly<{
      status: typeof MessageStartPublicationStatus.Refused;
      instance: null;
      /** As of a direct start (`RefusedProcessInstanceStartResult`). */
      refusal: EngineRefusal | null;
    }>);
