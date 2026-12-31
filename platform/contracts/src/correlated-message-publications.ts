import type { PublicCalledProcess } from "./called-process.js";
import type {
  DeployedDefinitionVersion,
  PublicOperationMessageChannel,
} from "./definitions.js";
import type { EngineRefusal } from "./engine-refusals.js";

/** What a publication names: the engine delivers to whichever wait has this channel and key, so nothing finer can be asked for. */
export type PublicCorrelatedMessageAddress = Readonly<{
  channel: PublicOperationMessageChannel;
  correlationKeyId: string;
}>;

/** An element that waits for a Message: an element ID is unique in one file only, so one of a file that is called names its process. */
export type PublicMessageCatch = Readonly<{ elementId: string; calledProcess?: PublicCalledProcess }>;

/** Definition-scoped Message capability published without a Process target, one for each channel and key, with the elements that wait. */
export type PublicCorrelatedMessageCapability = PublicCorrelatedMessageAddress & Readonly<{
  catches: readonly [PublicMessageCatch, ...PublicMessageCatch[]];
}>;

/** Correlated Message capabilities reconstructed from one exact definition version. */
export type DefinitionCorrelatedMessageCapabilities = Readonly<{
  definition: DeployedDefinitionVersion;
  messages: readonly PublicCorrelatedMessageCapability[];
}>;

/** Bounded scalar Message payload whose value is also the correlation value. */
export type PublicCorrelatedMessagePayload = Readonly<{
  kind: "string";
  value: string;
}>;

/** Target-free publication request for one Message capability of the version. */
export type PutDefinitionCorrelatedMessagePublicationRequest = PublicCorrelatedMessageAddress & Readonly<{
  payload: PublicCorrelatedMessagePayload;
}>;

export const DefinitionCorrelatedMessageResolutionKind = {
  /** The engine judged the command and keeps this answer: the same command is told the same again, and only a new one can end otherwise. */
  Semantic: "semantic",
  /** The engine had no room for it at that moment. Nothing changed and nothing was kept, so the same command may be sent again. */
  NotTaken: "notTaken",
  /** The engine does not accept it, for another reason than its room, and this sending changed nothing. An earlier sending of the command may have. */
  NotAccepted: "notAccepted",
  /**
   * The engine took it and stands still, until an operator acts, or under the code `host.population.receiverUnanswered` works on one
   * step for more than 15 minutes, which may end by itself. It decides it once when it goes on, and the same command, sent again then, is
   * told how.
   */
  Held: "held",
  /** Nobody knows whether it was delivered. The same command, sent again, is told what became of it and never acts twice. */
  Indeterminate: "indeterminate",
} as const;

export const DefinitionCorrelatedMessageSemanticOutcomeKind = {
  Committed: "committed",
  RejectedNoMatch: "rejectedNoMatch",
  RejectedAmbiguous: "rejectedAmbiguous",
  /** An instance of the version waits with a correlation key that has no text, and while it does, no instance of the version gets the Message. `target` is that instance, one of them where there are several, `null` where nobody could tell. */
  RejectedKeyUnreadable: "rejectedKeyUnreadable",
  /** The one matching instance went on or ended before the Message reached it. */
  RejectedNoLongerWaiting: "rejectedNoLongerWaiting",
  /** The one matching instance still waits for the Message, but had taken as many inputs as it may at one stretch. It takes the next once a service it waits for too has answered, or a moment later where it waits for none. */
  RejectedInstanceFull: "rejectedInstanceFull",
  /** The engine refused what the Message would have led to, so that `target` still waits, or refused the command before it chose an instance. */
  Refused: "refused",
} as const;

type MessageTarget = Readonly<{ processInstanceId: string }>;
type ResolutionKind = typeof DefinitionCorrelatedMessageResolutionKind;
type OutcomeKind = typeof DefinitionCorrelatedMessageSemanticOutcomeKind;

/** What the engine decided on a Message. In every outcome but `committed` no Process instance changed. */
export type DefinitionCorrelatedMessageOutcome =
  | Readonly<{ kind: OutcomeKind["Committed" | "RejectedNoLongerWaiting" | "RejectedInstanceFull"]; target: MessageTarget }>
  | Readonly<{ kind: OutcomeKind["RejectedNoMatch" | "RejectedAmbiguous"] }>
  | Readonly<{ kind: OutcomeKind["RejectedKeyUnreadable"]; target: MessageTarget | null }>
  | Readonly<{ kind: OutcomeKind["Refused"]; target: MessageTarget | null; refusal: EngineRefusal }>;

/** Public resolution of one target-free correlated Message command. `code` is the engine's own word, for whoever runs the platform. */
export type DefinitionCorrelatedMessageResolution =
  | Readonly<{ kind: ResolutionKind["Semantic"]; commandId: string; ingressOrdinal: number; outcome: DefinitionCorrelatedMessageOutcome }>
  | Readonly<{ kind: ResolutionKind["NotTaken" | "NotAccepted" | "Held"]; commandId: string; code: string }>
  | Readonly<{ kind: ResolutionKind["Indeterminate"]; commandId: string }>;

/** The pause before a publication is sent again where waiting may help, in seconds: the `Retry-After` of its answer. */
export const correlatedMessageRetrySeconds = 5;

/**
 * The HTTP status of a publication's answer, whose body is the publication under each of them. Only a delivered Message has one of
 * success, so that a program that reads the status alone takes no other for it. A 503 with a pause asks for the same request again,
 * which is safe; one without waits for whoever runs the platform.
 */
export function correlatedMessagePublicationAnswer(resolution: DefinitionCorrelatedMessageResolution): Readonly<{ status: 200 | 409 | 422 | 503; retryAfterSeconds?: number }> {
  switch (resolution.kind) {
    case DefinitionCorrelatedMessageResolutionKind.NotTaken:
    case DefinitionCorrelatedMessageResolutionKind.Indeterminate:
      return { status: 503, retryAfterSeconds: correlatedMessageRetrySeconds };
    case DefinitionCorrelatedMessageResolutionKind.NotAccepted:
    case DefinitionCorrelatedMessageResolutionKind.Held:
      return { status: 503 };
    case DefinitionCorrelatedMessageResolutionKind.Semantic:
      break;
  }
  switch (resolution.outcome.kind) {
    case DefinitionCorrelatedMessageSemanticOutcomeKind.Committed:
      return { status: 200 };
    case DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedNoMatch:
    case DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedAmbiguous:
    case DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedKeyUnreadable:
    case DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedNoLongerWaiting:
    case DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedInstanceFull:
      return { status: 409 };
    case DefinitionCorrelatedMessageSemanticOutcomeKind.Refused:
      return { status: 422 };
  }
}

/** Exact definition and capability context returned with one command resolution. */
export type DefinitionCorrelatedMessagePublication = Readonly<{
  definition: DeployedDefinitionVersion;
  correlatedMessage: PublicCorrelatedMessageCapability;
  resolution: DefinitionCorrelatedMessageResolution;
}>;
