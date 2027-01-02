/** What the engine answers to a Message, read once for every route that sends one; each route gives it a form of its own. */
import {
  EnginePopulationCommandStatus,
  EnginePopulationResolutionKind,
  PopulationGoneError,
  PopulationStandsError,
  engineInstanceFullCodes,
  engineNoLongerWaitingCodes,
  type EngineFanOutEntry,
  type EngineOccurrenceId,
  type EnginePopulationCommandAnswer,
  type EnginePopulationResolution,
  type EngineProcessLocator,
} from "@bpmn-lean/engine-api";
import { DiagnosedFailure } from "@bpmn-lean/platform-contracts";
import type { EngineRefusal } from "@bpmn-lean/platform-contracts";

import { needsOperator } from "./diagnosed-population.js";
import { codeWord, engineRefusal } from "./refusal-reason.js";

/** An answer that settles nothing. `code` is the engine's whole word, which can quote a submitted value (`codeWord`). */
export type UnsettledMessage =
  /** No room at that moment: this sending did nothing. */
  | Readonly<{ kind: "notTaken"; code: string }>
  /** The engine accepts it not at all, for another reason than its room, and this sending did nothing. */
  | Readonly<{ kind: "notAccepted"; code: string }>
  /** The engine has it and stands still, or works on one step for very long. */
  | Readonly<{ kind: "held"; code: string }>
  /** Nobody knows whether it was taken. */
  | Readonly<{ kind: "unknown" }>;

/** The receiver that a settled Message reached or met; the locator is that of its chain. */
export type MetReceiver = Readonly<{ target: EngineOccurrenceId; locator: EngineProcessLocator }>;

export type SettledMessage =
  | (Readonly<{ kind: "delivered" | "noLongerWaiting" | "instanceFull" }> & MetReceiver)
  | Readonly<{ kind: "noMatch" | "ambiguous" }>
  /** `code` whole, as above. Where the command was refused before it chose an instance, `locator` is that of the one because of which, if any. */
  | (Readonly<{ kind: "refused"; code: string; refusal: EngineRefusal }> & (MetReceiver | Readonly<{ target: null; locator: EngineProcessLocator | null }>))
  | Readonly<{ kind: "fanOut"; entries: readonly EngineFanOutEntry[] }>;

export type MessageAnswer =
  | Readonly<{ kind: "settled"; ordinal: number; settled: SettledMessage }>
  | Readonly<{ kind: "identityConflict" }>
  | (UnsettledMessage & Readonly<{ kind: "notTaken" | "notAccepted" }>);

export function messageAnswer(published: EnginePopulationCommandAnswer): MessageAnswer {
  return published.status === EnginePopulationCommandStatus.Resolved
    ? { kind: "settled", ordinal: published.result.ingressOrdinal, settled: settledMessage(published.result.resolution) } : unresolvedAnswer(published);
}

/** An answer without a result, which is the same for whatever was submitted. */
export function unresolvedAnswer(
  submitted: Exclude<EnginePopulationCommandAnswer, { status: EnginePopulationCommandStatus.Resolved }>,
): Exclude<MessageAnswer, { kind: "settled" }> {
  switch (submitted.status) {
    case EnginePopulationCommandStatus.IdentityConflict:
      return { kind: "identityConflict" };
    case EnginePopulationCommandStatus.Refused:
      return { kind: "notAccepted", code: submitted.failure.code };
    case EnginePopulationCommandStatus.NotTaken:
      return { kind: needsOperator(submitted.code) ? "notAccepted" : "notTaken", code: submitted.code };
  }
}

/** What `thrown`, which the engine gave instead of an answer, tells of a Message. The two states of its population need an operator, so a repeat after a pause ends neither. */
export function thrownMessageAnswer(thrown: unknown): UnsettledMessage {
  const error = thrown instanceof DiagnosedFailure ? thrown.cause : thrown;
  // There is nothing that could have taken it.
  if (error instanceof PopulationGoneError) return { kind: "notAccepted", code: error.code };
  if (error instanceof PopulationStandsError) return { kind: "held", code: error.code };
  return { kind: "unknown" };
}

export function settledMessage(resolution: EnginePopulationResolution): SettledMessage {
  switch (resolution.kind) {
    case EnginePopulationResolutionKind.Committed:
      return { kind: "delivered", target: resolution.target, locator: resolution.locator };
    case EnginePopulationResolutionKind.Failed: {
      // The engine asks the sole match once more when it delivers, and looks for no other.
      const { outcome, code, target, locator } = resolution;
      if (engineInstanceFullCodes.includes(code)) return { kind: "instanceFull", target, locator };
      return engineNoLongerWaitingCodes.includes(code) ? { kind: "noLongerWaiting", target, locator }
        : { kind: "refused", target, locator, code, refusal: engineRefusal(outcome, code) };
    }
    case EnginePopulationResolutionKind.NoMatch:
      return { kind: "noMatch" };
    case EnginePopulationResolutionKind.Ambiguous:
      return { kind: "ambiguous" };
    case EnginePopulationResolutionKind.Rejected:
    case EnginePopulationResolutionKind.Unsupported:
      return { kind: "refused", target: null, locator: resolution.locator ?? null, code: resolution.code, refusal: engineRefusal(resolution.kind, resolution.code) };
    case EnginePopulationResolutionKind.FanOut:
      return { kind: "fanOut", entries: resolution.entries };
  }
}

/** The code of an unsettled answer in the platform's words. */
export const publicCode = ({ code }: Readonly<{ code: string }>): string => codeWord(code);
