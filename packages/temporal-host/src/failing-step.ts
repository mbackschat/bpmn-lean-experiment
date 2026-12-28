/** What is told of the instances whose step fails again and again (`failing-chains.ts` reads it from the server), without the Temporal SDK. */
import type { JsonValue } from "./port.js";

/** How the first failed attempt of a step ended. A Worker reports no later one, which runs out instead, whatever its cause. */
export enum FailingReason {
  Failed = "failed",
  /** The Worker that took the step gave no result in time: it died, or the step takes too long. */
  NotFinished = "notFinished",
  /** The release that took the step computes other steps than the history of the Run holds. */
  OtherRelease = "otherRelease",
}

/** One such instance. `memo` is its Run's, which tells whose instance it is. */
export interface FailingChain {
  readonly workflowId: string;
  readonly memo: Readonly<Record<string, JsonValue>> | null;
  readonly reason: FailingReason;
  /** Since when the step waits to be carried out, `null` where that is not known. */
  readonly sinceMs: number | null;
}

/** At most `failingChainsShown` of them, and whether there are more. */
export interface FailingChains {
  readonly chains: readonly FailingChain[];
  readonly more: boolean;
}

/** A release that breaks one instance mostly breaks many, and each one told costs a reading of its history. */
export const failingChainsShown = 50;
