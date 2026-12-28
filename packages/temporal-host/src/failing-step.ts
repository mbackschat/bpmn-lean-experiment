/** What is told of the Workflows whose step fails again and again (`failing-chains.ts` reads it from the server), without the Temporal SDK. */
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

/** The population's own Workflows that somebody waits for ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)). */
export enum PopulationPart {
  Ingress = "ingress",
  RegistryShard = "registryShard",
  KeyShard = "keyShard",
  Deployment = "deployment",
  /** The firing of one Timer start: its instance does not begin, and nobody else tells of it. */
  TimerStart = "timerStart",
}

/** One of them, told as an instance is. Which shard or deployment it is stays with the server, since no caller knows them apart. */
export interface FailingPart {
  readonly part: PopulationPart;
  readonly reason: FailingReason;
  readonly sinceMs: number | null;
}

/**
 * At most `failingChainsShown` instances, and as many of the population's own Workflows, its ingress before all others; `more`
 * says that there are others beyond these.
 */
export interface FailingChains {
  readonly chains: readonly FailingChain[];
  readonly more: boolean;
  readonly population: Readonly<{ parts: readonly FailingPart[]; more: boolean }>;
}

/** A release that breaks one instance mostly breaks many, and each one told costs a reading of its history. */
export const failingChainsShown = 50;
