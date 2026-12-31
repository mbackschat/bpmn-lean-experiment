/** What is told of the Workflows whose step fails again and again (`failing-chains.ts` reads it from the server), without the Temporal SDK. */
import type { SignalNotices } from "./signal-notices.js";
import type { WaitingRoom } from "./population-registration.js";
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
  /** The firing or the driver of one Timer start: its instance does not begin, and nobody else tells of it. */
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

/** Why a population does not go on although no Workflow Task of it fails. */
export enum PopulationStandCause {
  /** Its ingress ended, or nobody created it (`PopulationGoneError`). */
  Gone = "gone",
  /** A shard ended or was deleted (`shardLostCode`). */
  ShardLost = "shardLost",
  /** A call of its ingress fails for good (`actionFailedCode`). */
  ActionFailed = "actionFailed",
  /** Its ingress asks an instance that does not answer, and goes on by itself once the wait for that one is over (`population-silent.ts`). */
  InstanceSilent = "instanceSilent",
  /** What its ingress does now takes too long, mostly since a Workflow it asks does not answer. */
  StepWaits = "stepWaits",
  /** The same of the deployment under way, which the ingress makes beside its step. */
  DeploymentWaits = "deploymentWaits",
}

/**
 * `sinceMs` is `null` where the ingress keeps no time: it tells that of a step or a deployment alone, and that of a silent
 * instance is its step's. `chain` is the instance, whose memo tells whose it is, `null` where the server holds none, and
 * `others` how many more the ingress knows by now to be silent.
 */
export type PopulationStand =
  | Readonly<{ cause: Exclude<PopulationStandCause, PopulationStandCause.InstanceSilent>; sinceMs: number | null }>
  | Readonly<{ cause: PopulationStandCause.InstanceSilent; sinceMs: number; chain: Pick<FailingChain, "workflowId" | "memo">; others: number }>;

/** What a population tells an operator of itself. */
export interface PopulationStanding {
  /** Why it does not go on, nothing while it does. */
  readonly stands: readonly PopulationStand[];
  /** How many instances wait and at how many addresses, `null` without an ingress. */
  readonly waiting: WaitingRoom | null;
  /** The newest thrown Signals that did not do what they were sent for. */
  readonly notices: SignalNotices;
}

/** A release that breaks one instance mostly breaks many, and each one told costs a reading of its history. */
export const failingChainsShown = 50;
