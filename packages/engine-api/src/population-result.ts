/**
 * A population command's result in the engine API's form: the kernel's resolution (`Kernel.Run.resolutionJson`, the
 * `resolution` of [engine-population-result.schema.json](../../../contracts/schemas/engine-population-result.schema.json))
 * with the ingress's command ordinal, and a locator for every instance the host can name. This module decodes that
 * rendering member by member, so a rendering outside the contract is a Product 1 defect that throws `TypeError`.
 *
 * A command's result is read back by its command identifier from the population's ingress, or from the command's record
 * once the ingress forgot it; after the retention period of the engine's Temporal Namespace it is `unknown`, like one
 * never submitted.
 */
import { compareStrings } from "@bpmn-lean/kernel";
import { canonicalJson, type CommandAnswer, type CommandReading } from "@bpmn-lean/temporal-host/host";

import { member, occurrenceRoleOf, requireWireString, type EngineOccurrenceId } from "./common.js";
import type { EngineHost } from "./host.js";
import {
  engineProcessLocatorForCanonicalProcess,
  engineProcessLocatorForWorkflowId,
  type EngineProcessLocator,
} from "./process-locator.js";

/** A fan-out receiver: a waiting occurrence, or a start Event of a registered deployment (`EngineDeploymentResult`). */
export type EnginePopulationReceiver =
  | Readonly<{ kind: "occurrence"; occurrence: EngineOccurrenceId }>
  | Readonly<{ kind: "start"; deploymentId: number; startEventId: string }>;

/**
 * One receiver of a fan-out, each its own unit of commitment. A started instance carries its locator, since a
 * population start hosts it at its canonical address; `version` is the kernel's version of the deployment's key, as
 * `EngineDeploymentResult.versions` gives it. `skipped` was gone before its turn; `failed` names the kernel's outcome
 * (`rejected`, `rolledBack`, `semanticFailure` or `unsupported`) and its code, or a host refusal code. Where the code is a
 * bound of one command (`population-cascade-bound`, or `host.population.fanOutCapacity`, CIB-LIM-0144), the command ended
 * at that receiver: those it would have reached after it are neither reached nor named.
 */
export type EngineFanOutEntry =
  | Readonly<{ kind: "delivered"; occurrence: EngineOccurrenceId }>
  | Readonly<{
      kind: "started";
      processInstanceId: string;
      locator: EngineProcessLocator;
      deploymentId: number;
      version: number;
      startEventId: string;
    }>
  | Readonly<{ kind: "skipped"; occurrence: EngineOccurrenceId }>
  | Readonly<{ kind: "failed"; receiver: EnginePopulationReceiver; outcome: string; code: string }>;

export enum EnginePopulationResolutionKind {
  /** Delivered to its sole receiver; `cascade` lists the receivers the Signals that step threw reached. */
  Committed = "committed",
  /** The sole receiver refused the delivery; no instance changed. */
  Failed = "failed",
  /** A start, a broadcast or a Conditional start evaluation: the outcome of each receiver reached, cascades included. */
  FanOut = "fanOut",
  NoMatch = "noMatch",
  Ambiguous = "ambiguous",
  /** The population refused the command before any receiver, with the kernel's code or a host refusal code; see `locator` below. */
  Rejected = "rejected",
  /** The profile does not support the command; nothing changed. */
  Unsupported = "unsupported",
}

export type EnginePopulationResolution =
  | Readonly<{
      kind: EnginePopulationResolutionKind.Committed;
      target: EngineOccurrenceId;
      locator: EngineProcessLocator;
      cascade: readonly EngineFanOutEntry[];
    }>
  | Readonly<{
      kind: EnginePopulationResolutionKind.Failed;
      target: EngineOccurrenceId;
      locator: EngineProcessLocator;
      outcome: string;
      code: string;
    }>
  | Readonly<{ kind: EnginePopulationResolutionKind.FanOut; entries: readonly EngineFanOutEntry[] }>
  | Readonly<{ kind: EnginePopulationResolutionKind.NoMatch | EnginePopulationResolutionKind.Ambiguous }>
  | Readonly<{
      kind: EnginePopulationResolutionKind.Rejected | EnginePopulationResolutionKind.Unsupported;
      code: string;
      /** The waiting instance because of which a Message reached nobody, present only for such a refusal. */
      locator?: EngineProcessLocator;
    }>;

/**
 * The registered deployments that a Signal thrown while the command was answered could not ask, since Temporal no longer
 * holds them: a start by this Signal may be missing among the entries. Whether one is, nobody can tell. `first` is the
 * lowest `deploymentId` of the `count` deployments; of several Signals the one is meant that could not ask the most.
 */
export type EngineLostDeployments = Readonly<{ count: number; first: number }>;

/**
 * A settled command: `ingressOrdinal` numbers the population's commands in arrival order from 1. A repeated command
 * answers the recorded resolution under the next ordinal; read back, the result has the first.
 */
export type EnginePopulationCommandResult = Readonly<{
  commandId: string;
  ingressOrdinal: number;
  resolution: EnginePopulationResolution;
  /** Present only when there was one, see `EngineLostDeployments`. */
  lostDeployments?: EngineLostDeployments;
}>;

export enum EnginePopulationResultStatus {
  Settled = "settled",
  /** Queued or in flight. */
  Pending = "pending",
  /** Never submitted to this population, or no longer retained. */
  Unknown = "unknown",
  /** The identifier belongs to a settled command of another content than the one asked for, which the population never took. */
  OtherContent = "otherContent",
}

/** With `contentSha256` (`engineMessageContentSha256`) only the command of that content is meant; without, whichever the identifier belongs to. */
export type EnginePopulationResultRequest = Readonly<{ host: EngineHost; commandId: string; contentSha256?: string }>;

export type EnginePopulationResultObservation =
  | Readonly<{ status: EnginePopulationResultStatus.Settled; result: EnginePopulationCommandResult }>
  /**
   * `reached` is present once the command did its own part, which stays as it is, and waits only for the Signals of that step, for ten
   * minutes and more where one of their receivers does not answer. It names none of those they reached.
   */
  | Readonly<{ status: EnginePopulationResultStatus.Pending; reached?: EnginePopulationResolution }>
  | Readonly<{ status: EnginePopulationResultStatus.Unknown | EnginePopulationResultStatus.OtherContent }>;

/** Whether the population answered so because the command's identifier belongs to one of another content. */
export function isOfOtherContent(resolution: EnginePopulationResolution): boolean {
  return resolution.kind === EnginePopulationResolutionKind.Rejected && resolution.code === "command-content-mismatch";
}

/**
 * The result of the population command `commandId` of `host`'s population, as it is recorded. A settled one is read without a
 * Worker; `pending` and `unknown` are the population's own word, so without a Worker on the engine's Task Queue the call
 * fails instead, after about half a minute.
 */
export async function observeEnginePopulationResult(
  request: EnginePopulationResultRequest,
): Promise<EnginePopulationResultObservation> {
  const { host } = request;
  const recorded: CommandReading = await host.population.result(requireWireString(request.commandId, "commandId"), request.contentSha256);
  switch (recorded.kind) {
    case "settled": {
      const result = populationCommandResult(host, recorded.answer);
      return isOfOtherContent(result.resolution) ? { status: EnginePopulationResultStatus.OtherContent } : { status: EnginePopulationResultStatus.Settled, result };
    }
    case "pending":
      return { status: EnginePopulationResultStatus.Pending, ...recorded.reached === undefined ? {} : { reached: resolutionOf(host.population.population, recorded.reached) } };
    case "unknown":
      return { status: EnginePopulationResultStatus.Unknown };
    case "otherContent":
      return { status: EnginePopulationResultStatus.OtherContent };
  }
}

/** `answer` in the engine API's form; `answer.chain` is the Workflow ID of the chain a delivery reached, or whose wait refused a Message. */
export function populationCommandResult(host: EngineHost, answer: CommandAnswer): EnginePopulationCommandResult {
  return {
    commandId: answer.commandId,
    ingressOrdinal: answer.ordinal,
    resolution: resolutionOf(host.population.population, answer),
    ...(answer.lostDeployments === undefined ? {} : { lostDeployments: lostDeployments(answer.lostDeployments) }),
  };
}

function lostDeployments(json: unknown): EngineLostDeployments {
  const lost = { count: natural(json, "count"), first: natural(json, "first") };
  if (lost.count === 0 || lost.first === 0) throw new TypeError("a population result's lost deployments name at least one");
  return lost;
}

function text(json: unknown, key: string): string {
  const value = member(json, key);
  if (typeof value !== "string" || value.length === 0) {
    throw new TypeError(`a population result's ${key} must be a nonempty string`);
  }
  return value;
}

function natural(json: unknown, key: string): number {
  const value = member(json, key);
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value < 0) {
    throw new TypeError(`a population result's ${key} must be a natural number`);
  }
  return value;
}

function occurrence(json: unknown): EngineOccurrenceId {
  const role = occurrenceRoleOf(json, "a population result's occurrence");
  return {
    processInstanceId: text(json, "processInstanceId"),
    elementId: text(json, "elementId"),
    activation: natural(json, "activation"),
    ...(role === undefined ? {} : { role }),
  };
}

/**
 * The entries of `json`, sorted by their content: which receiver came first is the engine's own choice, so the public
 * answer keeps each outcome and leaves out the order the population reached them in.
 */
function entries(json: unknown, population: string): readonly EngineFanOutEntry[] {
  if (!Array.isArray(json)) throw new TypeError("a population result's entries must be an array");
  return json.map((entry: unknown) => fanOutEntry(entry, population))
    .map((entry) => [canonicalJson(entry), entry] as const)
    .sort(([left], [right]) => compareStrings(left, right))
    .map(([, entry]) => entry);
}

function receiver(json: unknown): EnginePopulationReceiver {
  const kind = member(json, "kind");
  switch (kind) {
    case "occurrence":
      return { kind, occurrence: occurrence(member(json, "occurrence")) };
    case "start":
      return { kind, deploymentId: natural(json, "deploymentId"), startEventId: text(json, "startEvent") };
  }
  throw new TypeError(`a population receiver is not of kind ${String(kind)}`);
}

function fanOutEntry(json: unknown, population: string): EngineFanOutEntry {
  const kind = member(json, "kind");
  switch (kind) {
    case "delivered":
    case "skipped":
      return { kind, occurrence: occurrence(member(json, "target")) };
    case "started": {
      const processInstanceId = text(json, "instanceId");
      return {
        kind,
        processInstanceId,
        locator: engineProcessLocatorForCanonicalProcess(population, processInstanceId),
        deploymentId: natural(json, "deploymentId"),
        version: natural(json, "version"),
        startEventId: text(json, "startEvent"),
      };
    }
    case "failed":
      return { kind, receiver: receiver(member(json, "target")), outcome: text(json, "outcome"), code: text(json, "code") };
  }
  throw new TypeError(`a fan-out entry is not of kind ${String(kind)}`);
}

function chainLocator(answer: Pick<CommandAnswer, "chain">): EngineProcessLocator {
  if (answer.chain === null) throw new TypeError("a delivery's answer names the chain it reached");
  return engineProcessLocatorForWorkflowId(answer.chain);
}

function resolutionOf(population: string, answer: Pick<CommandAnswer, "resolution" | "chain">): EnginePopulationResolution {
  const json = answer.resolution;
  const kind = member(json, "kind");
  switch (kind) {
    case EnginePopulationResolutionKind.Committed: {
      // The kernel leaves `cascade` out when the cascade reached no receiver (`Kernel.Run.resolutionJson`).
      const cascade = member(json, "cascade");
      return {
        kind,
        target: occurrence(member(json, "target")),
        locator: chainLocator(answer),
        cascade: cascade === undefined ? [] : entries(cascade, population),
      };
    }
    case EnginePopulationResolutionKind.Failed:
      return {
        kind,
        target: occurrence(member(json, "target")),
        locator: chainLocator(answer),
        outcome: text(json, "outcome"),
        code: text(json, "code"),
      };
    case EnginePopulationResolutionKind.FanOut:
      return { kind, entries: entries(member(json, "entries"), population) };
    case EnginePopulationResolutionKind.NoMatch:
    case EnginePopulationResolutionKind.Ambiguous:
      return { kind };
    case EnginePopulationResolutionKind.Rejected:
    case EnginePopulationResolutionKind.Unsupported:
      return { kind, code: text(json, "code"), ...(answer.chain === null ? {} : { locator: chainLocator(answer) }) };
  }
  throw new TypeError(`a population resolution is not of kind ${String(kind)}`);
}
