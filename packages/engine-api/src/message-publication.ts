/**
 * Message publication: the population command `publish` (`Kernel.Population.publish`), addressed by channel or by
 * Message name, without a process target. Unless start-only, the population delivers it to the one open wait among the
 * selected instances that its criteria and business key match at delivery time; when there is none and it is not
 * executions-only, it starts the one Message start candidate. Zero is `noMatch` and several are `ambiguous`, changing no
 * instance, as CIB Seven correlates (root decision, WP2, 2026-11-09). The receiver scan, the criteria refusals and the
 * target's recheck are the kernel's ([population semantics](../../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md)).
 */
import { startedInstanceId } from "@bpmn-lean/kernel";
import { populationCommandDigest } from "@bpmn-lean/temporal-host/host";

import { requireWireString, snapshotValue, type EngineBinding, type EngineValue, type JsonValue } from "./common.js";
import type { EngineMessageChannel } from "./definition-capabilities.js";
import { engineHostRefusalCodes } from "./definition.js";
import type { EngineHost } from "./host.js";
import {
  EnginePopulationCommandStatus,
  selectorJson,
  submitPopulationCommand,
  versionNotDeployed,
  type EngineDefinitionSelector,
  type EnginePopulationCommandAnswer,
} from "./population-command.js";
import type { EngineFanOutEntry } from "./population-result.js";

/** A channel as a definition's capabilities publish it, or a Message name as CIB addresses one. */
export type EngineMessageAddress =
  | Readonly<{ kind: "channel"; channel: EngineMessageChannel }>
  | Readonly<{ kind: "name"; name: string }>;

/**
 * What a criterion reads in a waiting instance: a Process variable in any scope of the instance, a variable of the
 * wait's own scope, the instance's business key or its identifier (CIB-EXT-0025). A value an inner scope holds counts
 * too, so two waits whose instances both hold it are `ambiguous`, as are the waits of one parallel loop matched on its
 * element. To reach one item, the model gives it an address: a catch in a looped Sub-Process whose Message name contains
 * the element (`payment-${item}`), or a looped Call Activity that passes it as the business key.
 *
 * A wait's own scope is an Event Sub-Process start's surrounding one, a boundary's host or the wait itself: a catch
 * without variables of its own matches no `localVariable` criterion. Under the modeled-key profile (CIB-LIM-0002) a
 * correlation key matches as a `processVariable` criterion named by the key (`EngineCorrelationCriterion.key`) with the
 * String it binds.
 */
export type EngineCriterionTarget =
  | Readonly<{ kind: "processVariable"; name: string }>
  | Readonly<{ kind: "localVariable"; name: string }>
  | Readonly<{ kind: "businessKey" }>
  | Readonly<{ kind: "processInstance" }>;

/** A typed correlation criterion: a present null matches only a present null, and an absent name nothing. */
export type EngineCorrelationMatch = Readonly<{ target: EngineCriterionTarget; expected: EngineValue }>;

export enum EngineMessagePublicationMode {
  /** A waiting catch first, a Message start otherwise. */
  Any = "any",
  ExecutionsOnly = "executionsOnly",
  StartOnly = "startOnly",
}

/**
 * `commandId` identifies the publication as any population command (`population-command.ts`), a `noMatch` or `ambiguous`
 * one as well. `payload` reaches the wait's Data Output or the start's, `variables` are installed in the receiving scope
 * as the profile allows (CIB-EXT-0025), and `businessKey` restricts the waits to instances with that key and is a started
 * instance's key.
 */
export type EngineMessagePublicationRequest = Readonly<{
  host: EngineHost;
  commandId: string;
  message: EngineMessageAddress;
  definition: EngineDefinitionSelector | null;
  criteria: readonly EngineCorrelationMatch[];
  payload: EngineValue | null;
  variables: readonly EngineBinding[];
  businessKey: string | null;
  mode: EngineMessagePublicationMode;
}>;

export async function publishEngineMessage(request: EngineMessagePublicationRequest): Promise<EnginePopulationCommandAnswer> {
  requireWireString(request.commandId, "commandId");
  if (!request.host.served.messages) {
    return {
      status: EnginePopulationCommandStatus.Refused,
      failure: { code: engineHostRefusalCodes.messages, evidence: "The deployment does not serve Messages." },
    };
  }
  const { host } = request;
  // The caller may change its objects while the version's registration is read.
  const { address, ...content } = publicationContent(request);
  const selector = await selectorJson(host, request.definition);
  if (selector === null) return versionNotDeployed;
  return submitPopulationCommand(host, publishKind, "publication", { ...content, address: { ...address, ...selector } });
}

/**
 * The digest of a publication that selects no definition, by which its answer is told from that of another one under the same identifier
 * (`observeEnginePopulationResult`). A release that changes the form of a command changes it: whoever keeps it keeps it from the sending.
 */
export function engineMessageContentSha256(publication: Omit<EngineMessagePublicationRequest, "host" | "definition">): string {
  return populationCommandDigest(publishKind, publicationContent(publication));
}

const publishKind = "publish";

function publicationContent(request: Omit<EngineMessagePublicationRequest, "host" | "definition">) {
  const address: Readonly<Record<string, JsonValue>> = request.message.kind === "channel"
    ? { channel: snapshotValue(request.message.channel, "message.channel") as JsonValue }
    : { name: requireWireString(request.message.name, "message.name") };
  return {
    commandId: requireWireString(request.commandId, "commandId"),
    address,
    criteria: snapshotValue(request.criteria, "criteria") as unknown as JsonValue,
    ...(request.payload === null ? {} : { payload: snapshotValue(request.payload, "payload") as JsonValue }),
    variables: snapshotValue(request.variables, "variables") as unknown as JsonValue,
    ...(request.businessKey === null ? {} : { businessKey: requireWireString(request.businessKey, "businessKey") }),
    mode: request.mode,
  };
}

/**
 * The start that the publication `commandId` itself made among the `entries` of its answer, where those its Signals started may stand
 * before it, or the one that failed; `null` where it made none.
 */
export function publishedEngineStart(commandId: string, entries: readonly EngineFanOutEntry[]): Extract<EngineFanOutEntry, { kind: "started" | "failed" }> | null {
  const started = entries.find((entry) => entry.kind === "started" && entry.processInstanceId === startedInstanceId(commandId, entry.deploymentId, entry.startEventId));
  if (started?.kind === "started") return started;
  // A start that failed threw nothing, so it stands alone.
  const [only, ...others] = entries;
  return only?.kind === "failed" && only.receiver.kind === "start" && others.length === 0 ? only : null;
}
