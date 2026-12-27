/**
 * Message publication: the population command `publish` (`Kernel.Population.publish`), addressed by channel or by
 * Message name, without a process target. Unless start-only, the population delivers it to the one open wait among the
 * selected instances that its criteria and business key match at delivery time; when there is none and it is not
 * executions-only, it starts the one Message start candidate. Zero is `noMatch` and several are `ambiguous`, changing no
 * instance, as CIB Seven correlates (root decision, WP2, 2026-11-09). The receiver scan, the criteria refusals and the
 * target's recheck are the kernel's ([population semantics](../../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md)).
 */
import { NotTakenError, type CommandAnswer, type PopulationRefusal } from "@bpmn-lean/temporal-host/host";

import {
  requireWireString,
  snapshotValue,
  type EngineBinding,
  type EngineDefinitionIdentity,
  type EngineFailure,
  type EngineValue,
  type JsonValue,
} from "./common.js";
import type { EngineMessageChannel } from "./definition-capabilities.js";
import { engineDefinitionNotDeployedCode, engineDeployment } from "./definition-deployment.js";
import { engineHostRefusalCodes } from "./definition.js";
import type { EngineHost } from "./host.js";
import {
  EnginePopulationResolutionKind,
  populationCommandResult,
  type EnginePopulationCommandResult,
} from "./population-result.js";

/** The population's answer to a repeated command identifier with other content. */
const contentMismatchCode = "command-content-mismatch";

/** A channel as a definition's capabilities publish it, or a Message name as CIB addresses one. */
export type EngineMessageAddress =
  | Readonly<{ kind: "channel"; channel: EngineMessageChannel }>
  | Readonly<{ kind: "name"; name: string }>;

/**
 * What a criterion reads in a waiting instance: a Process variable, a variable of the waiting scope itself, the
 * instance's business key or its identifier. Under the modeled-key profile (CIB-LIM-0002) a correlation key matches as
 * a `processVariable` criterion named by the key (`EngineCorrelationCriterion.key`) with the String it binds.
 */
export type EngineCriterionTarget =
  | Readonly<{ kind: "processVariable"; name: string }>
  | Readonly<{ kind: "localVariable"; name: string }>
  | Readonly<{ kind: "businessKey" }>
  | Readonly<{ kind: "processInstance" }>;

/** A typed correlation criterion: a present null matches only a present null, and an absent name nothing. */
export type EngineCorrelationMatch = Readonly<{ target: EngineCriterionTarget; expected: EngineValue }>;

/**
 * The deployments a publication reaches: one stored definition version's, or the current version of a process key.
 * Without one, it reaches the instances of every registered deployment and the starts of every current one.
 */
export type EngineDefinitionSelector =
  | Readonly<{ kind: "version"; definition: EngineDefinitionIdentity }>
  | Readonly<{ kind: "currentVersion"; definitionKey: string }>;

export enum EngineMessagePublicationMode {
  /** A waiting catch first, a Message start otherwise. */
  Any = "any",
  ExecutionsOnly = "executionsOnly",
  StartOnly = "startOnly",
}

/**
 * `commandId` identifies the publication across retries for the retention period of the engine's Temporal Namespace: a
 * repeat answers the recorded result, a refusal, `noMatch` or `ambiguous` as well, so a new attempt after one of those
 * needs a new `commandId`; other content under it is an identity conflict. `payload` reaches the wait's Data Output or
 * the start's, `variables` are installed in the receiving scope as the profile allows (CIB-EXT-0025), and `businessKey`
 * restricts the waits to instances with that key and is a started instance's key.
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

export enum EngineMessagePublicationStatus {
  /** The population settled the publication; its resolution says whether and where it took effect. */
  Resolved = "resolved",
  /** The command identifier already settled a publication with other content. */
  IdentityConflict = "identityConflict",
  /**
   * The deployment does not serve Messages or the selected definition version is not deployed, so nothing was submitted;
   * or the population refused this sending before accepting it (a full queue, a capacity bound, content its value codec
   * cannot read, a configuration conflict), so this sending took no effect. That is no verdict on the publication: an
   * earlier sending whose answer was lost may have settled or wait still, which the evidence says as far as the
   * population knows, or be on its way, which nobody knows. The same request may be made again: it answers an earlier
   * one's result, and takes effect only once none was taken and what refused it, as a full queue, ended. Where the
   * population could not find out about an earlier one, `publishEngineMessage` throws instead (`EarlierUnreadError`), as
   * for any outcome it does not know.
   */
  Refused = "refused",
}

export type EngineMessagePublicationResult =
  | Readonly<{ status: EngineMessagePublicationStatus.Resolved; result: EnginePopulationCommandResult }>
  | Readonly<{ status: EngineMessagePublicationStatus.IdentityConflict }>
  | Readonly<{ status: EngineMessagePublicationStatus.Refused; failure: EngineFailure }>;

export async function publishEngineMessage(request: EngineMessagePublicationRequest): Promise<EngineMessagePublicationResult> {
  const commandId = requireWireString(request.commandId, "commandId");
  if (!request.host.served.messages) {
    return {
      status: EngineMessagePublicationStatus.Refused,
      failure: { code: engineHostRefusalCodes.messages, evidence: "The deployment does not serve Messages." },
    };
  }
  const { host } = request;
  // The caller may change its objects while the version's registration is read.
  const address = request.message.kind === "channel"
    ? { channel: snapshotValue(request.message.channel, "message.channel") as JsonValue }
    : { name: requireWireString(request.message.name, "message.name") };
  const content = {
    commandId,
    criteria: snapshotValue(request.criteria, "criteria") as unknown as JsonValue,
    ...(request.payload === null ? {} : { payload: snapshotValue(request.payload, "payload") as JsonValue }),
    variables: snapshotValue(request.variables, "variables") as unknown as JsonValue,
    ...(request.businessKey === null ? {} : { businessKey: requireWireString(request.businessKey, "businessKey") }),
    mode: request.mode,
  };
  const selector = await selectorJson(host, request.definition);
  if (selector === null) {
    return {
      status: EngineMessagePublicationStatus.Refused,
      failure: { code: engineDefinitionNotDeployedCode, evidence: "No population registration holds the definition version." },
    };
  }
  const answer = await takenOrRefused(host.population.command("publish", { ...content, address: { ...address, ...selector } }));
  if ("refused" in answer) {
    return {
      status: EngineMessagePublicationStatus.Refused,
      failure: { code: answer.refused, evidence: `The population refused this sending of the publication (${answer.refused}). ${earlierEvidence(answer)}` },
    };
  }
  const result = populationCommandResult(host, answer);
  const resolution = result.resolution;
  if (resolution.kind === EnginePopulationResolutionKind.Rejected && resolution.code === contentMismatchCode) {
    return { status: EngineMessagePublicationStatus.IdentityConflict };
  }
  return { status: EngineMessagePublicationStatus.Resolved, result };
}

function earlierEvidence({ earlier }: PopulationRefusal): string {
  if (earlier === undefined) return "No earlier one is known.";
  return earlier.kind === "settled" ? "An earlier one settled, and its result stands." : "An earlier one waits for its result.";
}

/**
 * The population's answer, a refusal for the moment only among them: the caller learns the code and asks again itself,
 * since a publication records no pending state a throw could leave it in.
 */
async function takenOrRefused(answer: Promise<CommandAnswer | PopulationRefusal>): Promise<CommandAnswer | PopulationRefusal> {
  try {
    return await answer;
  } catch (error) {
    if (error instanceof NotTakenError) return { refused: error.code };
    throw error;
  }
}

/**
 * The population's selector member for `definition`: none without a selector, `null` for a definition version no
 * registration holds.
 */
async function selectorJson(host: EngineHost, selector: EngineDefinitionSelector | null):
  Promise<Readonly<Record<string, JsonValue>> | null> {
  if (selector === null) return {};
  switch (selector.kind) {
    case "version": {
      const deployment = await engineDeployment(host, selector.definition);
      return "code" in deployment ? null : { definition: { deploymentId: deployment.deploymentId } };
    }
    case "currentVersion":
      return { definition: { processKey: requireWireString(selector.definitionKey, "definitionKey") } };
  }
}
