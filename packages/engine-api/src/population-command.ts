/**
 * How the engine API sends one population command, a Message publication, a Signal broadcast or a Conditional start
 * evaluation, and what each of them answers.
 *
 * `commandId` identifies a command across retries for the retention period of the engine's Temporal Namespace: a repeat
 * answers the recorded result, a refusal by the kernel as well, and reaches nobody again, so a new attempt needs a new
 * `commandId`; other content under it, or another kind of command, is an identity conflict.
 *
 * A command is answered once each receiver it reaches has its outcome. A receiver whose instance does not answer is never
 * taken for reached or gone: the command stays pending (`observeEnginePopulationResult`), and its call waits, until that
 * instance answers or is known to have ended.
 *
 * An identifier over the bound (`command-identifier.ts`) is refused for a new command. One the population already holds under
 * such an identifier is answered when it is repeated.
 */
import { NotTakenError, type CommandAnswer, type PopulationRefusal } from "@bpmn-lean/temporal-host/host";

import { commandIdentifierRefusal } from "./command-identifier.js";
import { requireWireString, type EngineDefinitionIdentity, type EngineFailure, type JsonValue } from "./common.js";
import { engineDefinitionNotDeployedCode, engineDeployment } from "./definition-deployment.js";
import type { EngineHost } from "./host.js";
import {
  EnginePopulationResolutionKind,
  populationCommandResult,
  type EnginePopulationCommandResult,
} from "./population-result.js";

/** The population's answer to a repeated command identifier with other content. */
const contentMismatchCode = "command-content-mismatch";

export enum EnginePopulationCommandStatus {
  /** The population settled the command; its resolution says whether and where it took effect. */
  Resolved = "resolved",
  /** The command identifier already settled a command with other content. */
  IdentityConflict = "identityConflict",
  /**
   * The deployment does not serve what the command needs or the selected definition version is not deployed, so nothing
   * was submitted; or the population refused this sending before accepting it (a capacity bound, content its value codec
   * cannot read, a configuration conflict), so this sending took no effect. That is no verdict on the command: an earlier
   * sending whose answer was lost may have settled or wait still, which the evidence says as far as the population knows, or
   * be on its way, which nobody knows. The same request may be made again: it answers an earlier one's result, and takes
   * effect only once none was taken and what refused it ended. Where the population could not find out about an earlier one,
   * the call throws instead (`EarlierUnreadError`), as for any outcome it does not know.
   */
  Refused = "refused",
  /**
   * The population had no room for this sending at that moment, as with a full queue, and knows of no earlier one: it took no
   * effect and nothing recorded it. Time alone ends that, so the same request may be made again unchanged.
   */
  NotTaken = "notTaken",
}

export type EnginePopulationCommandAnswer =
  | Readonly<{ status: EnginePopulationCommandStatus.Resolved; result: EnginePopulationCommandResult }>
  | Readonly<{ status: EnginePopulationCommandStatus.IdentityConflict }>
  | Readonly<{ status: EnginePopulationCommandStatus.Refused; failure: EngineFailure }>
  | Readonly<{ status: EnginePopulationCommandStatus.NotTaken; code: string }>;

/**
 * The deployments a command reaches: one stored definition version's, or the current version of a process key. Without
 * one, a publication reaches the instances of every registered deployment, and it and a Conditional start evaluation
 * reach the starts of every current one.
 */
export type EngineDefinitionSelector =
  | Readonly<{ kind: "version"; definition: EngineDefinitionIdentity }>
  | Readonly<{ kind: "currentVersion"; definitionKey: string }>;

/**
 * The population's selector member for `definition`: none without a selector, `null` for a definition version no
 * registration holds.
 */
export async function selectorJson(host: EngineHost, selector: EngineDefinitionSelector | null):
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

/** The answer to a command that selects a definition version no registration holds: nothing was submitted. */
export const versionNotDeployed: EnginePopulationCommandAnswer = {
  status: EnginePopulationCommandStatus.Refused,
  failure: { code: engineDefinitionNotDeployedCode, evidence: "No population registration holds the definition version." },
};

/** Submits `command` of the population's `kind`; `name` is what the evidence of a refusal calls it. */
export async function submitPopulationCommand(
  host: EngineHost,
  kind: string,
  name: string,
  command: JsonValue & Readonly<{ commandId: string }>,
): Promise<EnginePopulationCommandAnswer> {
  const tooLong = commandIdentifierRefusal(command.commandId);
  if (tooLong !== null && (await host.population.result(command.commandId)).kind === "unknown") {
    return { status: EnginePopulationCommandStatus.Refused, failure: { ...tooLong, evidence: `${tooLong.evidence} ${earlierEvidence({})}` } };
  }
  const answer = await takenOrNot(host.population.command(kind, command));
  if (answer instanceof NotTakenError) return { status: EnginePopulationCommandStatus.NotTaken, code: answer.code };
  if ("refused" in answer) {
    return {
      status: EnginePopulationCommandStatus.Refused,
      failure: { code: answer.refused, evidence: `The population refused this sending of the ${name} (${answer.refused}). ${earlierEvidence(answer)}` },
    };
  }
  const result = populationCommandResult(host, answer);
  const { resolution } = result;
  return resolution.kind === EnginePopulationResolutionKind.Rejected && resolution.code === contentMismatchCode
    ? { status: EnginePopulationCommandStatus.IdentityConflict }
    : { status: EnginePopulationCommandStatus.Resolved, result };
}

function earlierEvidence({ earlier }: Pick<PopulationRefusal, "earlier">): string {
  if (earlier === undefined) return "No earlier one is known.";
  return earlier.kind === "settled" ? "An earlier one settled, and its result stands." : "An earlier one waits for its result.";
}

/**
 * The population's answer, a refusal for the moment only among them: the caller learns the code and asks again itself,
 * since a command records no pending state a throw could leave it in.
 */
async function takenOrNot(answer: Promise<CommandAnswer | PopulationRefusal>): Promise<CommandAnswer | PopulationRefusal | NotTakenError> {
  try {
    return await answer;
  } catch (error) {
    if (error instanceof NotTakenError) return error;
    throw error;
  }
}
