/**
 * Conditional start evaluation: the population command `evaluateConditions` (`Kernel.Population.evaluateConditions`)
 * evaluates every root Conditional start in scope over the submitted variables alone and starts one instance at each that
 * holds (CIB-EXT-0044). A start that does not hold gives no entry; without a Conditional start in scope the command is
 * `rejected` as `no-conditional-start`. The kernel command's explicit `order` is not offered, as a broadcast's is not.
 */
import { requireWireString, snapshotValue, type EngineBinding, type JsonValue } from "./common.js";
import type { EngineHost } from "./host.js";
import {
  selectorJson,
  submitPopulationCommand,
  versionNotDeployed,
  type EngineDefinitionSelector,
  type EnginePopulationCommandAnswer,
} from "./population-command.js";

/** `variables` and `businessKey` are those of every instance the evaluation starts. */
export type EngineConditionEvaluationRequest = Readonly<{
  host: EngineHost;
  commandId: string;
  definition: EngineDefinitionSelector | null;
  variables: readonly EngineBinding[];
  businessKey: string | null;
}>;

export async function evaluateEngineStartConditions(request: EngineConditionEvaluationRequest): Promise<EnginePopulationCommandAnswer> {
  const { host } = request;
  // The caller may change its objects while the version's registration is read.
  const content = {
    commandId: requireWireString(request.commandId, "commandId"),
    variables: snapshotValue(request.variables, "variables") as unknown as JsonValue,
    ...(request.businessKey === null ? {} : { businessKey: requireWireString(request.businessKey, "businessKey") }),
  };
  const selector = await selectorJson(host, request.definition);
  if (selector === null) return versionNotDeployed;
  return submitPopulationCommand(host, "evaluateConditions", "evaluation", { ...content, ...selector });
}
