import { decodeDeployedDefinitionVersion } from "./deployed-definition-decoder.js";
import { readOwn, requireExactKeys, requireNonemptyString, requireObject } from "./decoder-primitives.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";

/** Decodes one semantic Process-instance identity and its exact definition. */
export function decodePublicProcessInstanceIdentity(
  value: unknown,
  label = "instance",
): PublicProcessInstanceIdentity {
  requireObject(value, label);
  requireExactKeys(value, label, ["definition", "processInstanceId"]);
  return {
    processInstanceId: requireNonemptyString(
      readOwn(value, "processInstanceId"),
      `${label}.processInstanceId`,
    ),
    definition: decodeDeployedDefinitionVersion(
      readOwn(value, "definition"),
      `${label}.definition`,
    ),
  };
}
