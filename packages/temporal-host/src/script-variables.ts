/**
 * What a Script is handed of the variables it can see
 * ([script semantics](../../../docs/kernel/semantics/SCRIPT-SEMANTICS-SPEC.md), item 4). Every value while its request keeps to
 * the host's bound. Above it, the names of all and the values of those alone whose names stand in the source: a name that is
 * written without an escape stands there, and a read by any other way meets the accessor that tells of it (`script-handler.ts`).
 */
import { canonicalBytes, chainCapacity } from "./capacity.js";
import type { ScriptRequest } from "./host-machine.js";
import type { Binding } from "./port.js";

/**
 * With one of these a source can name any variable without writing its name, so it is handed all or refused: that ends such a
 * Script before the step that leads to it commits, where a person can still change what they entered. A source can do so
 * without them too, which only the accessor finds.
 */
const namesAnything = ["this", "globalThis", "eval", "Function", "constructor", "\\u"];

/** The request over `variables`, the snapshot of the effect. A pure function of both, since planning and judging must agree on it. */
export function scriptRequest(request: Omit<ScriptRequest, "context">, variables: readonly Binding[]): ScriptRequest {
  const whole: ScriptRequest = { ...request, context: variables };
  const { source } = request.script;
  if (canonicalBytes(whole) <= chainCapacity.effectRequestBytes || namesAnything.some((word) => source.includes(word))) return whole;
  return { ...request, context: variables.map((variable) => source.includes(variable.name) ? variable : { name: variable.name, unnamed: true }) };
}
