import { decodeDefinitionVersionStartCommand, VariableValueKind } from "@bpmn-lean/platform-contracts";
import type { DefinitionVersionStartCommand } from "@bpmn-lean/platform-contracts";

export type DefinitionStartInput = Readonly<{ name: string; value: string }>;

/** What stands beside every field in which a person gives an instance its key: who sees it, since nobody can take a key back from an instance. */
export const businessKeyHelpText = "An order number or another reference. Everybody who sees a task of this instance, or of a process it calls, sees the key, and the operations group can search by it. Enter nothing confidential. Several instances may have the same key, and it cannot be changed later. Spaces before and after it are left out.";

/** The key as a start takes it. It loses the spaces around it, which nobody would see in a list; an empty field means that the instance has none. */
export function startedBusinessKey(typed: string): Readonly<{ businessKey?: string }> {
  const businessKey = typed.trim();
  if (businessKey === "" && typed !== "") throw new TypeError("The business key has only spaces. Leave the field empty for an instance without one.");
  return businessKey === "" ? {} : { businessKey };
}

/** Preserves an exact preset or validates copied explicit String rows as the public Start command. */
export function prepareDefinitionStartCommand(
  inputs: readonly DefinitionStartInput[],
  preset: DefinitionVersionStartCommand | null,
  typedKey = "",
): DefinitionVersionStartCommand {
  const key = startedBusinessKey(typedKey);
  if (preset !== null) return key.businessKey === undefined ? preset : decodeDefinitionVersionStartCommand({ ...preset, ...key });
  if (new Set(inputs.map(({ name }) => name)).size !== inputs.length) {
    throw new TypeError("Input names must be unique.");
  }
  const initialVariables = inputs.map(({ name, value }) => ({
    name, value: { kind: VariableValueKind.String, value },
  })).toSorted((left, right) => compareScalarNames(left.name, right.name));
  return decodeDefinitionVersionStartCommand({ initialVariables, ...key });
}

/** The order of the names in a request, by code points. */
export function compareScalarNames(left: string, right: string): number {
  const leftScalars = Array.from(left, (scalar) => scalar.codePointAt(0) ?? 0);
  const rightScalars = Array.from(right, (scalar) => scalar.codePointAt(0) ?? 0);
  for (let index = 0; index < Math.min(leftScalars.length, rightScalars.length); index += 1) {
    const difference = (leftScalars[index] ?? 0) - (rightScalars[index] ?? 0);
    if (difference !== 0) return difference;
  }
  return leftScalars.length - rightScalars.length;
}
