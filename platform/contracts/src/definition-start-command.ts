import type { DeepReadonly } from "@bpmn-lean/contract-types";

import {
  sameCanonicalJsonBytes,
  serializeCanonicalJsonValue,
} from "./canonical-json.js";
import {
  readOwn,
  requireExactKeys,
  requireNonemptyString,
  requireObject,
} from "./decoder-primitives.js";
import { requirePublicationVariableValue } from "./execution-publication-variable-value-decoder.js";
import type { VariableBinding } from "./execution-publications.js";
import { parseWireJson } from "./strict-json.js";
import { UndecodableValueError } from "./undecodable-value-error.js";

/** How many characters a business key has at most, as in CIB Seven's column. */
export const maximumBusinessKeyLength = 255;

/**
 * The exact Product 2 command for starting one immutable deployed definition version. `businessKey` is what the caller's
 * business calls the instance, such as an order number; several instances may have the same one. It is absent when there is
 * none, so that the bytes of a command without one, by which a repeat is recognized, are what they were before it existed.
 */
export type DefinitionVersionStartCommand = DeepReadonly<{
  businessKey?: string;
  initialVariables: VariableBinding[];
}>;

/** Strictly validates the complete public start command without selecting BPMN meaning. */
export function decodeDefinitionVersionStartCommand(
  value: unknown,
): DefinitionVersionStartCommand {
  const label = "definition version start command";
  requireObject(value, label);
  const hasKey = Object.hasOwn(value, "businessKey");
  requireExactKeys(value, label, [...(hasKey ? ["businessKey"] : []), "initialVariables"]);
  if (hasKey) requireBusinessKey(readOwn(value, "businessKey"));
  requireVariableBindings(readOwn(value, "initialVariables"), `${label}.initialVariables`);
  return value as DefinitionVersionStartCommand;
}

/** Requires named values in the one order that the platform takes, so that no name stands twice. */
export function requireVariableBindings(value: unknown, label: string): asserts value is VariableBinding[] {
  if (!isDenseArray(value)) throw new UndecodableValueError(`${label} must be a dense array`);
  const names = value.map((binding, index) => {
    const bindingLabel = `${label}[${index}]`;
    requireObject(binding, bindingLabel);
    requireExactKeys(binding, bindingLabel, ["name", "value"]);
    const name = requireNonemptyString(readOwn(binding, "name"), `${bindingLabel}.name`);
    requirePublicationVariableValue(readOwn(binding, "value"), `${bindingLabel}.value`);
    return name;
  });
  if (names.some((name, index) => index > 0 && compareScalarStrings(names[index - 1]!, name) >= 0)) {
    throw new UndecodableValueError(`${label} must use canonical strict ascending order`);
  }
}

/** A key that no start takes. The message is for the person who typed it, and names no value. */
export class InvalidBusinessKeyError extends TypeError {
  constructor() {
    super(`The business key must have 1 to ${maximumBusinessKeyLength} characters. Leave it out for an instance without one.`);
  }
}

export function requireBusinessKey(value: unknown): string {
  if (typeof value !== "string" || !value.isWellFormed() || value.length === 0 || [...value].length > maximumBusinessKeyLength) {
    throw new InvalidBusinessKeyError();
  }
  return value;
}

/** Validates and emits the sole canonical UTF-8 representation of one start command. */
export function serializeDefinitionVersionStartCommand(value: unknown): Uint8Array {
  return serializeCanonicalJsonValue(decodeDefinitionVersionStartCommand(value));
}

/** Accepts only strict JSON bytes already identical to the canonical start-command bytes. */
export function decodeCanonicalDefinitionVersionStartCommand(
  bytes: Uint8Array,
): DefinitionVersionStartCommand {
  try {
    const command = decodeDefinitionVersionStartCommand(parseWireJson(bytes));
    const canonical = serializeCanonicalJsonValue(command);
    if (!sameCanonicalJsonBytes(bytes, canonical)) throw new UndecodableValueError("noncanonical bytes");
    return command;
  } catch (error: unknown) {
    if (!(error instanceof UndecodableValueError || error instanceof InvalidBusinessKeyError || error instanceof SyntaxError)) throw error;
    throw new UndecodableValueError("malformed canonical definition start command", { cause: error });
  }
}

function isDenseArray(value: unknown): value is unknown[] {
  return Array.isArray(value) &&
    Reflect.ownKeys(value).length === value.length + 1 &&
    Reflect.ownKeys(value).every((key) => key === "length" ||
      (typeof key === "string" && /^(?:0|[1-9][0-9]*)$/u.test(key) && Number(key) < value.length));
}

function compareScalarStrings(left: string, right: string): number {
  const a = Array.from(left, (scalar) => scalar.codePointAt(0)!);
  const b = Array.from(right, (scalar) => scalar.codePointAt(0)!);
  for (let index = 0; index < Math.min(a.length, b.length); index += 1) {
    if (a[index] !== b[index]) return a[index]! - b[index]!;
  }
  return a.length - b.length;
}
