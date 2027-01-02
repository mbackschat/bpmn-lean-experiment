import { serializeCanonicalJsonValue } from "./canonical-json.js";
import {
  readOwn,
  requireExactKeys,
  requireObject,
} from "./decoder-primitives.js";
import { engineListMaximumMembers, engineTextMaximumBytes, engineValueMaximumBytes, utf8ByteLength } from "./engine-value-bounds.js";
import { VariableValueKind } from "./execution-publications.js";
import { UndecodableValueError } from "./undecodable-value-error.js";

/** Decodes the complete representation-neutral semantic publication value union. */
export function requirePublicationVariableValue(
  value: unknown,
  label: string,
): void {
  requireObject(value, label);
  switch (readOwn(value, "kind")) {
    case VariableValueKind.Boolean:
      exact(value, label, ["kind", "value"]);
      if (typeof readOwn(value, "value") !== "boolean") {
        throw new UndecodableValueError(`${label}.value must be Boolean`);
      }
      return;
    case VariableValueKind.Integer:
      exact(value, label, ["kind", "value"]);
      requireInteger(readOwn(value, "value"), `${label}.value`);
      return;
    case VariableValueKind.String:
      exact(value, label, ["kind", "value"]);
      requireWireString(readOwn(value, "value"), `${label}.value`);
      return;
    case VariableValueKind.StringList:
      exact(value, label, ["kind", "value"]);
      requireStringList(value, readOwn(value, "value"), label);
      return;
    case VariableValueKind.Null:
      exact(value, label, ["kind"]);
      return;
    default:
      throw new UndecodableValueError(`${label}.kind is unknown`);
  }
}

function requireInteger(value: unknown, label: string): void {
  if (
    typeof value !== "number" ||
    !Number.isSafeInteger(value) ||
    Object.is(value, -0)
  ) {
    throw new UndecodableValueError(`${label} must be a safe integer other than negative zero`);
  }
}

function requireStringList(
  taggedValue: object,
  value: unknown,
  label: string,
): void {
  if (!isDenseArray(value) || value.length > engineListMaximumMembers) {
    throw new UndecodableValueError(`${label}.value must be a dense list of at most ${engineListMaximumMembers} strings`);
  }
  value.forEach((member, index) => {
    const decoded = requireWireString(member, `${label}.value[${index}]`);
    if (utf8ByteLength(decoded) > engineTextMaximumBytes) {
      throw new UndecodableValueError(`${label}.value[${index}] exceeds ${engineTextMaximumBytes} UTF-8 bytes`);
    }
  });
  if (serializeCanonicalJsonValue(taggedValue).byteLength > engineValueMaximumBytes) {
    throw new UndecodableValueError(`${label} exceeds ${engineValueMaximumBytes} canonical UTF-8 bytes`);
  }
}

function requireWireString(value: unknown, label: string): string {
  if (typeof value !== "string" || !value.isWellFormed()) {
    throw new UndecodableValueError(`${label} must contain well-formed Unicode`);
  }
  return value;
}

function isDenseArray(value: unknown): value is unknown[] {
  return Array.isArray(value) &&
    Reflect.ownKeys(value).length === value.length + 1 &&
    Reflect.ownKeys(value).every((key) =>
      key === "length" ||
      (typeof key === "string" && /^(?:0|[1-9][0-9]*)$/u.test(key) && Number(key) < value.length)
    );
}

function exact(value: object, label: string, keys: readonly string[]): void {
  requireExactKeys(value, label, keys);
}
