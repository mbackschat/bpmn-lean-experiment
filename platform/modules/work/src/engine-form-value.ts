import { createHash } from "node:crypto";

import { isPublicStringList } from "@bpmn-lean/platform-contracts";
import type { PublicFormValue, StructuredFieldV1 } from "@bpmn-lean/platform-contracts";

/** Every kind of value the engine publishes. */
type EngineValueKind =
  | "null" | "string" | "boolean" | "integer" | "stringList"
  | "decimal" | "double" | "date" | "list" | "map" | "opaque";

/** A task's variable as the engine's gateway gives it: a kind it adds is no longer one of these, and so a type error there. */
export type EngineInputVariable = Readonly<{ name: string; value: Readonly<{ kind: EngineValueKind; [part: string]: unknown }> }>;

/**
 * What a task's form says of a variable holding the engine's `value`: an Integer without its Java class, a null without
 * its type, and `unsupported` for a kind or a size the form contract does not carry, so that such a value costs its form
 * and never the task. Throws a `TypeError` for a value of an unknown kind or not of the form its kind names: damage.
 */
export function publicFormValueOf(value: unknown): Exclude<PublicFormValue, { kind: "absent" }> {
  if (typeof value !== "object" || value === null || !("kind" in value) || typeof value.kind !== "string") {
    throw new TypeError("engine value is not tagged");
  }
  const content = "value" in value ? value.value : undefined;
  const kind = value.kind as EngineValueKind;
  switch (kind) {
    case "null":
      return { kind: "null" };
    case "string":
      if (!isText(content)) throw new TypeError("invalid string value");
      return { kind: "string", value: content };
    case "boolean":
      if (typeof content !== "boolean") throw new TypeError("invalid Boolean value");
      return { kind: "boolean", value: content };
    case "integer":
      if (typeof content !== "number" || !Number.isSafeInteger(content) || Object.is(content, -0)) {
        throw new TypeError("invalid integer value");
      }
      return { kind: "integer", value: content };
    case "stringList":
      if (!Array.isArray(content) || !content.every(isText)) throw new TypeError("invalid string-list value");
      return isPublicStringList(content) ? { kind: "stringList", value: [...content] } : { kind: "unsupported" };
    case "decimal":
    case "double":
    case "date":
    case "list":
    case "map":
    case "opaque":
      return { kind: "unsupported" };
    default:
      kind satisfies never;
      throw new TypeError("unknown kind of engine value");
  }
}

/**
 * The version of a field's value (`valueVersions`), which another value that a person can tell from it does not share: of
 * the engine's own `value` where the form cannot show it, and else of what the form shows. An item without a value shows
 * its field's default, so it has the version of that default as it would be stored, and without one that of null.
 */
export function formValueVersion(shown: PublicFormValue, value: unknown, defaultValue: StructuredFieldV1["defaultValue"] = null): string {
  const told = shown.kind === "unsupported" ? value : shown.kind === "absent" ? storedAs(defaultValue) : shown;
  return createHash("sha256").update(JSON.stringify(told)).digest("base64url").slice(0, 22);
}

function storedAs(value: StructuredFieldV1["defaultValue"]): Exclude<PublicFormValue, { kind: "absent" | "unsupported" }> {
  if (value === null) return { kind: "null" };
  if (typeof value === "string") return { kind: "string", value };
  if (typeof value === "boolean") return { kind: "boolean", value };
  if (typeof value === "number") return { kind: "integer", value };
  return { kind: "stringList", value: [...value] };
}

function isText(value: unknown): value is string {
  return typeof value === "string" && value.isWellFormed();
}
