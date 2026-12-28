import { isPublicStringList } from "@bpmn-lean/platform-contracts";
import type { PublicFormValue } from "@bpmn-lean/platform-contracts";

/**
 * What a task's form says of a variable holding the engine's `value`: an Integer without its Java class, a null without
 * its type, and `unsupported` for a kind or a size the form contract does not carry, so that such a value costs its form
 * and never the task. Throws a `TypeError` for a value that is not of the form its kind names, which is damage.
 */
export function publicFormValueOf(value: unknown): Exclude<PublicFormValue, { kind: "absent" }> {
  if (typeof value !== "object" || value === null || !("kind" in value) || typeof value.kind !== "string") {
    throw new TypeError("engine value is not tagged");
  }
  const content = "value" in value ? value.value : undefined;
  switch (value.kind) {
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
    default:
      return { kind: "unsupported" };
  }
}

function isText(value: unknown): value is string {
  return typeof value === "string" && value.isWellFormed();
}
