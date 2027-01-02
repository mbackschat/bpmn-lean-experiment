import { readOwn, requireExactKeys, requireNonnegativeSafeInteger, requireObject, requireString } from "./decoder-primitives.js";

/**
 * What the file of a version says of the days that the history of an ended instance is kept. An unreadable value is told with its text, which
 * can be empty, and is never taken for none: whoever wrote it wants something kept.
 */
export type StatedHistoryDays =
  | Readonly<{ kind: "days"; days: number }>
  | Readonly<{ kind: "none" }>
  | Readonly<{ kind: "notUnderstood"; text: string }>;

/** The same of a stored version, whose file perhaps nobody has read for its days yet, or nobody can read now. Only "none" means that the file names no days. */
export type VersionHistoryDays = StatedHistoryDays | Readonly<{ kind: "notRead" }>;

export function decodeStatedHistoryDays(value: unknown, label: string): StatedHistoryDays {
  requireObject(value, label);
  const kind = readOwn(value, "kind");
  switch (kind) {
    case "days":
      requireExactKeys(value, label, ["days", "kind"]);
      return { kind, days: requireNonnegativeSafeInteger(readOwn(value, "days"), `${label}.days`) };
    case "none":
      requireExactKeys(value, label, ["kind"]);
      return { kind };
    case "notUnderstood":
      requireExactKeys(value, label, ["kind", "text"]);
      return { kind, text: requireString(readOwn(value, "text"), `${label}.text`) };
    default:
      throw new TypeError(`${label}.kind is unknown`);
  }
}

export function decodeVersionHistoryDays(value: unknown, label: string): VersionHistoryDays {
  requireObject(value, label);
  if (readOwn(value, "kind") !== "notRead") return decodeStatedHistoryDays(value, label);
  requireExactKeys(value, label, ["kind"]);
  return { kind: "notRead" };
}
