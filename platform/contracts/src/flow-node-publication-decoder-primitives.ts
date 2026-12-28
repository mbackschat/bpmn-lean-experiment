import { readOwn, requireExactKeys, requirePositiveSafeInteger } from "./decoder-primitives.js";
import { ProcessStop } from "./execution-publications.js";

/** Reads the `unavailable` arm of either publication's result, which alone may tell that the instance ended for good. */
export function requireUnavailablePublication(value: object, label: string): void {
  if (Object.hasOwn(value, "paused")) {
    requireExactKeys(value, label, ["kind", "paused"]);
    if (readOwn(value, "paused") !== true) throw new TypeError(`${label}.paused is true or left out`);
    return;
  }
  if (!Object.hasOwn(value, "stopped")) return requireExactKeys(value, label, ["kind"]);
  requireExactKeys(value, label, ["kind", "stopped"]);
  if (readOwn(value, "stopped") !== ProcessStop.EndedOutsideEngine) {
    throw new TypeError(`${label}.stopped is no reason an unavailable publication has`);
  }
}

/** Reads the `gap` arm of either publication's result for a reader that stands at `afterRevision`. */
export function requireGapPublication(value: object, afterRevision: number, label: string): void {
  requireExactKeys(value, label, ["kind", "retainedAfterRevision", "early"]);
  if (requirePositiveSafeInteger(readOwn(value, "retainedAfterRevision"), `${label}.retainedAfterRevision`) <= afterRevision) {
    throw new TypeError(`${label}.retainedAfterRevision leaves nothing out`);
  }
  if (typeof readOwn(value, "early") !== "boolean") throw new TypeError(`${label}.early must be a boolean`);
}

export function compareFlowNodeCanonicalStrings(
  left: string,
  right: string,
): number {
  const leftScalars = Array.from(left, (scalar) => scalar.codePointAt(0)!);
  const rightScalars = Array.from(right, (scalar) => scalar.codePointAt(0)!);
  const length = Math.min(leftScalars.length, rightScalars.length);
  for (let index = 0; index < length; index += 1) {
    const difference = leftScalars[index]! - rightScalars[index]!;
    if (difference !== 0) return difference < 0 ? -1 : 1;
  }
  return Math.sign(leftScalars.length - rightScalars.length);
}

export function isDenseFlowNodeArray(value: unknown): value is unknown[] {
  return Array.isArray(value) && Reflect.ownKeys(value).length === value.length + 1 &&
    Reflect.ownKeys(value).every((key) => key === "length" ||
      (typeof key === "string" && /^(?:0|[1-9][0-9]*)$/u.test(key) && Number(key) < value.length));
}
