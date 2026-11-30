/**
 * The checked-cache build's observations: one frame per running input, holding the state last observed so each
 * micro-step is checked against the one before it, and the violations found, which `takeReport` hands over.
 */
import type { Issue, OccurrenceId, ScopeOccurrenceId, State } from "../../kernel/src/state.ts";
import { checkStep, checkWhole, isUnitKey, keyText, type Violation } from "./checked-cache-check.ts";
import { state as kernel } from "./checked-cache-kernel.ts";

/** What the build observed since the last `takeReport`. */
export type Report = Readonly<{ violations: readonly Violation[]; steps: number; starts: number; commits: number }>;

const frames: { previous: State | null }[] = [];
const book = { violations: [] as Violation[], steps: 0, starts: 0, commits: 0 };

/** An occurrence key's text is read back from its parts exactly; a scope key's, `/` where an occurrence key has `@`, is not. */
function isOccurrenceKey(text: string): boolean {
  if (text === "") return false;
  const { scope, element, ordinal } = kernel.occurrenceIdParts(text as OccurrenceId);
  return kernel.occurrenceId(scope, element, ordinal) === text;
}

const isIssue = (key: unknown): key is Issue =>
  typeof key === "number" || (typeof key === "object" && key !== null && "issuer" in key && "index" in key);

/** The order of the ordered maps of a state, by the shape of their keys: scope, occurrence, unit and issue keys. */
function order(x: unknown, y: unknown): number {
  if (typeof x === "string" && typeof y === "string") {
    return isOccurrenceKey(x) ? kernel.compareOccurrenceId(x as OccurrenceId, y as OccurrenceId)
      : kernel.compareScopeOccurrenceId(x as ScopeOccurrenceId, y as ScopeOccurrenceId);
  }
  if (isUnitKey(x) && isUnitKey(y)) return kernel.compareUnitKey(x, y);
  if (isIssue(x) && isIssue(y)) return kernel.compareIssue(x, y);
  throw new TypeError(`no key order for ${keyText(x)} and ${keyText(y)}`);
}

/** The observations since the last call, which starts the next report afresh. */
export function takeReport(): Report {
  const report: Report = { violations: [...book.violations], steps: book.steps, starts: book.starts, commits: book.commits };
  book.violations.length = 0;
  book.steps = book.starts = book.commits = 0;
  return report;
}

export function enter(before: State | null): void {
  frames.push({ previous: before });
  if (before !== null) { book.starts += 1; book.violations.push(...checkWhole(before, "start")); }
}

export function leave(after: State | null): void {
  frames.pop();
  if (after !== null) { book.commits += 1; book.violations.push(...checkWhole(after, "commit")); }
}

export function microStep(state: State): void {
  const frame = frames.at(-1);
  if (frame === undefined) return;
  book.steps += 1;
  book.violations.push(...(frame.previous === null ? checkWhole(state, "start") : checkStep(frame.previous, state, order)));
  frame.previous = state;
}
