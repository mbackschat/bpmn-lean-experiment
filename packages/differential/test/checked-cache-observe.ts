/**
 * The checked-cache build's observations: one frame per running input, holding the state last observed so each
 * micro-step is checked against the one before it, and the violations found, which `takeReport` hands over.
 */
import type { State } from "../../kernel/src/state.ts";
import { checkStep, checkWhole, type Violation } from "./checked-cache-check.ts";

/** What the build observed since the last `takeReport`. */
export type Report = Readonly<{ violations: readonly Violation[]; steps: number; starts: number; commits: number }>;

const frames: { previous: State | null }[] = [];
const book = { violations: [] as Violation[], steps: 0, starts: 0, commits: 0 };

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
  book.violations.push(...(frame.previous === null ? checkWhole(state, "start") : checkStep(frame.previous, state)));
  frame.previous = state;
}
