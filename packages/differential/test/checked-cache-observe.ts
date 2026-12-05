/**
 * The checked-cache build's observations: one frame per running input, holding the state last observed so each
 * micro-step is checked against the one before it, each quiescent point's offer read off the offer queue against
 * `reoffer`'s, and the violations found, which `takeReport` hands over.
 */
import type { Result, State } from "../../kernel/src/state.ts";
import type { Reoffered } from "../../kernel/src/step/offer.ts";
import { checkStep, checkWhole, type Violation } from "./checked-cache-check.ts";

/** What the build observed since the last `takeReport`. */
export type Report = Readonly<{ violations: readonly Violation[]; steps: number; starts: number; commits: number; offers: number }>;

const frames: { previous: State | null }[] = [];
const book = { violations: [] as Violation[], steps: 0, starts: 0, commits: 0, offers: 0 };

/** The observations since the last call, which starts the next report afresh. */
export function takeReport(): Report {
  const report: Report = { violations: [...book.violations], steps: book.steps, starts: book.starts, commits: book.commits, offers: book.offers };
  book.violations.length = 0;
  book.steps = book.starts = book.commits = book.offers = 0;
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

/** JSON text of a value whose keys may hold big integers (issue ordinals). */
const text = (value: unknown): string => JSON.stringify(value, (_, item: unknown) => typeof item === "bigint" ? `${item}n` : item);

/** What an offer read names: its failure, nothing, or the join it fires, the scope occurrence, occurrence and unit. */
function offerText(read: Result<Reoffered | null>): string {
  if (!read.ok) return `failed ${text(read.failure)}`;
  if (read.value === null) return "none";
  const { gateway, scope, occurrence, unit } = read.value;
  return text({ gateway, scope, occurrence, unit });
}

/**
 * Lean's `Laws.Step.reofferIndexed_eq` at a quiescent point: the offer read off the offer queue (`read`) is the one
 * `reoffer` finds (`expected`), failing closed: a read that differs, or an `expected` that throws, is a violation.
 */
export function quiescent(read: Result<Reoffered | null>, expected: () => Result<Reoffered | null>): void {
  book.offers += 1;
  let want: string;
  try {
    want = offerText(expected());
  } catch (error) {
    want = `threw ${String(error)}`;
  }
  const got = offerText(read);
  if (got !== want) book.violations.push({ row: "Kernel.Step.reofferIndexed", at: "quiescent", detail: [got, want] });
}
