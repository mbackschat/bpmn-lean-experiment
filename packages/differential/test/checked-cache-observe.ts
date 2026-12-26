/**
 * The checked-cache build's observations: one frame per running input, holding the state last observed so each
 * micro-step is checked against the one before it, each quiescent point's round read off the offer queue against
 * `readyJoins`', and the violations found, which `takeReport` hands over.
 */
import type { Result, State } from "../../kernel/src/state.ts";
import type { SlotKey } from "../../kernel/src/step/offer.ts";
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

/** What a round read names: its failure, or the join slots it fires, in order. */
function roundText(read: Result<readonly SlotKey[]>): string {
  return read.ok ? text(read.value) : `failed ${text(read.failure)}`;
}

/**
 * Lean's `Laws.Step.readyIndexed_eq` at a quiescent point: the round read off the offer queue (`read`) is the one
 * `readyJoins` finds (`expected`), failing closed: a read that differs, or an `expected` that throws, is a violation.
 */
export function quiescent(read: Result<readonly SlotKey[]>, expected: () => Result<readonly SlotKey[]>): void {
  book.offers += 1;
  let want: string;
  try {
    want = roundText(expected());
  } catch (error) {
    want = `threw ${String(error)}`;
  }
  const got = roundText(read);
  if (got !== want) book.violations.push({ row: "Kernel.Step.readyIndexed", at: "quiescent", detail: [got, want] });
}
