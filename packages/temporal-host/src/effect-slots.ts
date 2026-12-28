/**
 * Which open effects of an instance have an Activity. There are `pendingActivities` slots, and every further effect stands in
 * a line. Nothing tells a Workflow whether a Worker took its Activity, so a slot is only lent: one whose Activity nobody
 * takes in time comes back, by Temporal's schedule-to-start timeout, which never ends an Activity that a Worker took
 * (`temporal-premises.temporal-test.ts`), and its effect goes to the line again. Steps that nobody serves therefore never keep
 * one that is served waiting for ever. The kernel takes no part: which effect starts first means nothing to a model.
 *
 * Most slots are lent for long, since each return writes about five Events and drops what the attempts left in heartbeats. The
 * others are lent for a short time, so that some come back soon however many steps nobody serves.
 */
import { chainCapacity } from "./capacity.js";
import { hostWork, WorkKind } from "./host-machine.js";
import type { HostSnapshot } from "./host-contract.js";
import type { HostView } from "./port.js";

/** How many of the slots are lent for `longMs`, and how long each kind is. */
export interface LoanTerms {
  readonly longSlots: number;
  readonly longMs: number;
  readonly shortMs: number;
}

/**
 * `longMs` also bounds how long an untaken Activity keeps a Run that has to continue as new. That Run still fires its Timers,
 * and callers may have filled it to `callerHistoryEvents`: 35,000 Events are left to Temporal's limit, about ten a second for
 * an hour, but only one in two seconds for a day. `shortMs` exceeds `untakenAfterMs`. Both are judgements of 2026-12-28.
 */
export const loanTerms: LoanTerms = { longSlots: 24, longMs: 3_600_000, shortMs: 600_000 };

/** A slot in use: for how long it was lent, and when. */
export interface Loan {
  readonly forMs: number;
  readonly atMs: number;
}

/**
 * An effect in the line, or one that gave a slot back and has another. `sinceMs` is since when no Worker took it, `null` for one
 * that gave none back.
 */
export interface Standing {
  readonly atMs: number;
  readonly sinceMs: number | null;
}

/** By effect key. */
export type Line = ReadonlyMap<string, Standing>;

/** The line without what `view` asks for no more, and with the effects of `due` that did not stand in it, from `nowMs` on. */
export function linedUp(line: Line, view: HostView, due: readonly string[], nowMs: number): Line {
  const next = new Map<string, Standing>();
  for (const wait of view.openWaits) {
    const work = hostWork(wait);
    const standing = work === null ? undefined : line.get(work.key);
    if (work !== null && standing !== undefined) next.set(work.key, standing);
  }
  for (const key of due) if (!next.has(key)) next.set(key, { atMs: nowMs, sinceMs: null });
  return next;
}

/**
 * When an effect's turn is, compared with the others'. One that gave a slot back goes behind those that never had one, but
 * only behind those that come within the next `longMs`: were every newcomer to go first, enough of them would keep it waiting
 * for ever, though its Worker runs by now.
 */
const turn = ({ atMs, sinceMs }: Standing, { longMs }: LoanTerms): number => sinceMs === null ? atMs : atMs + longMs;

/** The effects of `due`, all of which stand in `line`, that start now, in order, and for how long each has its slot. */
export function lend(terms: LoanTerms, line: Line, due: readonly string[], loans: readonly Loan[]): readonly { readonly key: string; readonly forMs: number }[] {
  const { longSlots, longMs, shortMs } = terms;
  let long = loans.filter(({ forMs }) => forMs === longMs).length;
  return due.map((key) => ({ key, turn: turn(line.get(key)!, terms) })).sort((one, other) => one.turn - other.turn)
    .slice(0, Math.max(0, chainCapacity.pendingActivities - loans.length)).map(({ key }) => ({ key, forMs: long++ < longSlots ? longMs : shortMs }));
}

/**
 * How the effect stands whose `loan` ended untaken at `nowMs`, and which stood as `before`. A later attempt has a time of its
 * own to be taken in, so a loan that took longer than its time had an attempt that a Worker took, and what came before that
 * counts no more. The first retry comes after a second at the earliest (`transportRetry`).
 */
export function givenBack(before: Standing | undefined, { forMs, atMs }: Loan, nowMs: number): Standing {
  const untakenSince = nowMs - forMs;
  return { atMs: nowMs, sinceMs: before === undefined || before.sinceMs === null || untakenSince >= atMs + 1_000 ? untakenSince : before.sinceMs };
}

/** What a reader is told: `rests` says whether the effect has an Activity or is held, so that it does not wait for a slot. */
export function slotsOf(line: Line, view: HostView, rests: (key: string) => boolean, nowMs: number): HostSnapshot["slots"] {
  const effects = view.openWaits.flatMap((wait) => {
    const work = hostWork(wait);
    return work?.kind === WorkKind.Effect ? [{ occurrence: wait.id, key: work.key, dueMs: work.dueMs }] : [];
  });
  return {
    waiting: effects.filter(({ key, dueMs }) => !rests(key) && (line.has(key) || dueMs === null || dueMs <= nowMs)).length,
    givenBack: effects.flatMap(({ occurrence, key }) => {
      const sinceMs = line.get(key)?.sinceMs ?? null;
      return sinceMs === null ? [] : [{ occurrence, sinceMs }];
    }),
  };
}
