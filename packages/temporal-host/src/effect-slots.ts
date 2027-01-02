/**
 * Which open effects of an instance have an Activity. There are `pendingActivities` slots, and every further effect stands in
 * a line. Nothing tells a Workflow whether a Worker took its Activity, so a slot is only lent: one whose Activity nobody
 * takes in time comes back, by Temporal's schedule-to-start timeout, which never ends an Activity that a Worker took
 * (`temporal-premises.temporal-test.ts`), and its effect goes to the line again. Steps that nobody serves therefore never keep
 * one that is served waiting for ever. The kernel takes no part: which effect starts first means nothing to a model.
 *
 * Most slots are lent for long, since each return writes about five Events and drops the details a handler left in heartbeats.
 * The others are lent for a short time, and `forNew` of them go to effects that had none yet as long as there are any. So such
 * a one waits for a short loan to end and for those that came before it, but not for the effects that gave a slot back.
 *
 * A step also gives its slot back where Workers took each attempt and its handler answered none within the time of a call: then the
 * Worker ends the Activity with an attempt that ran out, once the Activity is `longMs` old (`handler-errors.ts`). At that moment
 * no attempt is under way, so this ends no call that still has its time.
 *
 * The count of a handler's errors outlasts the return (`Returned`), or one that always throws would never become an incident
 * where its Worker is slow to take the next attempt.
 */
import { chainCapacity } from "./capacity.js";
import { assertNever, hostWork, WorkKind } from "./host-machine.js";
import type { HostSnapshot } from "./host-contract.js";
import type { HostView } from "./port.js";

/** How many of the slots are lent for `longMs`, how many of the others at least to effects that had none yet, and how long each kind is. */
export interface LoanTerms {
  readonly longSlots: number;
  readonly forNew: number;
  readonly longMs: number;
  readonly shortMs: number;
}

/**
 * `longMs` also bounds how long an untaken Activity keeps a Run that has to continue as new. That Run still fires its Timers,
 * and callers may have filled it to `callerHistoryEvents`: 35,000 Events are left to Temporal's limit, about ten a second for
 * an hour, but only one in two seconds for a day. `shortMs` exceeds `untakenAfterMs`. Both are judgements of 2026-12-28.
 */
export const loanTerms: LoanTerms = { longSlots: 24, forNew: 4, longMs: 3_600_000, shortMs: 600_000 };

/** A slot in use: for how long it was lent, when, and whether to an effect that had given one back. */
export interface Loan {
  readonly forMs: number;
  readonly atMs: number;
  readonly again: boolean;
}

/** What is known of an effect that gave a slot back. */
export interface Returned {
  /** Since when no Worker took it, `null` where one had it to the last, so that nothing says so. */
  readonly sinceMs: number | null;
  /** How many errors its handler threw in this run, `null` as long as no Worker ever took it, and then `sinceMs` is a time. */
  readonly handlerErrors: number | null;
}

/** Why a slot came back. */
export enum LoanEnd {
  /** No Worker took the effect's Activity, or the attempt after its last, in time. */
  Untaken = "untaken",
  /** Its handler had the time of its last call and did not answer. */
  Unanswered = "unanswered",
}

/** How a loan ended. `handlerErrors` is `null` where no Worker took any attempt of the Activity, and else the count the last one left, 0 where it left none. */
export type EndedLoan =
  | { readonly by: LoanEnd.Untaken; readonly handlerErrors: number | null }
  | { readonly by: LoanEnd.Unanswered; readonly handlerErrors: number };

/** An effect in the line since `atMs`, or one that gave a slot back then and has another; `back` is `null` for one that gave none back. */
export interface Standing {
  readonly atMs: number;
  readonly back: Returned | null;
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
  for (const key of due) if (!next.has(key)) next.set(key, { atMs: nowMs, back: null });
  return next;
}

/**
 * When an effect's turn is, compared with the others'. One that gave a slot back goes behind those that never had one, but
 * only behind those that come within the next `longMs`: were every newcomer to go first, enough of them would keep it waiting
 * for ever, though its Worker runs by now.
 */
const turn = ({ atMs, back }: Standing, { longMs }: LoanTerms): number => back === null ? atMs : atMs + longMs;

/** The effects of `due`, all of which stand in `line`, that start at `nowMs`, in order, each with its slot. */
export function lend(terms: LoanTerms, line: Line, due: readonly string[], loans: readonly Loan[], nowMs: number): readonly { readonly key: string; readonly loan: Loan }[] {
  const { longSlots, forNew, longMs, shortMs } = terms;
  const waiting = due.map((key) => ({ key, standing: line.get(key)! })).sort((one, other) => turn(one.standing, terms) - turn(other.standing, terms));
  const held = [...loans];
  const lent: { readonly key: string; readonly loan: Loan }[] = [];
  while (held.length < chainCapacity.pendingActivities && waiting.length > 0) {
    const forMs = held.filter((loan) => loan.forMs === longMs).length < longSlots ? longMs : shortMs;
    const shared = chainCapacity.pendingActivities - longSlots - forNew;
    const newOnly = forMs === shortMs && held.filter((loan) => loan.forMs === shortMs && loan.again).length >= shared;
    const [next] = waiting.splice(newOnly ? Math.max(0, waiting.findIndex(({ standing }) => standing.back === null)) : 0, 1);
    const loan = { forMs, atMs: nowMs, again: next!.standing.back !== null };
    held.push(loan);
    lent.push({ key: next!.key, loan });
  }
  return lent;
}

/**
 * How the effect stands whose `loan` came back at `nowMs` by `end`, and which stood as `before`. One that was taken before is
 * untaken since the attempt after that, which began to wait `forMs` ago or a little earlier.
 */
export function givenBack(before: Standing | undefined, loan: Loan, nowMs: number, end: EndedLoan): Standing {
  const had = before?.back ?? null;
  const handlerErrors = end.handlerErrors === null ? had?.handlerErrors ?? null : Math.max(had?.handlerErrors ?? 0, end.handlerErrors);
  return { atMs: nowMs, back: { sinceMs: untakenSinceMs(had, loan, nowMs, end), handlerErrors } };
}

function untakenSinceMs(had: Returned | null, { forMs, atMs }: Loan, nowMs: number, end: EndedLoan): number | null {
  switch (end.by) {
    case LoanEnd.Untaken: return end.handlerErrors === null ? had?.sinceMs ?? atMs : nowMs - forMs;
    case LoanEnd.Unanswered: return null;
  }
  return assertNever(end);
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
      const back = line.get(key)?.back ?? null;
      return back === null ? [] : [{ occurrence, sinceMs: back.sinceMs, taken: back.handlerErrors !== null }];
    }),
  };
}
