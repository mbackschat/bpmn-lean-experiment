/**
 * What a queued signal does, the scope occurrences and occurrences it names, and the refusal of one an interruption
 * removed a target of before it ran (`stale`), transcribed from `Kernel/Step/Stale.lean`. `step.ts` builds each
 * signal's work in its one switch on `SignalTag`.
 */
import {
  FailureTag, SemanticCause, failed, semanticFailure, stands, type OccurrenceName, type Outcome, type ScopeOccurrenceId, type State,
  committedOrdinal, compareIssue, compareScopeSlot, occurrenceIdParts, type OccurrenceId, scopeHead, orderedHas, orderedGetD,
  occurrenceOf, continuationBody, committed,
} from "../state.js";
import { type ElementId } from "../il/types.js";
import { locate } from "./jobs.js";
import { ctxInterruptInside, standingJobs, type Ctx } from "../hooks.js";

/**
 * An occurrence begins only in a scope occurrence that stands: a begin into one that is gone is an invariant failure,
 * never a silent begin, since whatever removes a scope occurrence also drops what would begin in it (a run an
 * interrupting catcher removes, `Compensation.dropWithin`; a queued signal, `stale`). `null` when it stands.
 */
export function requireScope(state: State, scope: ScopeOccurrenceId): Outcome | null {
  return stands(state, scope) ? null : semanticFailure(SemanticCause.Invariant, "begin-into-missing-scope");
}

/**
 * Whether the scope occurrence key `scope` was issued, as far as the counters that remain can tell: the ordinal below
 * its deepest standing ancestor is below that ancestor's counter for its element. A counter goes with its scope
 * occurrence, so of a key below a removed subtree only this is known (KD1, `stale`). A segment issued in the closure in
 * progress was issued exactly when the issue table holds it, since nothing the closure issues leaves it before the commit
 * (DC12).
 */
function scopeIssued(state: State, scope: ScopeOccurrenceId): boolean {
  for (let head = scopeHead(scope); head !== null; head = scopeHead(head[1])) {
    const [{ element, ordinal }, parent] = head;
    const committed = committedOrdinal(ordinal);
    if (committed === null) return orderedHas(state.issued, ordinal, compareIssue);
    if (stands(state, parent)) return committed < orderedGetD(state.scopeOrdinals, { parent, element }, compareScopeSlot, 0);
  }
  return true;
}

/**
 * Whether the occurrence key `id` was issued, as far as the counters that remain can tell: its scope occurrence key was
 * issued (`scopeIssued`) and, while that scope occurrence stands, its ordinal is below the scope occurrence's counter for
 * its element. A counter goes with its scope occurrence, so of a key issued in a removed one only that is known (KD1).
 * One issued in the closure in progress was issued exactly when the issue table holds it (DC12).
 */
function occurrenceIssued(state: State, id: OccurrenceId): boolean {
  const { scope, element, ordinal } = occurrenceIdParts(id);
  if (!scopeIssued(state, scope)) return false;
  const committed = committedOrdinal(ordinal);
  if (committed === null) return orderedHas(state.issued, ordinal, compareIssue);
  return !stands(state, scope) || committed < orderedGetD(state.occurrenceOrdinals, { parent: scope, element }, compareScopeSlot, 0);
}

/**
 * A signal's transition, whether it is a completion, the one kind `absorb` runs inside the micro-step, the scope
 * occurrences and occurrences it works in or on (`stale`), the scope occurrences it acts from and the occurrences it acts on
 * (`gone`), and the element it runs for, which a failure of it names (`locate`): Lean's `SignalWork`.
 */
export type SignalRun = Readonly<{
  completion: boolean; run: (state: State) => Outcome; scopes: readonly ScopeOccurrenceId[]; occurrences: readonly OccurrenceId[];
  requires: readonly ScopeOccurrenceId[]; acts: readonly OccurrenceId[]; subject: (state: State) => ElementId | null;
  /** The key of the compensation run whose readiness work the signal is and the work's ordinal in it (DC30). */
  ready: readonly [ScopeOccurrenceId, OccurrenceName, number] | null;
  /** Whether the signal changes variables, a write or a removal, which a Conditional hears (`writeAheadOfEnd`). */
  changes: boolean;
  /** Whether the signal ends work a firing of a change queued ahead of it may still need: a raise, or a loop instance's completion. */
  ends: (state: State) => boolean;
}>;

/**
 * `Kernel.Step.interruptBehind`: clear the scope occurrence `scope` its Event Sub-Process `element` interrupted, keeping
 * the jobs that Event Sub-Process stands there (`ctxInterruptInside`; R-06). They are read from the state: a later
 * receiver of the same Signal that interrupts an enclosing scope occurrence has by then withdrawn the firing's job.
 */
export function interruptBehind(ctx: Ctx, scope: ScopeOccurrenceId, element: ElementId, state: State): State {
  return ctxInterruptInside(ctx, scope, standingJobs(state, element, scope).map((job) => job.id.occurrence), null, state);
}

/** Lean's `loopInstance`: whether the occurrence `id` stands as an instance of a Multi-Instance body, which outlives it. */
export function loopInstance(state: State, id: OccurrenceId): boolean {
  const occurrence = occurrenceOf(state, id);
  return occurrence !== null && continuationBody(occurrence.continuation) !== null;
}

/**
 * `Kernel.Step.writeAheadOfEnd`: whether a micro-step's batch `works` queues a variable change ahead of a signal that ends
 * work the change's Conditional firing may still need standing, a raise or a loop instance's completion
 * (`queued-write-ahead-of-end`, INVARIANT-CHECK-REGISTER); a loop instance's producers, a delivery's locals included
 * (`deliveryLocals` in `feature/work.ts`), write in place instead.
 */
export function writeAheadOfEnd(state: State, works: readonly SignalRun[]): boolean {
  return works.some((work, index) => work.changes && works.slice(index + 1).some((later) => later.ends(state)));
}

/**
 * `Kernel.Step.stale`: whether a queued signal names a scope occurrence or an occurrence issued and since removed, which
 * an interruption's queued cancellation or interrupting begin removed after a micro-step enqueued the signal. Only a
 * begin and an `occur` name targets. A scope occurrence key reads as issued by the counter of its deepest
 * standing ancestor (`scopeIssued`), and an occurrence key by its scope occurrence's (`occurrenceIssued`), so a key below
 * a removed subtree is only known to lie below an issued one, and reads as removed (KD1); only a key its standing counter
 * has not reached fails as never issued (`gone`, `requireScope`).
 */
function stale(state: State, work: SignalRun): boolean {
  return work.scopes.some((scope) => scopeIssued(state, scope) && !stands(state, scope)) ||
    work.occurrences.some((id) => occurrenceIssued(state, id) && occurrenceOf(state, id) === null);
}

/**
 * `Kernel.Step.gone`: the invariant failure's code when a target the work acts from or on is absent: a scope occurrence
 * a write, a removal, a compensation or a compensation's failure acts from (`queued-work-scope-gone`), else the
 * occurrence a completion or a cancellation acts on (`queued-work-occurrence-gone`). The closure order runs each while its
 * target stands (#121, #151), as CIB writes an output before it destroys the execution (`ExecutionEntity.java:518-528`),
 * provided no producer's write is left queued ahead of work that ends the occurrence its firing cancels: a raise carries
 * its producer's writes to its catcher's begin (`raiseFrom` in `feature/work.ts`), a loop instance's producers write in
 * place and its completion offers them before the loop goes on (`continueAfter` in `step.ts`), and `conclude` refuses a
 * batch that still queues a change ahead of a raise or a loop instance's completion (`writeAheadOfEnd`); and a held
 * interrupting Event Sub-Process drops its start's reservation itself (`heldStart` in `feature/scopes.ts`). That check covers
 * the queued shape only; the rest is argued, not proved (INVARIANT-CHECK-REGISTER), so one that runs after its target's
 * removal, or names one never issued, is a kernel defect: never a write at the
 * instance root or in a removed scope occurrence's variable set, never dropped, and never `unsupported`, which would
 * claim CIB-LIM-0055. `null` when every target stands.
 */
function gone(state: State, work: SignalRun): string | null {
  if (work.requires.some((scope) => !stands(state, scope))) return "queued-work-scope-gone";
  return work.acts.some((id) => occurrenceOf(state, id) === null) ? "queued-work-occurrence-gone" : null;
}

/**
 * `Kernel.Step.SignalWork.perform`: run a queued signal's work, unless an interruption removed what it names first
 * (`stale`): then work an earlier firing of the input started never reaches its first wait, where CIB runs it there
 * before the interruption (CIB-LIM-0055), so the input is `unsupported` rather than committed without that work. Work
 * a target of which is absent is an invariant failure (`gone`).
 */
export function perform(work: SignalRun, state: State): Outcome {
  // dynamic-only(mechanism CIB-LIM-0055): whether an interruption overtakes queued work depends on the run's data and order
  if (stale(state, work)) return failed(FailureTag.Unsupported, "interrupted-before-wait");
  const absent = gone(state, work);
  return absent !== null ? semanticFailure(SemanticCause.Invariant, absent) : locate(work.run(state), () => work.subject(state));
}
