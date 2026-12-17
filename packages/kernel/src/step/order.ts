/**
 * The run log and the choice of a closure's next unit (DC4), transcribed from `Kernel/Step/Order.lean`. A closure's
 * queued work is content keyed by unit key, which holds no order of entry; when each unit ran is the run log's, which
 * lives outside `State`, in the value `settle` in `step.ts` threads, so no unit's body can read it: the token schedule
 * index (`TokenQueue`) and, under `declarationDepthFirst`, the position order (`issuerOrder`, DC13) read it only through
 * `orderKey`, the commit only through `runPositions`, `runPosition` for each unit (`compact` and `orderJournal` in
 * `step/commit.ts`; Lean's commit calls `RunLog.runPosition` in `byRun`). Signals run in breadth-first
 * key order, which reads no log. Every choice picks the least entry under a strict total order that ends in the unit key
 * itself, so no choice reads the iteration order of a unit-keyed map (KD7).
 */
import { assertNever, BranchSchedule, elementActivity, programElement } from "../il/types.js";
import { type Ctx, unranked } from "../hooks.js";
import {
  breadthUnitKey, compareOccurrenceId, compareScopeOccurrenceId, compareUnitKey, idle, occurrenceOf, root, scopeList, freshIssue, type Issue, type IssueTable, occurrenceIdParts, orderedEntries, orderedErase, orderedGet,
  orderedGetD, orderedHas, orderedInsert, orderedMaxKey, orderedMinKey, orderedSize, type OrderedMap, type Parked,
  parkedReported, positionUnit, type Signal, type State, type Token, tokenUnit, type UnitKey, compareParkedPlace, type ParkedIndex,
  type ParkedPlace, placeOfArrival, type ScopeOccurrence,
  activationRoleIsElement,
} from "../state.js";
import { oneAtATime, type SlotKey } from "./offer.js";

/** Lean's `RunLog`: the position at which each unit of the closure ran, from 0. */
export type RunLog = Readonly<{ positions: OrderedMap<UnitKey, number> }>;

export const emptyRunLog: RunLog = { positions: null };

/** Lean's `RunLog.record`: record that `unit` ran next. */
export function runRecord(log: RunLog, unit: UnitKey): RunLog {
  return { positions: orderedInsert(log.positions, unit, orderedSize(log.positions), compareUnitKey) };
}

/**
 * Lean's `RunLog.runPosition`: the position at which `unit` ran, the log's one reader. A unit that has not run reads the
 * log's size, the position it takes once it has, so the running unit, which `settle` records after its micro-step, ranks
 * after every unit that ran (DC13).
 */
export function runPosition(log: RunLog, unit: UnitKey): number {
  return orderedGet(log.positions, unit, compareUnitKey) ?? orderedSize(log.positions);
}

/**
 * `runPosition` under `log` for each of many units, as the commit reads it for every unit of a closure: a unit given as
 * the key object the log recorded it under is found by identity, any other by `runPosition`, so every read equals
 * `runPosition(log, unit)`. Searching the log for each transition and each issuing unit was a fifth of a long closure's
 * commit (`automatic-loop-tail-at-closure-bound`, 2026-11-30).
 */
export function runPositions(log: RunLog): (unit: UnitKey) => number {
  const recorded = new Map<UnitKey, number>();
  for (const [unit, position] of orderedEntries(log.positions)) recorded.set(unit, position);
  return (unit) => recorded.get(unit) ?? runPosition(log, unit);
}

/**
 * Lean's `orderKey`: the place of the `index`th thing the unit `unit` made, a queued entry or an issue (DC4, DC13): the
 * position at which `unit` ran, then `index`.
 */
export function orderKey(log: RunLog, unit: UnitKey, index: number): readonly [number, number] {
  return [runPosition(log, unit), index];
}

/**
 * Lean's `queuedKey`: a queued entry's place in the order the closure runs tokens, its `orderKey` under the unit that
 * queued it, at its index in that unit's batch; a root key, which no unit queued, its own run position.
 */
function queuedKey(log: RunLog, key: UnitKey): readonly [number, number] {
  return key.parent === null || key.step === null ? orderKey(log, key, 0) : orderKey(log, key.parent, key.step.index);
}

/** Lean's `TokenPlace`: a queued token's place in token order, its `queuedKey`, then its unit key (DC21). */
type TokenPlace = Readonly<{ position: number; index: number; unit: UnitKey }>;

function compareTokenPlace(a: TokenPlace, b: TokenPlace): number {
  return a.position - b.position || a.index - b.index || compareUnitKey(a.unit, b.unit);
}

/** Lean's `tokenPlace`: the place of the queued entry `key` in token order under `log`. */
function tokenPlace(log: RunLog, key: UnitKey): TokenPlace {
  const [position, index] = queuedKey(log, key);
  return { position, index, unit: key };
}

/**
 * Lean's `TokenQueue`: the token schedule index (DC21, DC29), the place in token order of every token the closure queued,
 * which `settle` in `step.ts` threads beside the run log and never `State` holds. A removal inside a body cannot reach it,
 * so it may keep the place of a token gone, which a read skips (`tokenQueueNext`).
 */
export type TokenQueue = Readonly<{ places: OrderedMap<TokenPlace, true> }>;

/** Lean's `TokenQueue.ofQueued`: the index of the tokens `queued` holds, under `log`: their keys read as a set. */
export function tokenQueueOf(log: RunLog, queued: OrderedMap<UnitKey, Token>): TokenQueue {
  let places: OrderedMap<TokenPlace, true> = null;
  for (const [key] of orderedEntries(queued)) places = orderedInsert(places, tokenPlace(log, key), true, compareTokenPlace);
  return { places };
}

/**
 * Lean's `TokenQueue.next`: the token the index places first, the last when `newest`, among those `queued` holds, and the
 * index without the places of tokens gone it skipped.
 */
export function tokenQueueNext(
  queue: TokenQueue, queued: OrderedMap<UnitKey, Token>, newest: boolean,
): readonly [readonly [UnitKey, Token] | undefined, TokenQueue] {
  let places = queue.places;
  for (;;) {
    const place = newest ? orderedMaxKey(places) : orderedMinKey(places);
    if (place === undefined) return [undefined, { places }];
    const token = orderedGet(queued, place.unit, compareUnitKey);
    if (token !== undefined) return [[place.unit, token], { places }];
    places = orderedErase(places, place, compareTokenPlace);
  }
}

/**
 * Lean's `TokenQueue.ran`: the index once the unit `unit` ran and the log `log` recorded it, without the place of `unit`
 * once `queued` no longer holds it, so a taken token's place never outlives it (under `declarationDepthFirst` the newest
 * place is read first, and a closure that runs one token after another would otherwise grow the index with the closure),
 * with the place of each token it queued, read off `queued` by index from 0 (`tokenUnit`) until an index holds none.
 */
export function tokenQueueRan(queue: TokenQueue, log: RunLog, unit: UnitKey, queued: OrderedMap<UnitKey, Token>): TokenQueue {
  let places = orderedHas(queued, unit, compareUnitKey) ? queue.places : orderedErase(queue.places, tokenPlace(log, unit), compareTokenPlace);
  for (let index = 0; index < orderedSize(queued); index += 1) {
    const key = tokenUnit(unit, index);
    if (!orderedHas(queued, key, compareUnitKey)) break;
    places = orderedInsert(places, tokenPlace(log, key), true, compareTokenPlace);
  }
  return { places };
}

/** Lean's `least`: the least of `entries` under `before`, `undefined` for none. */
function least<T>(before: (a: UnitKey, b: UnitKey) => boolean, entries: readonly (readonly [UnitKey, T])[]): readonly [UnitKey, T] | undefined {
  let found: readonly [UnitKey, T] | undefined;
  for (const entry of entries) if (found === undefined || before(entry[0], found[0])) found = entry;
  return found;
}

/** Lean's `firstBreadth`: the queued signal first in breadth-first key order, which reads no log. */
export function firstBreadth(queued: OrderedMap<UnitKey, Signal>): readonly [UnitKey, Signal] | undefined {
  // Linear in the queued signals, once per micro-step: priced debt in docs/PLAN.md#k0-landing-ledger.
  return least((a, b) => breadthUnitKey(a, b) < 0, orderedEntries(queued));
}

/**
 * Lean's `issuerOrder`: the closure's order of units under `schedule`, which orders the pending positions its units issued
 * (DC13, `issueNotAfter`): under `orderInvariant` breadth first, which reads no log, so no body's order depends on the
 * schedule; under `declarationDepthFirst` the order the units ran (`orderKey`), then the key itself, a total order.
 */
export function issuerOrder(schedule: BranchSchedule, log: RunLog): (a: UnitKey, b: UnitKey) => number {
  switch (schedule) {
    case BranchSchedule.OrderInvariant:
      return breadthUnitKey;
    case BranchSchedule.DeclarationDepthFirst:
      return (a, b) => orderKey(log, a, 0)[0] - orderKey(log, b, 0)[0] || compareUnitKey(a, b);
  }
  return assertNever(schedule);
}

/**
 * Lean's `issueRanks`: a fresh issue's place in the closure's run order under `schedule` (DC13): under
 * `declarationDepthFirst` its `orderKey`, the order positions take there; under `orderInvariant` none, `[0, 0]`, so no
 * body's content reads the log (DC16). A committed issue, which no unit of the closure issued, `[0, 0]`.
 */
export function issueRanks(schedule: BranchSchedule, log: RunLog): (issued: IssueTable, issue: Issue) => readonly [number, number] {
  switch (schedule) {
    case BranchSchedule.OrderInvariant:
      return unranked;
    case BranchSchedule.DeclarationDepthFirst:
      return (issued, issue) => {
        const fresh = freshIssue(issue);
        return fresh === null ? unranked() : orderKey(log, positionUnit(issued, fresh), fresh.index);
      };
  }
  return assertNever(schedule);
}

/**
 * Lean's `parkedRank`: the rank of an arrival's issue in a settle record under `log`, a fresh issue's unit's run position
 * (`orderKey`), so the record orders fresh arrivals as `issuerOrder` does under `declarationDepthFirst`; a committed
 * issue, which no record holds, 0.
 */
function parkedRank(log: RunLog, state: State, issue: Issue): number {
  const fresh = freshIssue(issue);
  return fresh === null ? 0 : orderKey(log, positionUnit(state.issued, fresh), 0)[0];
}

/** The place of the arrival `waiting` in a settle record under `log`. */
function runPlace(log: RunLog, state: State, waiting: Parked): ParkedPlace {
  const rank = parkedRank(log, state, occurrenceIdParts(waiting.occurrence).ordinal);
  return placeOfArrival(rank, waiting.occurrence, waiting.flow, (issue) => positionUnit(state.issued, issue));
}

/**
 * Lean's `rereadOne`: the record `runs` with the arrival `waiting` re-read from `state`, at its place when `state` parks
 * it with a fresh issue, else without it.
 */
function rereadOne(log: RunLog, state: State, runs: ParkedIndex, waiting: Parked): ParkedIndex {
  const place = runPlace(log, state, waiting);
  return orderedGet(state.slots.parked, waiting.occurrence, compareOccurrenceId)?.flow === waiting.flow
      && freshIssue(occurrenceIdParts(waiting.occurrence).ordinal) !== null
    ? orderedInsert(runs, place, true, compareParkedPlace)
    : orderedErase(runs, place, compareParkedPlace);
}

/**
 * Lean's `rereadRuns`: the settle record once the unit `unit` ran and `log` recorded it, the arrivals it reported
 * (`FeatureSlots.parkedBy`) re-read from the state it left, the only arrivals whose parking it changed. Under
 * `orderInvariant`, whose bodies read no record (`unitCtx`), it is kept as it is.
 */
export function rereadRuns(schedule: BranchSchedule, runs: ParkedIndex, log: RunLog, unit: UnitKey, state: State): ParkedIndex {
  switch (schedule) {
    case BranchSchedule.OrderInvariant:
      return runs;
    case BranchSchedule.DeclarationDepthFirst:
      return orderedGetD(state.slots.parkedBy, unit, compareUnitKey, []).reduce((record, waiting) => rereadOne(log, state, record, waiting), runs);
  }
  return assertNever(schedule);
}

/**
 * Lean's `seededRuns`: the settle record a closure starts from after its first unit, every reported arrival re-read from
 * `state`, whose closure parked no fresh arrival before that unit, since the commit numbers every issue.
 */
export function seededRuns(schedule: BranchSchedule, log: RunLog, state: State): ParkedIndex {
  switch (schedule) {
    case BranchSchedule.OrderInvariant:
      return null;
    case BranchSchedule.DeclarationDepthFirst:
      return parkedReported(state.slots.parkedBy).reduce<ParkedIndex>((record, waiting) => rereadOne(log, state, record, waiting), null);
  }
  return assertNever(schedule);
}

/** Lean's `scheduledRuns`: the settle record `runs` under `declarationDepthFirst`; none under `orderInvariant`, whose order reads no log (DC16). */
export function scheduledRuns(schedule: BranchSchedule, runs: ParkedIndex): ParkedIndex {
  switch (schedule) {
    case BranchSchedule.OrderInvariant:
      return null;
    case BranchSchedule.DeclarationDepthFirst:
      return runs;
  }
  return assertNever(schedule);
}

/**
 * Lean's `unitCtx`: `ctx` for a unit of the closure that ran the units `log` records, the settle record `runs` beside it:
 * its unit order (`issuerOrder`), its issues' places in it (`issueRanks`), under `declarationDepthFirst` the record
 * (`scheduledRuns`), and whether a pending activation's number is already the commit's (`oneAtATime`).
 */
export function unitCtx(ctx: Ctx, log: RunLog, runs: ParkedIndex): Ctx {
  const schedule = ctx.program.options.branchSchedule;
  return {
    ...ctx, issuerOrder: issuerOrder(schedule, log), issueRank: issueRanks(schedule, log), parkedRuns: scheduledRuns(schedule, runs),
    numbersExact: oneAtATime(schedule),
  };
}

/**
 * Lean's `Schedule`: which enabled unit a closure runs next (KD3, K3). `default` is the kernel's order, the only schedule a
 * host runs; `choose` picks, under `BranchSchedule.orderInvariant` only, among the units `enabledUnits` lists, and among
 * the joins a round still has to fire (`drawnRound`), the one at `pick(options, round)` modulo `options`, where `round`
 * is the closure's remaining fuel, which no two of its units share. Tests sweep `choose`; the committed state is
 * claimed the same under every choice (K5b's settle-agreement), and `declarationDepthFirst` ignores it. A TypeScript
 * `pick` may keep state across calls, which Lean's pure `pick` cannot, so a sweep samples P6's relation
 * (`Proofs.Concurrency.fire`), not Lean's `Schedule` values.
 */
export enum ScheduleTag { Default = "default", Choose = "choose" }
export type Schedule =
  | Readonly<{ tag: ScheduleTag.Default }>
  | Readonly<{ tag: ScheduleTag.Choose; /** A natural number, as Lean's `Nat`. */ pick: (options: number, round: number) => number }>;

export const defaultSchedule: Schedule = { tag: ScheduleTag.Default };

export enum EnabledTag { Signal = "signal", Token = "token", Idle = "idle" }

/** Lean's `Enabled`: one unit `enabledUnits` offers, a signal batch's next signal with the batch's key among them. */
export type Enabled =
  | Readonly<{ tag: EnabledTag.Signal; unit: UnitKey; signal: Signal; batch: UnitKey }>
  | Readonly<{ tag: EnabledTag.Token; unit: UnitKey; token: Token }>
  | Readonly<{ tag: EnabledTag.Idle; scope: ScopeOccurrence }>;

/** Lean's `batchOf`: the batch a queued signal belongs to, the unit that queued it (`signalUnit`). */
export function batchOf(unit: UnitKey): UnitKey {
  return unit.parent ?? unit;
}

/**
 * Lean's `enabledUnits`: the units a closure may run next under `orderInvariant` (K3). Signal batches, the signals one
 * micro-step queued, come before every token and idle check, and a batch runs whole in breadth order: while `batch` names
 * one with a signal left only its next signal is enabled, otherwise the next signal of every batch. Once no signal is
 * queued, every queued token and every idle scope occurrence `idleScopes` lists is enabled. A token moved past a queued
 * signal can start work the signal then cancels, which the journal publishes (K3's sweep: a Conditional boundary
 * enabled at its host's start), and an idle check beside a queued signal completes a scope the signal still needs.
 * Re-offers and the finish come only once none is enabled. Each family is listed in its key's own order, never a
 * map's iteration order. The passes over every queued signal and token are linear by necessity: a `choose` schedule is
 * offered every enabled unit, and no host runs one.
 */
export function enabledUnits(state: State, batch: UnitKey | null, idleScopes: readonly ScopeOccurrence[]): readonly Enabled[] {
  const heads: Array<readonly [UnitKey, Signal]> = [];
  for (const [unit, signal] of orderedEntries(state.queuedSignals)) {
    const at = heads.findIndex(([head]) => compareUnitKey(batchOf(head), batchOf(unit)) === 0);
    if (at < 0) heads.push([unit, signal]);
    else if (breadthUnitKey(unit, heads[at]![0]) < 0) heads[at] = [unit, signal];
  }
  heads.sort(([a], [b]) => breadthUnitKey(a, b) || compareUnitKey(a, b));
  const signals = heads.map(([unit, signal]): Enabled => ({ tag: EnabledTag.Signal, unit, signal, batch: batchOf(unit) }));
  const running = batch === null ? undefined : signals.find((enabled) => enabled.tag === EnabledTag.Signal && compareUnitKey(enabled.batch, batch) === 0);
  if (running !== undefined) return [running];
  if (signals.length > 0) return signals;
  const tokens = orderedEntries(state.queuedTokens).map(([unit, token]): Enabled => ({ tag: EnabledTag.Token, unit, token }));
  return [...tokens, ...idleScopes.map((scope): Enabled => ({ tag: EnabledTag.Idle, scope }))];
}

/** Lean's `activityLocal`: an Activity's local-variable scope occurrence, owned by an Activity that is no Multi-Instance body and calls no instance. */
export function activityLocal(ctx: Ctx, state: State, scope: ScopeOccurrence): boolean {
  if (scope.calledInstance !== null || scope.occurrence === null) return false;
  const occurrence = occurrenceOf(state, scope.occurrence);
  if (occurrence === null) return false;
  const element = programElement(ctx.program, occurrence.element);
  return element !== null && elementActivity(element) !== null && activationRoleIsElement(occurrence.role);
}

/**
 * Lean's `idleChecks`: the scope occurrences an idle check may complete through their owners, idle by the busy index
 * (`idle`), other than the root and no Activity's local scope occurrence. Each check is enabled only once no signal is
 * queued (`enabledUnits`; `settle` reads idle checks only then), so no queued signal names the scope occurrence or one
 * inside it (DC5); an idle check beside a queued signal completes a scope the signal still needs (K3's sweep). It passes
 * over every scope occurrence, which only a `choose` schedule reads (`chosenUnit` asks it lazily); the kernel's own order
 * reads the idle index (`idleIndexed`).
 */
export function idleChecks(ctx: Ctx, state: State): readonly ScopeOccurrence[] {
  return scopeList(state.scopes).filter((scope) =>
    compareScopeOccurrenceId(scope.id, root) !== 0 && idle(state, scope.id) && !activityLocal(ctx, state, scope));
}

/**
 * Lean's `chosenUnit`: the unit a `choose` schedule picks among `enabledUnits` under `orderInvariant`, or `undefined` for
 * the kernel's own order: under the default schedule, under `declarationDepthFirst`, and once nothing before the
 * re-offers is enabled. `round` is the closure's remaining fuel, which no two of its units share. `idleScopes` is
 * Lean's list, read only once a `choose` schedule picks, so the kernel's own order pays no scan of the scope occurrences.
 */
export function chosenUnit(
  branches: BranchSchedule, choice: Schedule, round: number, batch: UnitKey | null, state: State, idleScopes: () => readonly ScopeOccurrence[],
): Enabled | undefined {
  if (choice.tag === ScheduleTag.Default || oneAtATime(branches)) return undefined;
  const options = enabledUnits(state, batch, idleScopes());
  return options.length === 0 ? undefined : options[pickedOf(choice.pick, options.length, round)];
}

/** The option `pick` picks; Lean's returns a `Nat`, and one outside it would index no option and fall back unseen. */
function pickedOf(pick: (options: number, round: number) => number, options: number, round: number): number {
  const picked = pick(options, round);
  if (!Number.isSafeInteger(picked) || picked < 0) throw new RangeError(`a closure schedule picked ${String(picked)}, no natural number`);
  return picked % options;
}

/**
 * Lean's `drawnRound`: the joins a round still has to fire, the one a `choose` schedule draws first; `round` itself in
 * the kernel's own order and where it is one join, as it is under `declarationDepthFirst` (`oneAtATime`). The closure
 * relation fixes this order, since no unit runs between two firings (`Proofs.Concurrency.fire`), so drawing it adds no
 * schedule P6 speaks of: a draw that changes a result shows two joins whose firings do not commute, a result that
 * follows the joins' names. `fuel` is the closure's remaining fuel.
 */
export function drawnRound(choice: Schedule, fuel: number, round: readonly SlotKey[]): readonly SlotKey[] {
  if (choice.tag === ScheduleTag.Default || round.length <= 1) return round;
  const drawn = pickedOf(choice.pick, round.length, fuel);
  return [round[drawn]!].concat(round.slice(0, drawn), round.slice(drawn + 1));
}
