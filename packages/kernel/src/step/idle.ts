/**
 * The closure's idle index, transcribed from `Kernel/Step/Idle.lean` (DC21, DC29): the place of every idle scope
 * occurrence other than the root, in the order Lean's `idleScope?` picks one in, which `settle` in `step.ts` threads beside the
 * run log and never `State` holds, since the order it keeps reads the run log (DC4). A closure starts from the places of
 * the scope occurrences its state reports (`idleRankedSeeded`), and each micro-step adds those the State layer reported
 * under its unit (`State.idled`), so no read passes over the scope occurrences; a read skips and drops a place whose
 * scope occurrence is gone, busy or moved.
 */
import { type BranchSchedule, elementActivity, programElement } from "../il/types.js";
import { type Ctx } from "../hooks.js";
import {
  ActivationRole, breadthUnitKey, compareScopeOccurrenceId, freshIssue, idle, occurrenceOf, orderedEntries, orderedErase, orderedGet, orderedInsert,
  orderedMinKey, type OrderedMap, positionUnit, root, type ScopeOccurrence, type ScopeOccurrenceId, seedUnit, type State, type UnitKey,
  compareUnitKey, idleReportedScopes, scopeList,
} from "../state.js";
import { type RunLog } from "./order.js";
import { issueRank } from "./commit.js";

/**
 * Lean's `IdlePlace`: an idle scope occurrence's place in the order of `ctxPositionLe` (DC13, DC25), its position's
 * `issueRank` under the run log, then the position (committed first by ordinal, fresh ones by unit and index), then the
 * scope occurrence's key. Units of one rank compare breadth first under either schedule: under `declarationDepthFirst`
 * the rank is the issuing unit's run position, so two logged units of one rank are one unit.
 */
type IdlePlace = Readonly<{ rank: number; tag: number; unit: UnitKey; number: number; scope: ScopeOccurrenceId }>;

/** Lean's `idleOrder`. */
function compareIdlePlace(a: IdlePlace, b: IdlePlace): number {
  return a.rank - b.rank || a.tag - b.tag || breadthUnitKey(a.unit, b.unit) || a.number - b.number || compareScopeOccurrenceId(a.scope, b.scope);
}

/** Lean's `idlePlace`: the place of the scope occurrence `entry` of `state` under `schedule` and the run log. */
function idlePlace(schedule: BranchSchedule, log: RunLog, state: State, entry: ScopeOccurrence): IdlePlace {
  const fresh = freshIssue(entry.position);
  if (fresh === null) return { rank: 0, tag: 0, unit: seedUnit, number: entry.position as number, scope: entry.id };
  const unit = positionUnit(state.issued, entry.position);
  return { rank: issueRank(schedule, log, unit), tag: 1, unit, number: fresh.index, scope: entry.id };
}

/** Lean's `IdleRanked`: the idle index. */
export type IdleRanked = Readonly<{ places: OrderedMap<IdlePlace, true> }>;

function scopeAt(state: State, scope: ScopeOccurrenceId): ScopeOccurrence | null {
  return orderedGet(state.scopes, scope, compareScopeOccurrenceId) ?? null;
}

/** Lean's `IdleRanked.addPlace`: `places` with the place of the scope occurrence `scope`, when `state` holds it idle. */
function idleAddPlace(schedule: BranchSchedule, log: RunLog, state: State, places: OrderedMap<IdlePlace, true>, scope: ScopeOccurrenceId): OrderedMap<IdlePlace, true> {
  const entry = scopeAt(state, scope);
  return entry !== null && entry.id !== root && idle(state, entry.id) ? orderedInsert(places, idlePlace(schedule, log, state, entry), true, compareIdlePlace) : places;
}

/**
 * Lean's `IdleRanked.seeded`: the index a closure starts from, under `log`, with the places of the scope occurrences
 * `state` reports under any unit that it holds idle: the committed state's idle ones (`idleSeed`, the seed unit's) and those
 * the input's first unit reported.
 */
export function idleRankedSeeded(schedule: BranchSchedule, log: RunLog, state: State): IdleRanked {
  const reported = [...orderedEntries(state.idleSeed).map(([scope]) => scope), ...idleReportedScopes(state.idled)];
  return { places: reported.reduce<OrderedMap<IdlePlace, true>>((places, scope) => idleAddPlace(schedule, log, state, places, scope), null) };
}

/**
 * Lean's `IdleRanked.reported`: the index once the unit `unit` ran and `log` recorded it, with the places of the scope
 * occurrences reported under `unit` that `after` holds idle.
 */
export function idleRankedReported(schedule: BranchSchedule, idleIndex: IdleRanked, log: RunLog, unit: UnitKey, after: State): IdleRanked {
  const reported = orderedGet(after.idled, unit, compareUnitKey) ?? null;
  return { places: orderedEntries(reported).reduce((places, [scope]) => idleAddPlace(schedule, log, after, places, scope), idleIndex.places) };
}

/**
 * Lean's `IdleRanked.pick`: the idle scope occurrence other than the root, at its place, that the index places first
 * among those `accept` takes, and the index without the places before it of scope occurrences gone, busy or moved.
 */
export function idleRankedPick(
  schedule: BranchSchedule, idleIndex: IdleRanked, log: RunLog, state: State, accept: (entry: ScopeOccurrence) => boolean,
): readonly [ScopeOccurrence | undefined, IdleRanked] {
  let places = idleIndex.places;
  const skipped: IdlePlace[] = [];
  let found: ScopeOccurrence | undefined;
  for (;;) {
    const place = orderedMinKey(places);
    if (place === undefined) break;
    const entry = scopeAt(state, place.scope);
    if (entry !== null && entry.id !== root && idle(state, entry.id) && compareIdlePlace(place, idlePlace(schedule, log, state, entry)) === 0) {
      if (accept(entry)) { found = entry; break; }
      skipped.push(place);
    }
    places = orderedErase(places, place, compareIdlePlace);
  }
  for (const place of skipped) places = orderedInsert(places, place, true, compareIdlePlace);
  return [found, { places }];
}

/** Lean's `activityLocal` (`Kernel/Step.lean`, kept here under `step.ts`'s ceiling): an Activity's local-variable scope occurrence, owned by an Activity that is no Multi-Instance body and calls no instance. */
export function activityLocal(ctx: Ctx, state: State, scope: ScopeOccurrence): boolean {
  if (scope.calledInstance !== null || scope.occurrence === null) return false;
  const occurrence = occurrenceOf(state, scope.occurrence);
  if (occurrence === null) return false;
  const element = programElement(ctx.program, occurrence.element);
  return element !== null && elementActivity(element) !== null && occurrence.role === ActivationRole.Element;
}

/**
 * Lean's `idleChecks` (`Kernel/Step.lean`): the scope occurrences an idle check may complete through their owners, idle by the busy index
 * (`idle`), other than the root and no Activity's local scope occurrence. Each check is enabled only once no signal is
 * queued (`enabledUnits`; `settle` reads idle checks only then), so no queued signal names the scope occurrence or one
 * inside it (DC5); an idle check beside a queued signal completes a scope the signal still needs (K3's sweep).
 */
export function idleChecks(ctx: Ctx, state: State): readonly ScopeOccurrence[] {
  return scopeList(state.scopes).filter((scope) =>
    compareScopeOccurrenceId(scope.id, root) !== 0 && idle(state, scope.id) && !activityLocal(ctx, state, scope));
}
