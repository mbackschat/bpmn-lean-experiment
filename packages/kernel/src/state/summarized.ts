/**
 * The owner primitives of the summarized fields features write, transcribed from `Kernel/State/Summarized.lean`.
 *
 * The content fields a DC21 or DC29 index summarizes (open items, the parked arrivals, the held occurrences and the
 * compensation runs, beside the tokens, occurrences and scope occurrences the State layer alone writes) are written only
 * by the State layer, so each index is kept by its owner primitives and a feature inherits its coherence through them
 * (K0.12's coherence-laws group). These are the primitives a feature or `hooks.ts` calls, and the closure's token take
 * `step.ts` calls and its journal's offer count `step/commit.ts` calls; each changes its field as the feature's own update did. The compensation records are written here too, since they share the runs' slot. Part of the
 * State layer, above `state.ts`. `scripts/kernel-guards-effects.ts` fails a write of a summarized field outside the State
 * layer and `step`.
 */
import {
  busyMark,
  busyUnmark,
  compensationsDropReach,
  compensationsDropScopes,
  compensationsPutReach,
  compensationsRemoveReach,
  compensationsRemoveRun,
  compensationsPutRun,
  retainedReindex,
  compensationsUnholdContext,
  insertHeld,
  parkedEquals,
  parkedReport,
  parkedList,
  type Compensable,
  type CompensationRun,
  type ItemKey,
  type Binding,
  type Occurrence,
  type OccurrenceId,
  type OccurrenceName,
  type OpenKind,
  type Parked,
  type ScopeOccurrenceId,
  type State,
  type UnitKey,
  compareUnitKey,
  idleReport,
  issuerUnit,
  orderedTake,
  compareOccurrenceId,
  compareScopeOccurrenceId,
  orderedFilter,
  orderedPut,
  orderedEntries,
  orderedGet,
  type Token,
  tokensReplaced,
  orderedModify,
  compareItemKey,
  reachMark,
  reachUnmark,
  openItemReach,
  tokenReach,
  parkedReach,
  heldReach,
  positionUnit,
  offerBase,
  orderedGetD,
  orderedHas,
  type OrderedMap,
  type Issue,
  orderedErase,
  orderedInsert,
  compareIssue,
  reachReported,
} from "../state.js";
import { compareParkedPlace, placeOfArrival } from "./parked-order.js";

/**
 * Lean's `State.offerCounted`: the offer index once the unit `unit` journals a transition (`offerRounds`): one more offer
 * of the parked occurrence it offers (`offerBase`), unless a transition holds its key already, which the insert replaces.
 */
export function offerCounted(state: State, unit: UnitKey): OrderedMap<UnitKey, number> {
  const base = offerBase(unit);
  if (base === null || orderedHas(state.transitions, unit, compareUnitKey)) return state.offerRounds;
  return orderedInsert(state.offerRounds, base, orderedGetD(state.offerRounds, base, compareUnitKey, 0) + 1, compareUnitKey);
}

/** Take the token queued under `unit` off the closure's queue, as the closure does before it moves the token. */
export function takeToken(state: State, unit: UnitKey): State {
  const [queuedTokens, taken] = orderedTake(state.queuedTokens, unit, compareUnitKey);
  // reported under `unit`, which the micro-step that moves the token then issues under (Lean's `State.takeToken`)
  return taken === undefined ? { ...state, queuedTokens } : {
    ...state, queuedTokens, busyCount: busyUnmark(state.busyCount, [taken.scope]), idled: idleReport(state.idled, unit, [taken.scope]),
    tokensIn: tokensReplaced(state.tokensIn, taken.scope, unit), reachIn: reachUnmark(state.reachIn, tokenReach(taken)),
    reporting: reachReported(state, () => tokenReach(taken).map(([at]) => at)),
  };
}

/** Lean's `State.tokensOf`: the tokens that keep `scope` busy, off the token index and the running batch, read as a set. */
export function tokensOf(state: State, scope: ScopeOccurrenceId): readonly Token[] {
  const queued = orderedEntries(orderedGet(state.tokensIn, scope, compareScopeOccurrenceId) ?? null)
    .flatMap(([unit]) => orderedGet(state.queuedTokens, unit, compareUnitKey) ?? []);
  return [...queued, ...state.batchTokens.filter((token) => token.scope === scope)];
}

/**
 * Lean's `State.rekindItem`: replace the kind of the open item `id`, keeping its identity, its scope occurrence and its
 * attachments, as the item under its key, one lookup and one write (DC21). The kind can move the item's reach key
 * (`openItemReachKey`), so the reach index moves with it and reports its scope occurrence (`reachReported`).
 */
export function rekindItem(state: State, id: ItemKey, kind: OpenKind): State {
  const item = orderedGet(state.openItems, id, compareItemKey);
  const old = openItemReach(item);
  const fresh = openItemReach(item === undefined ? undefined : { ...item, kind });
  return {
    ...state, openItems: orderedModify(state.openItems, id, compareItemKey, (item) => ({ ...item, kind })),
    reachIn: reachUnmark(reachMark(state.reachIn, fresh), old),
    reporting: reachReported(state, () => [...fresh, ...old].map(([at]) => at)),
  };
}

/**
 * Park `waiting` at its join, under its occurrence's key (`FeatureSlots.parked`). A join parks an occurrence parked nowhere
 * yet (`join` in `feature/flow.ts`); one parked already has its entry replaced, the count of its scope occurrence, its
 * key's, unmoved.
 */
export function park(state: State, waiting: Parked): State {
  const [parked, replaced] = orderedPut(state.slots.parked, waiting.occurrence, waiting, compareOccurrenceId);
  const unmarked = replaced === undefined ? [] : [waiting.scope];
  const unitOf = (issue: Issue): UnitKey => positionUnit(state.issued, issue);
  const kept = replaced === undefined ? state.slots.parkedIndex
    : orderedErase(state.slots.parkedIndex, placeOfArrival(0, waiting.occurrence, replaced.flow, unitOf), compareParkedPlace);
  const parkedIndex = orderedInsert(kept, placeOfArrival(0, waiting.occurrence, waiting.flow, unitOf), true, compareParkedPlace);
  return {
    ...state,
    slots: {
      ...state.slots, parked, parkedIndex,
      parkedBy: parkedReport(state.slots.parkedBy, issuerUnit(state), replaced === undefined ? [waiting] : [waiting, replaced]),
    },
    busyCount: busyUnmark(busyMark(state.busyCount, [waiting.scope]), unmarked),
    idled: idleReport(state.idled, issuerUnit(state), unmarked),
    reachIn: reachUnmark(reachMark(state.reachIn, parkedReach(waiting)), parkedReach(replaced)),
    reporting: reachReported(state, () => [...parkedReach(waiting), ...parkedReach(replaced)].map(([at]) => at)),
  };
}

/**
 * Lean's `unparkedOf`: the arrivals of `consumed` that `parked` holds, once each, in the order `consumed` lists them: what
 * `unpark` takes off, each by its key.
 */
function unparkedOf(parked: State["slots"]["parked"], consumed: readonly Parked[]): Parked[] {
  const gone: Parked[] = [];
  for (const waiting of consumed) {
    if (orderedGet(parked, waiting.occurrence, compareOccurrenceId)?.flow !== waiting.flow) continue;
    if (!gone.some((entry) => parkedEquals(entry, waiting))) gone.push(waiting);
  }
  return gone;
}

/** Take the arrivals `consumed` off their joins, each by its key in the parked map and its place in the index (DC21). */
export function unpark(state: State, consumed: readonly Parked[]): State {
  const gone = unparkedOf(state.slots.parked, consumed);
  const unitOf = (issue: Issue): UnitKey => positionUnit(state.issued, issue);
  const parked = gone.reduce((map, waiting) => orderedErase(map, waiting.occurrence, compareOccurrenceId), state.slots.parked);
  const parkedIndex = gone.reduce((index, waiting) =>
    orderedErase(index, placeOfArrival(0, waiting.occurrence, waiting.flow, unitOf), compareParkedPlace), state.slots.parkedIndex);
  const unmarked = gone.map((waiting) => waiting.scope);
  return {
    ...state, slots: { ...state.slots, parked, parkedIndex, parkedBy: parkedReport(state.slots.parkedBy, issuerUnit(state), gone) },
    busyCount: busyUnmark(state.busyCount, unmarked),
    reachIn: reachUnmark(state.reachIn, gone.flatMap(parkedReach)),
    reporting: reachReported(state, () => gone.flatMap(parkedReach).map(([at]) => at)),
    idled: idleReport(state.idled, issuerUnit(state), unmarked),
  };
}

/** Hold `occurrence` in its scope occurrence, under its key, until its InputSet is available (`FeatureSlots.held`). */
export function putHeld(state: State, occurrence: Occurrence): State {
  const held = orderedGet(state.slots.held, occurrence.id, compareOccurrenceId);
  const replaced = held === undefined ? [] : [held.scope];
  return {
    ...state,
    slots: { ...state.slots, held: insertHeld(state.slots.held, { occurrence: occurrence.id, scope: occurrence.scope, writes: [] }) },
    busyCount: busyUnmark(busyMark(state.busyCount, [occurrence.scope]), replaced),
    reachIn: reachUnmark(reachMark(state.reachIn, heldReach({ occurrence: occurrence.id, scope: occurrence.scope })), heldReach(held)),
    reporting: reachReported(state, () =>
      [...heldReach({ occurrence: occurrence.id, scope: occurrence.scope }), ...heldReach(held)].map(([at]) => at)),
    idled: idleReport(state.idled, issuerUnit(state), replaced),
  };
}

/**
 * Lean's `State.holdWrites`: keep the start values `writes` with the held Event Sub-Process `id` (`HeldEntry.writes`),
 * which its release writes (R-24, `step/begin.ts#scopeEntry`); nothing where `id` is not held.
 */
export function holdWrites(state: State, id: OccurrenceId, writes: readonly Binding[]): State {
  const held = orderedGet(state.slots.held, id, compareOccurrenceId);
  return held === undefined ? state : { ...state, slots: { ...state.slots, held: insertHeld(state.slots.held, { ...held, writes }) } };
}

/**
 * The retained compensation records without the ones keyed `taken`, with `added` under their completions, the runs kept;
 * the mark names the records the closure wrote, for the commit's renaming. Lean's `State.retain`.
 */
export function retain(state: State, taken: readonly Issue[], added: readonly Compensable[]): State {
  const compensation = state.slots.compensation;
  const retained = added.reduce((records, record) => orderedInsert(records, record.completion, record, compareIssue),
    taken.reduce((records, key) => orderedErase(records, key, compareIssue), compensation.retained));
  const touchedRetained = added.reduce((touched, record) => orderedInsert(touched, record.completion, true as const, compareIssue),
    taken.reduce((touched, key) => orderedErase(touched, key, compareIssue), compensation.touchedRetained));
  const retainedIn = retainedReindex(compensation.retainedIn, compensation.retained, retained,
    [...taken, ...added.map((record) => record.completion)]);
  return { ...state, slots: { ...state.slots, compensation: { ...compensation, retained, retainedIn, touchedRetained } } };
}

/** `run` in place of the compensation run under its key (`compensationsPutRun`), reporting the resumes it moves. */
export function storeRun(state: State, run: CompensationRun): State {
  return {
    ...state, slots: { ...state.slots, compensation: compensationsPutRun(state.slots.compensation, run) },
    reporting: reachReported(state, () => compensationsPutReach(state.slots.compensation, run)),
  };
}

/** A new compensation run `run`, which took its records out of the retained ones, each by its key; Lean's `State.startRun`. */
export function startRun(state: State, run: CompensationRun): State {
  const compensation = state.slots.compensation;
  const keys = orderedEntries(run.pending).map(([key]) => key);
  const without = <V>(map: OrderedMap<Issue, V>): OrderedMap<Issue, V> =>
    keys.reduce((records, key) => orderedErase(records, key, compareIssue), map);
  const retained = without(compensation.retained);
  return {
    ...state, slots: { ...state.slots, compensation: { ...compensationsPutRun(compensation, run), retained,
      retainedIn: retainedReindex(compensation.retainedIn, compensation.retained, retained, keys),
      touchedRetained: without(compensation.touchedRetained) } },
    reporting: reachReported(state, () => compensationsPutReach(state.slots.compensation, run)),
  };
}

/** The compensation run `trigger` started in `scope` gone. */
export function eraseRun(state: State, scope: ScopeOccurrenceId, trigger: OccurrenceName): State {
  return {
    ...state, slots: { ...state.slots, compensation: compensationsRemoveRun(state.slots.compensation, { scope, trigger }) },
    reporting: reachReported(state, () => compensationsRemoveReach(state.slots.compensation, { scope, trigger })),
  };
}

/** The handler context `context` no longer running in the run `trigger` started in `scope`. */
export function unholdRun(state: State, scope: ScopeOccurrenceId, trigger: OccurrenceName, context: ScopeOccurrenceId): State {
  return { ...state, slots: { ...state.slots, compensation: compensationsUnholdContext(state.slots.compensation, { scope, trigger }, context) } };
}

/** The compensation runs in the scope occurrences `inside` gone. */
export function dropRuns(state: State, inside: readonly ScopeOccurrenceId[]): State {
  return {
    ...state, slots: { ...state.slots, compensation: compensationsDropScopes(state.slots.compensation, inside) },
    reporting: reachReported(state, () => compensationsDropReach(state.slots.compensation, inside)),
  };
}
