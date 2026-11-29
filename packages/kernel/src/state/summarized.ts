/**
 * The owner primitives of the summarized fields features write, transcribed from `Kernel/State/Summarized.lean`.
 *
 * The content fields a DC21 or DC29 index summarizes (open items, the parked arrivals, the held occurrences and the
 * compensation runs, beside the tokens, occurrences and scope occurrences the State layer alone writes) are written only
 * by the State layer, so each index is kept by its owner primitives and a feature inherits its coherence through them
 * (K0.12's coherence-laws group). These are the primitives a feature or `hooks.ts` calls, and the closure's token take
 * `step.ts` calls; each changes its field as the feature's own update did. The compensation records are written here too, since they share the runs' slot. Part of the
 * State layer, above `state.ts`. `scripts/kernel-guards-effects.ts` fails a write of a summarized field outside the State
 * layer and `step`.
 */
import {
  busyMark,
  busyUnmark,
  compareOccurrenceName,
  insertHeld,
  parkedEquals,
  putRun,
  sameItemKey,
  type Compensable,
  type CompensationRun,
  type ItemKey,
  type Occurrence,
  type OccurrenceName,
  type OpenKind,
  type Parked,
  type ScopeOccurrenceId,
  type State,
  type UnitKey,
  compareUnitKey,
  orderedErase,
  orderedGet,
} from "../state.js";

/** Take the token queued under `unit` off the closure's queue, as the closure does before it moves the token. */
export function takeToken(state: State, unit: UnitKey): State {
  const taken = orderedGet(state.queuedTokens, unit, compareUnitKey);
  return {
    ...state, queuedTokens: orderedErase(state.queuedTokens, unit, compareUnitKey),
    busyCount: busyUnmark(state.busyCount, taken === undefined ? [] : [taken.scope]),
  };
}

/** Replace the kind of the open item `id`, keeping its identity, its scope occurrence and its attachments. */
export function rekindItem(state: State, id: ItemKey, kind: OpenKind): State {
  return { ...state, openItems: state.openItems.map((item) => (sameItemKey(item.id, id) ? { ...item, kind } : item)) };
}

/** Park `waiting` at its join, after the arrivals parked before it. */
export function park(state: State, waiting: Parked): State {
  return { ...state, slots: { ...state.slots, parked: [...state.slots.parked, waiting] }, busyCount: busyMark(state.busyCount, [waiting.scope]) };
}

/** Take the arrivals `consumed` off their joins. */
export function unpark(state: State, consumed: readonly Parked[]): State {
  const taken = (waiting: Parked): boolean => consumed.some((entry) => parkedEquals(entry, waiting));
  const parked = state.slots.parked.filter((waiting) => !taken(waiting));
  const busyCount = busyUnmark(state.busyCount, state.slots.parked.filter(taken).map((waiting) => waiting.scope));
  return { ...state, slots: { ...state.slots, parked }, busyCount };
}

/** Hold `occurrence` in its scope occurrence, under its key, until its InputSet is available (`FeatureSlots.held`). */
export function putHeld(state: State, occurrence: Occurrence): State {
  const replaced = state.slots.held.filter((entry) => entry.occurrence === occurrence.id).map((entry) => entry.scope);
  return {
    ...state,
    slots: { ...state.slots, held: insertHeld(state.slots.held, { occurrence: occurrence.id, scope: occurrence.scope }) },
    busyCount: busyUnmark(busyMark(state.busyCount, [occurrence.scope]), replaced),
  };
}

/** The retained compensation records replaced by `retained`, the runs kept. */
export function retain(state: State, retained: readonly Compensable[]): State {
  return { ...state, slots: { ...state.slots, compensation: { ...state.slots.compensation, retained } } };
}

/** `run` in place of the compensation run under its key (`putRun`, Lean's `RunMap.put`). */
export function storeRun(state: State, run: CompensationRun): State {
  const compensation = state.slots.compensation;
  return { ...state, slots: { ...state.slots, compensation: { ...compensation, runs: putRun(compensation.runs, run) } } };
}

/** A new compensation run `run`, which took its records out of the retained ones, leaving `kept`. */
export function startRun(state: State, kept: readonly Compensable[], run: CompensationRun): State {
  return { ...state, slots: { ...state.slots, compensation: { retained: kept, runs: putRun(state.slots.compensation.runs, run) } } };
}

/** Whether `run` is the one `trigger` started in `scope`, the run of that key. */
function keyedRun(scope: ScopeOccurrenceId, trigger: OccurrenceName, run: CompensationRun): boolean {
  return run.scope === scope && compareOccurrenceName(run.trigger, trigger) === 0;
}

/** The compensation run `trigger` started in `scope` gone. */
export function eraseRun(state: State, scope: ScopeOccurrenceId, trigger: OccurrenceName): State {
  const compensation = state.slots.compensation;
  const runs = compensation.runs.filter((run) => !keyedRun(scope, trigger, run));
  return { ...state, slots: { ...state.slots, compensation: { ...compensation, runs } } };
}

/** The handler context `context` no longer running in the run `trigger` started in `scope`. */
export function unholdRun(state: State, scope: ScopeOccurrenceId, trigger: OccurrenceName, context: ScopeOccurrenceId): State {
  const compensation = state.slots.compensation;
  const runs = compensation.runs.map((run) => keyedRun(scope, trigger, run)
    ? { ...run, running: run.running.filter(([running]) => running !== context) }
    : run);
  return { ...state, slots: { ...state.slots, compensation: { ...compensation, runs } } };
}

/** The compensation runs in the scope occurrences `inside` gone. */
export function dropRuns(state: State, inside: readonly ScopeOccurrenceId[]): State {
  const compensation = state.slots.compensation;
  const runs = compensation.runs.filter((run) => !inside.includes(run.scope));
  return { ...state, slots: { ...state.slots, compensation: { ...compensation, runs } } };
}
