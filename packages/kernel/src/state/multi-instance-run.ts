/**
 * A Multi-Instance Activity's run, transcribed from `Kernel/State/MultiInstanceRun.lean`: the instances one running
 * Multi-Instance Activity keeps by item, the indexes over them, and the operations that alone write them, with the map
 * of runs by body occurrence (`FeatureSlots.multiInstances`). Part of `state.ts`, which re-exports it.
 */
import { assertNever, type ElementId, type Value } from "../il/types.js";
import {
  compareOccurrenceId, compareScopeOccurrenceId, type OccurrenceId, type OrderedMap, orderedEntries, orderedErase, orderedGet,
  orderedHas, orderedInsert, orderedMinKey, orderedOfSorted, orderedOfSortedChecked, orderedSize, orderedValues,
  type ScopeOccurrenceId, scopeParent,
} from "./reach.js";

/**
 * One instance of a Multi-Instance Activity: waiting to start, running in its instance scope occurrence, completed with
 * the value its output data item received, `null` for a loop without one, or terminated, ended without completing
 * (`numberOfTerminatedInstances`, BPMN 2.0.2 Table 10.30).
 */
export enum IterationTag { Waiting = "waiting", Active = "active", Completed = "completed", Terminated = "terminated" }

export type Iteration =
  | { readonly tag: IterationTag.Waiting }
  | { readonly tag: IterationTag.Active; readonly scope: ScopeOccurrenceId }
  | { readonly tag: IterationTag.Completed; readonly output: Value | null }
  | { readonly tag: IterationTag.Terminated };

/** The writes an instance keeps until its `asyncAfter` job counts it (Lean's `List (String × Value)`). */
type KeptWrites = readonly (readonly [string, Value])[];

/**
 * A running Multi-Instance Activity: the scope occurrence it holds its instances in, its element and body occurrence,
 * the input collection's members as evaluated once on entry, indexed by item (probe P11), and whether it is a String
 * List, whose instances submit Strings and whose output collection is one, and one instance per item, keyed by the
 * item's index, with four indexes over them (DC21): how many began, how many completed, how many were terminated and the
 * items running in each scope occurrence. The running-scope index is exact in every state, as in Lean (`Laws.State.Coherent.running`): a set
 * of items per scope occurrence, so two instances running in one scope occurrence, which the commit's renaming may
 * merge, both stay indexed. Only `runBeginAt`, `runFill`, `runTerminate` and the commit's renaming (`activeMerge`) write
 * the instances and their indexes.
 */
export interface MultiInstanceRun {
  readonly scope: ScopeOccurrenceId;
  readonly element: ElementId;
  readonly occurrence: OccurrenceId;
  readonly members: readonly Value[];
  readonly strings: boolean;
  /** One instance per item, keyed by the item's index from `0`; its list view (`iterationList`) is the form the state codec writes. */
  readonly iterations: OrderedMap<number, Iteration>;
  /** Index of `iterations`: how many instances began, the ones below it in item order. */
  readonly begun: number;
  /** Index of `iterations`: how many instances completed. */
  readonly completed: number;
  /** Index of `iterations`: how many instances were terminated. */
  readonly terminated: number;
  /** Index of `iterations`: the items running in each scope occurrence. */
  readonly active: ActiveIndex;
  /**
   * The effect-result names earlier sequential instances left, which CIB keeps on the body until it ends
   * (EXPRESSION-SEMANTICS-SPEC "Multi-Instance level", result locals); absent is none.
   */
  readonly results?: readonly string[];
  /**
   * The completion writes of each instance whose `asyncAfter` job stands (R-04), by item: kept from the instance's
   * completion to its job's run, which counts the instance with them (`instanceCompleted` in
   * `feature/multi-instance.ts`); `runFill` and `runTerminate` drop an item's. Absent is none, never an empty map (`runAwaiting`).
   */
  readonly awaiting?: OrderedMap<number, KeptWrites>;
}

/**
 * Lean's `MultiInstanceMap`, the running Multi-Instance Activities keyed by body occurrence (DC21), an AVL tree; the
 * state codec writes its list view (`multiInstanceList`). No reader takes an order from it.
 */
export type MultiInstanceMap = OrderedMap<OccurrenceId, MultiInstanceRun>;

/** Lean's `multiInstanceList`: the runs in key order, the form the state codec writes. */
export function multiInstanceList(runs: MultiInstanceMap): MultiInstanceRun[] {
  return orderedValues(runs);
}

/** The owner lookup a clearing and `scopeRole` hand the run readers: the occurrence that owns a scope occurrence. */
export type ScopeOwner = (scope: ScopeOccurrenceId) => OccurrenceId | null;

/**
 * Lean's `instanceRunning`: whether some run lists `scope` as a running instance's. An instance runs in a child of its
 * body's scope occurrence, and that scope occurrence's run is keyed by the occurrence that owns it (`owner`), so it is one
 * owner lookup and one run lookup (DC21) that asks what a pass over every run would (`Laws.State.instanceRunning_eq`).
 */
export function instanceRunning(owner: ScopeOwner, runs: MultiInstanceMap, scope: ScopeOccurrenceId): boolean {
  const parent = scopeParent(scope);
  const body = parent === null ? null : owner(parent);
  return body !== null && orderedHas(orderedGet(runs, body, compareOccurrenceId)?.active ?? null, scope, compareScopeOccurrenceId);
}

/**
 * Lean's `clearRun`: `runs` without the runs whose body scope occurrence is `scope`, the run keyed by its owner if its body
 * scope occurrence is `scope` (DC21): the filter of every run for runs keyed by their body scope occurrence's owner
 * (`Laws.State.clearRun_eq`).
 */
function clearRun(owner: ScopeOwner, runs: MultiInstanceMap, scope: ScopeOccurrenceId): MultiInstanceMap {
  const body = owner(scope);
  return body !== null && orderedGet(runs, body, compareOccurrenceId)?.scope === scope ? orderedErase(runs, body, compareOccurrenceId) : runs;
}

/** Lean's `clearRuns`: `runs` without the runs whose body scope occurrence is one of `inside`, each through `clearRun`. */
export function clearRuns(owner: ScopeOwner, runs: MultiInstanceMap, inside: readonly ScopeOccurrenceId[]): MultiInstanceMap {
  return inside.reduce((left, scope) => clearRun(owner, left, scope), runs);
}

/** The run map whose list view is `runs`, `undefined` when they are not in key order: the state decode. */
export function multiInstanceMapOf(runs: readonly MultiInstanceRun[]): MultiInstanceMap | undefined {
  return orderedOfSortedChecked(runs.map((run) => [run.occurrence, run] as const), compareOccurrenceId);
}

/** Lean's `MultiInstanceMap.insert` under the body occurrence's key: it replaces the run there. */
export function insertRun(runs: MultiInstanceMap, run: MultiInstanceRun): MultiInstanceMap {
  return orderedInsert(runs, run.occurrence, run, compareOccurrenceId);
}

/** Item indexes in order. */
function compareItem(left: number, right: number): number {
  return left - right;
}

/**
 * Lean's `ActiveIndex`, the running-scope index's shape: under each scope occurrence an instance runs in, the items
 * running there (Lean's inner `TreeMap Nat Unit`); no scope occurrence keeps an empty set.
 */
export type ActiveIndex = OrderedMap<ScopeOccurrenceId, OrderedMap<number, true>>;

/** Lean's `activeAdd`: `index` with item `item` running in `scope`. */
function activeAdd(index: ActiveIndex, scope: ScopeOccurrenceId, item: number): ActiveIndex {
  return orderedInsert(index, scope, orderedInsert(orderedGet(index, scope, compareScopeOccurrenceId) ?? null, item, true, compareItem), compareScopeOccurrenceId);
}

/** Lean's `activeDrop`: `index` without item `item` running in `scope`, a scope occurrence left with no item erased. */
function activeDrop(index: ActiveIndex, scope: ScopeOccurrenceId, item: number): ActiveIndex {
  const rest = orderedErase(orderedGet(index, scope, compareScopeOccurrenceId) ?? null, item, compareItem);
  return orderedSize(rest) === 0 ? orderedErase(index, scope, compareScopeOccurrenceId) : orderedInsert(index, scope, rest, compareScopeOccurrenceId);
}

/**
 * Lean's `activeMerge`: `index` with the items `items` also running in `scope`, the commit's renaming of the index,
 * where two scope occurrences the renaming merges keep the items of both. Lean's union inserts the smaller set's items
 * into the larger (`Std.DTreeMap.Internal.Impl.union`).
 */
export function activeMerge(index: ActiveIndex, scope: ScopeOccurrenceId, items: OrderedMap<number, true>): ActiveIndex {
  const held = orderedGet(index, scope, compareScopeOccurrenceId) ?? null;
  const [larger, smaller] = orderedSize(held) <= orderedSize(items) ? [items, held] : [held, items];
  const united = orderedEntries(smaller).reduce((set, [item]) => orderedInsert(set, item, true, compareItem), larger);
  return orderedInsert(index, scope, united, compareScopeOccurrenceId);
}

/**
 * Lean's `MultiInstanceRun.activeIndex`: the first item in item order running in the scope occurrence `scope`, the least
 * of the index's set there, `null` for none.
 */
export function runActiveIndex(run: MultiInstanceRun, scope: ScopeOccurrenceId): number | null {
  return orderedMinKey(orderedGet(run.active, scope, compareScopeOccurrenceId) ?? null) ?? null;
}

/** Lean's `MultiInstanceRun.instances`: the instances in item order, the form the state codec writes. */
export function iterationList(run: Pick<MultiInstanceRun, "iterations">): Iteration[] {
  return orderedValues(run.iterations);
}

/** Lean's `Iteration.waitingFor`: `count` instances, every one waiting, a run's instances when its body is entered. */
export function waitingFor(count: number): OrderedMap<number, Iteration> {
  return orderedOfSorted(Array.from({ length: count }, (_, index) => [index, { tag: IterationTag.Waiting }] as const));
}

/**
 * Lean's `MultiInstanceRun.beginAt`: the run with its instance `index`, the next in item order, begun in `scope`, counted,
 * which the running-scope index then lists under `scope`.
 */
export function runBeginAt(run: MultiInstanceRun, index: number, scope: ScopeOccurrenceId): MultiInstanceRun {
  return {
    ...run, iterations: orderedInsert(run.iterations, index, { tag: IterationTag.Active, scope }, compareItem),
    begun: run.begun + 1, active: activeAdd(run.active, scope, index),
  };
}

/** Lean's `Iteration.runningIn?`: the scope occurrence an instance runs in, `null` for one that does not run. */
export function runningIn(slot: Iteration): ScopeOccurrenceId | null {
  switch (slot.tag) {
    case IterationTag.Active:
      return slot.scope;
    case IterationTag.Waiting:
    case IterationTag.Completed:
    case IterationTag.Terminated:
      return null;
  }
  return assertNever(slot);
}

/** Whether an instance completed. */
function isFilled(slot: Iteration): boolean {
  switch (slot.tag) {
    case IterationTag.Completed:
      return true;
    case IterationTag.Waiting:
    case IterationTag.Active:
    case IterationTag.Terminated:
      return false;
  }
  return assertNever(slot);
}

/** Whether an instance was terminated: it began, and neither completed nor runs. */
function isTerminated(slot: Iteration): boolean {
  return started(slot) && !isFilled(slot) && runningIn(slot) === null;
}

/** Whether an instance began. */
export function started(slot: Iteration): boolean {
  switch (slot.tag) {
    case IterationTag.Active:
    case IterationTag.Completed:
    case IterationTag.Terminated:
      return true;
    case IterationTag.Waiting:
      return false;
  }
  return assertNever(slot);
}

/**
 * The run with `awaiting` as the writes its instances' `asyncAfter` jobs wait with, the field absent when it keeps none,
 * so a run that never stood a job and one whose jobs all ran are one state, as Lean's empty map is.
 */
function withAwaiting({ awaiting: _awaiting, ...run }: MultiInstanceRun, awaiting: OrderedMap<number, KeptWrites>): MultiInstanceRun {
  return awaiting === null ? run : { ...run, awaiting };
}

/** The writes of the instance `index` whose `asyncAfter` job stands (Lean's `run.awaiting[index]?`), if any. */
export function runAwaiting(run: MultiInstanceRun, index: number): KeptWrites | null {
  return orderedGet(run.awaiting ?? null, index, compareItem) ?? null;
}

/** The run keeping `writes` for the instance `index` until its `asyncAfter` job runs (Lean's `awaiting.insert`, R-04). */
export function runAwait(run: MultiInstanceRun, index: number, writes: KeptWrites): MultiInstanceRun {
  return withAwaiting(run, orderedInsert(run.awaiting ?? null, index, writes, compareItem));
}

/** The items whose instances keep writes for their `asyncAfter` job, in item order, with the writes (the wire form). */
export function runAwaitingList(run: MultiInstanceRun): (readonly [number, KeptWrites])[] {
  return orderedEntries(run.awaiting ?? null);
}

/** The writes kept by item, from the wire's list in item order, or `undefined` when the list is out of order. */
export function runAwaitingOf(entries: readonly (readonly [number, KeptWrites])[]): OrderedMap<number, KeptWrites> | undefined {
  return orderedOfSortedChecked(entries, compareItem);
}

/**
 * Lean's `MultiInstanceRun.endSlot`: the run with its instance `index` ended as `slot`, no longer listed by the
 * running-scope index under the scope occurrence it ran in, and no longer awaiting its `asyncAfter` job (R-04).
 */
function runEndSlot(run: MultiInstanceRun, index: number, slot: Iteration): MultiInstanceRun {
  const was = orderedGet(run.iterations, index, compareItem);
  const scope = was === undefined ? null : runningIn(was);
  return withAwaiting({
    ...run, iterations: orderedInsert(run.iterations, index, slot, compareItem),
    active: scope === null ? run.active : activeDrop(run.active, scope, index),
  }, orderedErase(run.awaiting ?? null, index, compareItem));
}

/** Lean's `MultiInstanceRun.fill`: the run with its instance `index` completed with `output`, counted (`runEndSlot`). */
export function runFill(run: MultiInstanceRun, index: number, output: Value | null): MultiInstanceRun {
  return { ...runEndSlot(run, index, { tag: IterationTag.Completed, output }), completed: run.completed + 1 };
}

/** Lean's `MultiInstanceRun.terminate`: the run with its instance `index` terminated, counted (`runEndSlot`). */
export function runTerminate(run: MultiInstanceRun, index: number): MultiInstanceRun {
  return { ...runEndSlot(run, index, { tag: IterationTag.Terminated }), terminated: run.terminated + 1 };
}

/** Lean's `MultiInstanceRun.allEnded`: whether every instance completed or was terminated. */
export function runAllEnded(run: MultiInstanceRun): boolean {
  return run.completed + run.terminated === orderedSize(run.iterations);
}

/**
 * Lean's `MultiInstanceRecord.cancelsInstances`: whether the loop began an instance that has not completed, so is not
 * compensable (BPMN 2.0.2 §13.3.7): one still running or one whose `asyncAfter` job stands, which the loop's end
 * cancels, or one that was terminated.
 */
export function cancelsInstances(run: MultiInstanceRun): boolean {
  return run.completed !== run.begun;
}

/**
 * The instances `iterations` in item order with the run's indexes rebuilt over them, as the state decode reads a run:
 * the codec writes the list view alone, as it writes no other index.
 */
export function runIndexes(iterations: readonly Iteration[]): Pick<MultiInstanceRun, "iterations" | "begun" | "completed" | "terminated" | "active"> {
  let active: ActiveIndex = null;
  iterations.forEach((iteration, index) => {
    const scope = runningIn(iteration);
    if (scope !== null) active = activeAdd(active, scope, index);
  });
  return {
    iterations: orderedOfSorted(iterations.map((iteration, index) => [index, iteration] as const)),
    begun: iterations.filter(started).length, completed: iterations.filter(isFilled).length,
    terminated: iterations.filter(isTerminated).length, active,
  };
}

/** Lean's `MultiInstanceMap` lookup `runs[body]?`: the run under the body occurrence's key. */
export function lookupRun(runs: MultiInstanceMap, body: OccurrenceId): MultiInstanceRun | null {
  return orderedGet(runs, body, compareOccurrenceId) ?? null;
}
