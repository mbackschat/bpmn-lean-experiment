/**
 * Feature slots, transcribed from `Kernel/State/Slots.lean`: the feature-owned data of `FeatureSlots`, always present
 * and empty by default, with the records a compensation run resumes by. Part of `state.ts`, which re-exports it.
 */
import { assertNever, compareStrings, type DefinitionRef, type ElementId, type FlowId, type Value } from "../il/types.js";
import { type OccurrenceRef } from "./input.js";
import { type Binding, type StoredSuspension } from "./wait.js";
/** Re-exported for `raise.ts`, as Lean's `Kernel.State.Raise` sees `Kernel.State.Wait` only through this module. */
export { type Binding };
import { eraseRange, rangeKeys, rangeValues } from "./range.js";
import { compareParkedPlace, type ParkedIndex, parkedIndexClear, type ParkedPlace, placeOfArrival } from "./parked-order.js";
/** Re-exported for `hooks.ts` and `step/order.ts`, which read the settle record of fresh arrivals through `state.ts`. */
export { compareParkedPlace, type ParkedIndex, type ParkedPlace, placeOfArrival };
import {
  ActivationRole, activationRoleIsElement, activationRoleIsJob, compareInstanceName, compareIssue, compareOccurrenceId, compareOccurrenceName, type InstanceName, type Issue, issueText,
  type OccurrenceId, occurrenceAnchor, occurrenceIdParts, type OccurrenceKey, type OccurrenceName, orientKeyOrder, type ScopeOccurrenceId,
  scopeParent, compareScopeOccurrenceId, compareUnitKey, countMark, countUnmark, type UnitKey,
  type OrderedMap, orderedEntries, orderedErase, orderedGet, orderedGetD, orderedHas, orderedInsert, orderedInsertIfNew, orderedMinKey, orderedModify,
  orderedOfSorted, orderedOfSortedChecked, orderedSize, orderedValues,
  reachKey, ReachKeyTag, type ReachEntry, type ReachIndex, reachMark, reachUnmark,
} from "./reach.js";
/** Re-exported for `items.ts`, `raise.ts` and `journal.ts`, as Lean's `Kernel.State.Items`, `Kernel.State.Raise` and
 * `Kernel.State.Journal` see `Kernel.State.Key` only through this module. */
export {
  ActivationRole, activationRoleIsElement, activationRoleIsJob, compareIssue, compareOccurrenceId, type InstanceName, type Issue, issueText, type OccurrenceId, type OccurrenceKey,
  type OccurrenceName, orientKeyOrder, type ScopeOccurrenceId,
};

/**
 * Lean's `Variables`, one variable set keyed by name (DC21) in `compareStrings` order (Lean's `String` order), an AVL
 * tree; the state codec writes its list view (`variableList`, T75), and no reader takes another order from it.
 */
export type Variables = OrderedMap<string, Value>;

/** Lean's `Variables.toList`: the bindings in name order, the form the state codec writes. */
export function variableList(variables: Variables): Binding[] {
  return orderedEntries(variables);
}

/** The variable set whose list view is `bindings`, `undefined` when they are not in name order: the state decode. */
export function variableSetOf(bindings: readonly Binding[]): Variables | undefined {
  return orderedOfSortedChecked(bindings, compareStrings);
}

/** The variables map's list view, each set's too: the form the state codec writes. */
export function variablesList(variables: OrderedMap<ScopeOccurrenceId, Variables>): (readonly [ScopeOccurrenceId, Binding[]])[] {
  return orderedEntries(variables).map(([scope, set]) => [scope, variableList(set)] as const);
}

/**
 * The variables map whose list view is `entries` (`variablesList`), `undefined` when they or one set's bindings are not
 * in key order: the state decode.
 */
export function variablesMapOf(
  entries: readonly (readonly [ScopeOccurrenceId, readonly Binding[]])[],
): OrderedMap<ScopeOccurrenceId, Variables> | undefined {
  const sets = entries.map(([scope, bindings]) => [scope, variableSetOf(bindings)] as const);
  return sets.some(([, set]) => set === undefined) ? undefined
    : orderedOfSortedChecked(sets as readonly (readonly [ScopeOccurrenceId, Variables])[], compareScopeOccurrenceId);
}

/**
 * How an occurrence leaves: its element's own outgoing selection, the flows given (`flows []` consumes the token), or
 * `raised` by an event, which runs no retention, outflow or continuation.
 */
export enum LeaveTag { Outgoing = "outgoing", Flows = "flows", Raised = "raised" }

export type Leave =
  | { readonly tag: LeaveTag.Outgoing }
  | { readonly tag: LeaveTag.Flows; readonly selected: readonly FlowId[] }
  | { readonly tag: LeaveTag.Raised };

export const leaveOutgoing: Leave = { tag: LeaveTag.Outgoing };
export const leaveRaised: Leave = { tag: LeaveTag.Raised };
export function leaveFlows(selected: readonly FlowId[]): Leave { return { tag: LeaveTag.Flows, selected }; }

/**
 * What a triggered compensation run does for its thrower once its handlers have completed: complete an existing
 * occurrence, or begin and complete a fresh one (a caught Cancel's boundary, which `Step` numbers when the run ends).
 */
export enum ResumeTag { Complete = "complete", Occur = "occur" }

export type Resume =
  | { readonly tag: ResumeTag.Complete; readonly occurrence: OccurrenceId; readonly leave: Leave }
  | { readonly tag: ResumeTag.Occur; readonly element: ElementId; readonly scope: ScopeOccurrenceId; readonly leave: Leave };

/**
 * What a compensation run does once its handlers have completed: resume its thrower, if it waited (`SignalTag.Compensate`
 * carries no other end), or, for a group's nested run, which `beginHandler` alone starts, leave the group's context, the
 * run's own scope occurrence, and advance the run holding it as a completed handler does.
 */
export enum RunEndTag { Resume = "resume", Group = "group" }

export type RunEnd =
  | { readonly tag: RunEndTag.Resume; readonly waiting: Resume | null }
  | { readonly tag: RunEndTag.Group };

/** Lean's `CompensationRun.resume`: the resume a run holds for its thrower, `null` for a group's. */
export function runResume(run: CompensationRun): Resume | null {
  switch (run.onEnd.tag) {
    case RunEndTag.Resume:
      return run.onEnd.waiting;
    case RunEndTag.Group:
      return null;
  }
  return assertNever(run.onEnd);
}

/**
 * One instance of a Multi-Instance Activity: waiting to start, running in its instance scope occurrence, or completed
 * with the value its output data item received, `null` for a loop without one.
 */
export enum IterationTag { Waiting = "waiting", Active = "active", Completed = "completed" }

export type Iteration =
  | { readonly tag: IterationTag.Waiting }
  | { readonly tag: IterationTag.Active; readonly scope: ScopeOccurrenceId }
  | { readonly tag: IterationTag.Completed; readonly output: Value | null };

/**
 * A running Multi-Instance Activity: the scope occurrence it holds its instances in, its element and body occurrence,
 * the input collection's members as evaluated once on entry, indexed by item (probe P11), and whether it is a String
 * List, whose instances submit Strings and whose output collection is one, and one instance per item, keyed by the
 * item's index, with three indexes over them (DC21): how many began, how many completed and the items running in each
 * scope occurrence. The running-scope index is exact in every state, as in Lean (`Laws.State.Coherent.running`): a set
 * of items per scope occurrence, so two instances running in one scope occurrence, which the commit's renaming may
 * merge, both stay indexed. Only `runBeginAt`, `runFill` and the commit's renaming (`activeMerge`) write the instances
 * and their indexes.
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
   * `feature/multi-instance.ts`); `runFill` drops an item's. Absent is none, never an empty map (`runAwaiting`).
   */
  readonly awaiting?: OrderedMap<number, readonly Binding[]>;
}

/**
 * A record a completed Sub-Process's record keeps (`Compensable.children`), flat: the `Compensable` it was, without a
 * scope occurrence, which it takes only when its holder's handler or group begins, and its group key `group`, the
 * completion positions of the kept records it lies within, outermost first, `[]` for one its holder keeps directly. The
 * key, not a nested list, says which records a begun record keeps in turn, so no state type nests.
 */
export interface CompensableChild {
  readonly subject: ElementId;
  readonly handler: ElementId | null;
  readonly occurrence: OccurrenceKey;
  readonly completion: Issue;
  readonly closure: number;
  readonly rank: readonly [number, number];
  readonly snapshot: Variables;
  readonly group: readonly Issue[];
}

/**
 * Lean's `Records`: compensation records keyed by their completion position (DC13), content with no order of entry, so
 * two units that complete records leave one map in either order. A reader that orders records sorts them
 * (`feature/compensation.ts`'s `retainedBefore`).
 */
export type Records<V> = OrderedMap<Issue, V>;

/** The records whose list view is `entries`, `undefined` when they are not in key order: the state decode. */
export function recordsOfSorted<V>(entries: readonly (readonly [Issue, V])[]): Records<V> | undefined {
  return orderedOfSortedChecked(entries, compareIssue);
}

/** A run's joins as the state codec writes them: the completions in readiness-ordinal order, so an index is the ordinal. */
export function joinsList(joins: Records<number>): Issue[] {
  return orderedEntries(joins).sort(([, left], [, right]) => left - right).map(([completion]) => completion);
}

/** The joins whose list view is `completions`, each at its index as its ordinal, `undefined` for a repeated completion: the state decode. */
export function joinsOfList(completions: readonly Issue[]): Records<number> | undefined {
  return orderedOfSortedChecked(completions.map((completion, ordinal) => [completion, ordinal] as const)
    .sort(([left], [right]) => compareIssue(left, right)), compareIssue);
}

/** The handler contexts a run holds running, keyed by context scope occurrence, whose list view is `entries`: the state decode. */
export function runningOfSorted(
  entries: readonly (readonly [ScopeOccurrenceId, Compensable])[],
): OrderedMap<ScopeOccurrenceId, Compensable> | undefined {
  return orderedOfSortedChecked(entries, compareScopeOccurrenceId);
}

/** The instances' list view, each carrying its root, the form the state codec writes. */
export function instancesList(instances: FeatureSlots["instances"]): (InstanceData & { readonly root: ScopeOccurrenceId })[] {
  return orderedEntries(instances).map(([root, data]) => ({ root, ...data }));
}

/** The instances whose list view is `list` (`instancesList`), `undefined` when the roots are not in key order: the state decode. */
export function instancesOfList(list: readonly (InstanceData & { readonly root: ScopeOccurrenceId })[]): FeatureSlots["instances"] | undefined {
  return orderedOfSortedChecked(list.map(({ root, ...data }) => [root, data] as const), compareScopeOccurrenceId);
}

/**
 * A completed Activity or Scope whose compensation handler may still run: it completed in `scope`, and its handler
 * restores `snapshot` (BPMN 2.0.2 §13.5.5). `completion` is the record's order position (DC13), issued by the unit that
 * completed it and numbered at commit in the closure's position order: its key among the records (`Records`) and a kept
 * record's group key (`CompensableChild.group`). `closure` stamps the closure it completed in (`State.completionBase`)
 * and `rank` its completion's place in that closure's run order, which together order the records
 * (`feature/compensation.ts`'s `completedBefore`). `children` keeps the records
 * of a completed Sub-Process at every depth, each under its group key, for its handler to trigger recursively
 * (§13.5.5). A record without a `handler` is a group whose compensation runs its children. `occurrence` is the subject
 * occurrence's complete key, its role included, since a Multi-Instance body and its first instance share element and
 * activation: the context its handler or group restores publishes it (`publish.ts`'s `publishedScopes`).
 */
export interface Compensable {
  readonly subject: ElementId;
  readonly handler: ElementId | null;
  readonly scope: ScopeOccurrenceId;
  readonly occurrence: OccurrenceKey;
  readonly completion: Issue;
  readonly closure: number;
  /**
   * The completion's place in its closure's run order (`Ctx.issueRank`, DC13): under `DeclarationDepthFirst` the
   * `orderKey` of the unit that completed the record and of its issue, so `(closure, rank)` orders records as they
   * completed once the commit has renamed their positions; `[0, 0]` under `OrderInvariant`, whose order reads no log.
   */
  readonly rank: readonly [number, number];
  readonly snapshot: Variables;
  readonly children: Records<CompensableChild>;
}

/**
 * One compensation trigger in progress for the records retained in `scope`: handlers still `pending`, and those
 * `running` in their own context scope occurrence, each keyed by it. Once all completed, the occurrence `leave` is
 * cancelled and `onEnd` says what follows. Every keyed family is content with no order of entry, so two units
 * that advance one run leave one record in either order.
 */
export interface CompensationRun {
  readonly trigger: OccurrenceName;
  readonly scope: ScopeOccurrenceId;
  readonly pending: Records<Compensable>;
  readonly running: OrderedMap<ScopeOccurrenceId, Compensable>;
  readonly leave: OccurrenceId | null;
  readonly onEnd: RunEnd;
  /**
   * The completion positions of the run's records whose handler waits for two or more of the run's other handlers, whose
   * start is readiness work under `orderInvariant` (DC30), each with its readiness ordinal, its place among them in the
   * run's record order when the run began.
   */
  readonly joins: Records<number>;
  /**
   * Those of `joins` whose readiness is queued: still pending, so a handler that waits for one of them waits on, and
   * never started by an advance, only by their own readiness unit.
   */
  readonly readied: Records<true>;
}

/**
 * Lean's `CompensationRun.anchor?`: the occurrence a run's readiness key names beside its scope occurrence (DC30), its
 * trigger's, the Compensation throw the run resumes, or for a caught Cancel the Transaction occurrence it leaves; `null`
 * for a group's nested run, whose context scope occurrence its trigger's run holds once.
 */
export function runAnchor(run: CompensationRun): OccurrenceId | null {
  if (run.onEnd.tag === RunEndTag.Group) return null;
  const resume = run.onEnd.waiting;
  if (resume === null) return run.leave;
  switch (resume.tag) {
    case ResumeTag.Complete:
      return resume.occurrence;
    case ResumeTag.Occur:
      return run.leave;
  }
  return assertNever(resume);
}

/** Lean's `RunKey`: the scope occurrence a run's trigger started it in and that trigger, a run's key. */
export interface RunKey { readonly scope: ScopeOccurrenceId; readonly trigger: OccurrenceName; }

/**
 * Lean's `Ord RunKey` on two keys, or two runs' keys: the scope occurrence's key, then the trigger's
 * (`compareOccurrenceName`), oriented (`orientKeyOrder`).
 */
export function compareRunKey(left: RunKey, right: RunKey): number {
  return compareScopeOccurrenceId(left.scope, right.scope) || orientKeyOrder(compareOccurrenceName(left.trigger, right.trigger));
}

/**
 * Lean's `Holders`, the running-context index (DC21, DC29): under each handler or group context, the keys of the runs
 * whose `running` holds it (Lean's inner `TreeMap RunKey Unit`). It summarizes the runs and is no wire content: the
 * host strips it and rebuilds it on decode (`holdersOf`).
 */
export type Holders = OrderedMap<ScopeOccurrenceId, OrderedMap<RunKey, true>>;

/** Lean's `holdersMark`: `holders` with the run `key` holding each of `contexts`. */
function holdersMark(holders: Holders, key: RunKey, contexts: readonly ScopeOccurrenceId[]): Holders {
  return contexts.reduce<Holders>((marked, context) => orderedInsert(marked, context,
    orderedInsert(orderedGet(marked, context, compareScopeOccurrenceId) ?? null, key, true, compareRunKey), compareScopeOccurrenceId), holders);
}

/** Lean's `holdersUnmark`: `holders` with the run `key` holding none of `contexts`, a bucket left empty erased. */
function holdersUnmark(holders: Holders, key: RunKey, contexts: readonly ScopeOccurrenceId[]): Holders {
  return contexts.reduce<Holders>((unmarked, context) => {
    const rest = orderedErase(orderedGet(unmarked, context, compareScopeOccurrenceId) ?? null, key, compareRunKey);
    return orderedSize(rest) === 0 ? orderedErase(unmarked, context, compareScopeOccurrenceId) : orderedInsert(unmarked, context, rest, compareScopeOccurrenceId);
  }, holders);
}

const runKeyOf = (run: CompensationRun): RunKey => ({ scope: run.scope, trigger: run.trigger });

const runContexts = (run: CompensationRun): readonly ScopeOccurrenceId[] => orderedEntries(run.running).map(([context]) => context);

/**
 * Lean's `RunMap`, the compensation runs keyed by scope occurrence and trigger (DC21), an AVL tree; the state codec
 * writes its list view (`runList`). No reader takes an order from it.
 */
export type RunMap = OrderedMap<RunKey, CompensationRun>;

/** Lean's `runList`: the runs in key order, the form the state codec writes. */
export function runList(runs: RunMap): CompensationRun[] {
  return orderedValues(runs);
}

/** The run map whose list view is `runs`, `undefined` when they are not in key order: the state decode. */
export function runMapOf(runs: readonly CompensationRun[]): RunMap | undefined {
  return orderedOfSortedChecked(runs.map((run) => [runKeyOf(run), run] as const), compareRunKey);
}

/**
 * The running-context index of `runs`, built afresh: the host decode's rebuild (`restoreIndexes`), which a coherent
 * state holds (Lean's `Laws.State.HoldersIndexed`).
 */
export function holdersOf(runs: RunMap): Holders {
  return runList(runs).reduce<Holders>((holders, run) => holdersMark(holders, runKeyOf(run), runContexts(run)), null);
}

/** The resume index of `runs`, counted afresh: the host decode's rebuild (Lean's `Laws.State.ResumesCounted`). */
export function resumesOf(runs: RunMap): ReachIndex {
  return runList(runs).reduce<ReachIndex>((index, run) => reachMark(index, runReach(run)), null);
}

/**
 * The trigger index of `runs` built afresh, how many runs each process instance name throws in: the host decode's
 * rebuild (Lean's `Laws.State.TriggersCounted`).
 */
export function runTriggersOf(runs: RunMap): TriggerIndex {
  return countMark(null, orderedEntries(runs).map(([key]) => key.trigger.processInstanceId), compareInstanceName);
}

/** Lean's trigger index shape `TreeMap InstanceName Nat`: how many runs each process instance name throws in. */
export type TriggerIndex = OrderedMap<InstanceName, number>;

/**
 * Lean's `RetainedIndex`, the retained records' index (DC21): under each scope occurrence that holds one, the keys of the
 * records retained in it, so a reader finds a scope occurrence's records by one lookup instead of passing over every
 * record. It summarizes `retained` and is no wire content: the host strips it and rebuilds it on decode (`retainedOf`).
 */
export type RetainedIndex = OrderedMap<ScopeOccurrenceId, OrderedMap<Issue, true>>;

/** Lean's `retainedMark`: `index` with the record `record` under its scope occurrence, at `key`. */
function retainedMark(index: RetainedIndex, key: Issue, record: Compensable): RetainedIndex {
  return orderedInsert(index, record.scope,
    orderedInsert(orderedGet(index, record.scope, compareScopeOccurrenceId) ?? null, key, true, compareIssue), compareScopeOccurrenceId);
}

/** Lean's `retainedUnmark`: `index` without the record `record` at `key`, a bucket left empty erased. */
function retainedUnmark(index: RetainedIndex, key: Issue, record: Compensable): RetainedIndex {
  const rest = orderedErase(orderedGet(index, record.scope, compareScopeOccurrenceId) ?? null, key, compareIssue);
  return orderedSize(rest) === 0
    ? orderedErase(index, record.scope, compareScopeOccurrenceId)
    : orderedInsert(index, record.scope, rest, compareScopeOccurrenceId);
}

/**
 * Lean's `retainedReindex`: `index` moved from the records `before` to the records `after` at the keys `keys` alone,
 * every record `before` holds at one of them unmarked, then every record `after` holds there marked.
 */
export function retainedReindex(
  index: RetainedIndex, before: Records<Compensable>, after: Records<Compensable>, keys: readonly Issue[],
): RetainedIndex {
  const unmarked = keys.reduce((moved, key) => {
    const record = orderedGet(before, key, compareIssue);
    return record === undefined ? moved : retainedUnmark(moved, key, record);
  }, index);
  return keys.reduce((moved, key) => {
    const record = orderedGet(after, key, compareIssue);
    return record === undefined ? moved : retainedMark(moved, key, record);
  }, unmarked);
}

/** Lean's `retainedOf`: the index of `records` built in one pass, the host decode's rebuild (`Laws.State.RetainedIndexed`). */
export function retainedOf(records: Records<Compensable>): RetainedIndex {
  return orderedEntries(records).reduce<RetainedIndex>((index, [key, record]) => retainedMark(index, key, record), null);
}

/**
 * `feature/compensation.ts`'s data: the retained records and the triggers in progress, `runs` Lean's `runMap`;
 * `holders` is the running-context index of `runs`.
 */
export interface Compensations {
  readonly retained: Records<Compensable>;
  readonly runs: RunMap;
  readonly holders: Holders;
  /** Lean's resume index `Compensations.resumes` (DC21): the positions the runs' resumes hold, rebuilt on decode. */
  readonly resumes: ReachIndex;
  /**
   * Lean's trigger index `Compensations.triggers` (DC21, DC24): how many runs each process instance name throws in, which
   * the commit reads where it asks whether a closure still names an instance (`instanceLive`); rebuilt on decode.
   */
  readonly triggers: TriggerIndex;
  /**
   * Lean's `Compensations.touchedRuns` and `touchedRetained`: the runs and the retained records, by completion, a closure
   * wrote, the only ones that may hold an identity it issued, so the commit renames only them; empty in a committed state.
   */
  readonly touchedRuns: OrderedMap<RunKey, true>;
  readonly touchedRetained: Records<true>;
  /** Lean's `Compensations.retainedIn`: the retained records by scope occurrence (`RetainedIndex`), rebuilt on decode. */
  readonly retainedIn: RetainedIndex;
}

/** Lean's `runMap.get?`: the run of key `key`, found by its key. */
export function compensationsGet(compensation: Compensations, key: RunKey): CompensationRun | null {
  return orderedGet(compensation.runs, key, compareRunKey) ?? null;
}

/** Lean's `Compensations.putRun`: `run` in place of the run under its key, the indexes moved with it, marked for the commit. */
export function compensationsPutRun(compensation: Compensations, run: CompensationRun): Compensations {
  const key = runKeyOf(run);
  const replaced = orderedGet(compensation.runs, key, compareRunKey) ?? null;
  return {
    ...compensation,
    runs: putRun(compensation.runs, run),
    holders: holdersMark(holdersUnmark(compensation.holders, key, replaced === null ? [] : runContexts(replaced)), key, runContexts(run)),
    resumes: reachUnmark(reachMark(compensation.resumes, runReach(run)), runReach(replaced ?? undefined)),
    triggers: countUnmark(countMark(compensation.triggers, [run.trigger.processInstanceId], compareInstanceName),
      replaced === null ? [] : [run.trigger.processInstanceId], compareInstanceName),
    touchedRuns: orderedInsert(compensation.touchedRuns, key, true, compareRunKey),
  };
}

/** Lean's `Compensations.removeRun`: the run of key `key` gone, with the contexts and the resume it held. */
export function compensationsRemoveRun(compensation: Compensations, key: RunKey): Compensations {
  const erased = orderedGet(compensation.runs, key, compareRunKey);
  if (erased === undefined) return compensation;
  return {
    ...compensation,
    runs: orderedErase(compensation.runs, key, compareRunKey),
    holders: holdersUnmark(compensation.holders, key, runContexts(erased)),
    resumes: reachUnmark(compensation.resumes, runReach(erased)),
    triggers: countUnmark(compensation.triggers, [key.trigger.processInstanceId], compareInstanceName),
  };
}

/** Lean's `Compensations.putReach`: the scope occurrences whose resumes `putRun run` moves, the replaced run's and `run`'s. */
export function compensationsPutReach(compensation: Compensations, run: CompensationRun): ScopeOccurrenceId[] {
  const replaced = orderedGet(compensation.runs, runKeyOf(run), compareRunKey);
  return [...runReach(run), ...runReach(replaced)].map(([at]) => at);
}

/** Lean's `Compensations.removeReach`: the scope occurrences whose resumes `removeRun key` moves, the removed run's. */
export function compensationsRemoveReach(compensation: Compensations, key: RunKey): ScopeOccurrenceId[] {
  return runReach(orderedGet(compensation.runs, key, compareRunKey)).map(([at]) => at);
}

/**
 * Lean's `Compensations.dropReach`: the scope occurrences whose resumes `dropScopes inside` moves, the dropped runs',
 * each scope occurrence's runs one key range (`runKeyScopeAnchor`).
 */
export function compensationsDropReach(compensation: Compensations, inside: readonly ScopeOccurrenceId[]): ScopeOccurrenceId[] {
  return inside.flatMap((scope) =>
    rangeValues(compensation.runs, runKeyScopeAnchor(scope), (key) => compareScopeOccurrenceId(key.scope, scope) === 0,
      compareRunKey).flatMap(runReach).map(([at]) => at));
}

/** Lean's `Compensations.moveRuns`: the runs `found` replaced by `moved`, each through `removeRun` and `putRun`. */
export function compensationsMoveRuns(
  found: readonly CompensationRun[], moved: readonly CompensationRun[], compensation: Compensations,
): Compensations {
  return moved.reduce(compensationsPutRun, found.reduce((kept, run) => compensationsRemoveRun(kept, runKeyOf(run)), compensation));
}

/**
 * Lean's `Compensations.unholdContext`: the context `context` no longer running in the run of key `key`, found by its key,
 * marked for the commit.
 */
export function compensationsUnholdContext(compensation: Compensations, key: RunKey, context: ScopeOccurrenceId): Compensations {
  return {
    ...compensation,
    runs: orderedModify(compensation.runs, key, compareRunKey, (run) => ({ ...run, running: orderedErase(run.running, context, compareScopeOccurrenceId) })),
    holders: holdersUnmark(compensation.holders, key, [context]),
    touchedRuns: orderedInsert(compensation.touchedRuns, key, true, compareRunKey),
  };
}

/**
 * Lean's `Compensations.retainedWithin`: the records retained in one of the scope occurrences `scopes`, in key order, each
 * scope occurrence's keys read off the index, each record looked up by key and kept only if it lies in one of them.
 */
export function compensationsRetainedWithin(compensation: Compensations, scopes: readonly ScopeOccurrenceId[]): Compensable[] {
  const keys = scopes.reduce<OrderedMap<Issue, true>>((found, scope) =>
    orderedEntries(orderedGet(compensation.retainedIn, scope, compareScopeOccurrenceId) ?? null)
      .reduce((more, [key]) => orderedInsert(more, key, true, compareIssue), found), null);
  return orderedEntries(keys).flatMap(([key]) => {
    const record = orderedGet(compensation.retained, key, compareIssue);
    return record !== undefined && scopes.includes(record.scope) ? [record] : [];
  });
}

/**
 * Lean's `Compensations.dropRetainedIn`: the records retained in the scope occurrences `scopes` gone, each scope
 * occurrence's keys read off the index and each record erased by key, the index moved at them alone (DC21).
 */
export function compensationsDropRetainedIn(compensation: Compensations, scopes: readonly ScopeOccurrenceId[]): Compensations {
  const keys = scopes.flatMap((scope) =>
    orderedEntries(orderedGet(compensation.retainedIn, scope, compareScopeOccurrenceId) ?? null).map(([key]) => key));
  const retained = keys.reduce((records, key) => orderedErase(records, key, compareIssue), compensation.retained);
  return { ...compensation, retained, retainedIn: retainedReindex(compensation.retainedIn, compensation.retained, retained, keys) };
}

/** Lean's `RunKey.scopeAnchor`: the key that anchors the run keys of `scope`, which lead with it. */
export function runKeyScopeAnchor(scope: ScopeOccurrenceId): RunKey {
  return { scope, trigger: { processInstanceId: "", element: "", activation: 0 } };
}

/**
 * Lean's `Compensations.dropScopes`: the runs whose scope occurrence lies in `inside` gone, each through `removeRun`,
 * so every index shifts at the runs it drops alone; a scope occurrence's runs are one key range (`runKeyScopeAnchor`).
 */
export function compensationsDropScopes(compensation: Compensations, inside: readonly ScopeOccurrenceId[]): Compensations {
  return inside.reduce((kept, scope) =>
    rangeKeys(kept.runs, runKeyScopeAnchor(scope), (key) => compareScopeOccurrenceId(key.scope, scope) === 0,
      compareRunKey).reduce(compensationsRemoveRun, kept), compensation);
}

/**
 * Lean's `Compensations.holder?`: the run holding the context `context`, the first in key order, the run under the
 * index's least key there, which the read checks holds `context`, so an incoherent index finds no run rather than a
 * wrong one.
 */
export function compensationsHolder(compensation: Compensations, context: ScopeOccurrenceId): CompensationRun | null {
  const key = orderedMinKey(orderedGet(compensation.holders, context, compareScopeOccurrenceId) ?? null);
  if (key === undefined) return null;
  const run = orderedGet(compensation.runs, key, compareRunKey) ?? null;
  return run !== null && orderedHas(run.running, context, compareScopeOccurrenceId) ? run : null;
}

/** Lean's `Compensations.held`: whether some run holds the context `context` (`compensationsHolder`). */
export function compensationsHeld(compensation: Compensations, context: ScopeOccurrenceId): boolean {
  return compensationsHolder(compensation, context) !== null;
}

/**
 * The record whose handler or group runs in the context scope occurrence `context`, of the first run holding it: the
 * one record a context restores, since a run begins each record it takes in a context of its own.
 */
export function compensationsRestoredIn(compensation: Compensations, context: ScopeOccurrenceId): Compensable | null {
  return orderedGet(compensationsHolder(compensation, context)?.running ?? null, context, compareScopeOccurrenceId) ?? null;
}

/**
 * An occurrence waiting at a join, with the flow its token arrived on, and the scope occurrence its occurrence's key
 * leads with (Lean's `waiting.occurrence.scope`, DC14), held beside the key since a TypeScript key is text a read would parse.
 */
export interface Parked { readonly occurrence: OccurrenceId; readonly flow: FlowId; readonly scope: ScopeOccurrenceId; }

/**
 * Lean's `ParkedMap`: the arrivals waiting at joins, each under its occurrence's key (DC14, DC21), an AVL tree since every
 * join arrival parks and every firing takes arrivals off; the state codec writes its list view (`parkedList`). No reader
 * takes an order from it: parking order is read as the arrivals' order positions (`parkedLeastBy`, `offerSlots`).
 */
export type ParkedMap = OrderedMap<OccurrenceId, Parked>;

/** Lean's `parkedList`: the parked arrivals in key order. */
export function parkedList(parked: ParkedMap): readonly Parked[] {
  return orderedEntries(parked).map(([, waiting]) => waiting);
}

/**
 * The parked map holding the arrivals `parked` under their occurrences' keys, the inverse of `parkedList`: what the
 * commit's renaming and the host's state decode build (Lean renames by a fold into an empty map and has no state codec).
 */
export function parkedMapOf(parked: readonly Parked[]): ParkedMap {
  return parked.reduce<ParkedMap>((map, waiting) => orderedInsert(map, waiting.occurrence, waiting, compareOccurrenceId), null);
}

/**
 * An occurrence waiting for an unavailable InputSet in its scope occurrence. It records no flow: it waits whether or not
 * a token began it, and only its scope occurrence's clearing ends the wait.
 */
export interface Held { readonly occurrence: OccurrenceId; readonly scope: ScopeOccurrenceId; }

/**
 * Lean's `HeldMap`, the held occurrences keyed by occurrence (DC21), an AVL tree; the state codec writes its list view
 * (`heldList`). No reader takes an order from it.
 */
export type HeldMap = OrderedMap<OccurrenceId, Held>;

/** Lean's `heldList`: the held occurrences in key order, the form the state codec writes. */
export function heldList(held: HeldMap): Held[] {
  return orderedValues(held);
}

/** The held map whose list view is `held`, `undefined` when it is not in key order: the state decode. */
export function heldMapOf(held: readonly Held[]): HeldMap | undefined {
  return orderedOfSortedChecked(held.map((entry) => [entry.occurrence, entry] as const), compareOccurrenceId);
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
function clearRuns(owner: ScopeOwner, runs: MultiInstanceMap, inside: readonly ScopeOccurrenceId[]): MultiInstanceMap {
  return inside.reduce((left, scope) => clearRun(owner, left, scope), runs);
}

/** The run map whose list view is `runs`, `undefined` when they are not in key order: the state decode. */
export function multiInstanceMapOf(runs: readonly MultiInstanceRun[]): MultiInstanceMap | undefined {
  return orderedOfSortedChecked(runs.map((run) => [run.occurrence, run] as const), compareOccurrenceId);
}

/**
 * Lean's `Parked.leastBy`: the parked arrival of `entries` whose occurrence's issue comes first under `le`, the first of
 * those tied. The arrivals at one join in one scope occurrence are occurrences of one element there, so their issues are
 * their order positions (DC13).
 */
export function parkedLeastBy(le: (left: Issue, right: Issue) => boolean, entries: readonly Parked[]): Parked | null {
  let found: Parked | null = null;
  for (const waiting of entries) {
    if (found === null || !le(occurrenceIdParts(found.occurrence).ordinal, occurrenceIdParts(waiting.occurrence).ordinal)) found = waiting;
  }
  return found;
}

/**
 * Lean's `Parked.earlier`: which of two arrivals a least read keeps, the first under `le`, of two tied the one of lesser
 * occurrence key, as `parkedLeastBy` keeps the first of a list in key order.
 */
export function parkedEarlier(le: (left: Issue, right: Issue) => boolean, a: Parked, b: Parked): Parked {
  const left = occurrenceIdParts(a.occurrence).ordinal;
  const right = occurrenceIdParts(b.occurrence).ordinal;
  if (!le(left, right)) return b;
  if (!le(right, left)) return a;
  return compareOccurrenceId(a.occurrence, b.occurrence) <= 0 ? a : b;
}

/** Lean's `Parked.pickStep`: one step of a least read over candidates, the earlier of the least so far and `waiting`. */
export function parkedPickStep(le: (left: Issue, right: Issue) => boolean, found: Parked | null, waiting: Parked): Parked {
  return found === null ? waiting : parkedEarlier(le, found, waiting);
}

/**
 * Lean's `parkedReport`: `reports` with `arrivals` reported under `issuer`. The reports (Lean's `ParkedReports`, written
 * out where used, since no alias names a unit-keyed map) hold the arrivals whose parking each unit of the closure changed,
 * under the unit, as each was parked, which the closure's settle record re-reads once the unit ran (`rereadRuns`):
 * content keyed by unit, holding no run-log value (DC4), which the commit empties (`orderJournal`).
 */
export function parkedReport(
  reports: OrderedMap<UnitKey, readonly Parked[]>, issuer: UnitKey, arrivals: readonly Parked[],
): OrderedMap<UnitKey, readonly Parked[]> {
  if (arrivals.length === 0) return reports;
  return orderedInsert(reports, issuer, [...arrivals, ...orderedGetD(reports, issuer, compareUnitKey, [])], compareUnitKey);
}

/**
 * Lean's `parkedReported`: every arrival `reports` holds under any unit, a list whose one reader re-reads each arrival
 * from the state (`seededRuns`), so the order of the units is read nowhere (KD7).
 */
export function parkedReported(reports: OrderedMap<UnitKey, readonly Parked[]>): readonly Parked[] {
  return orderedEntries(reports).reduce<readonly Parked[]>((all, [, arrivals]) => [...arrivals, ...all], []);
}

/** Lean's `DecidableEq Parked`: the same occurrence on the same flow; the scope occurrence is the key's. */
export function parkedEquals(left: Parked, right: Parked): boolean {
  return left.occurrence === right.occurrence && left.flow === right.flow;
}

/**
 * A process instance's own facts, under its root scope occurrence (`FeatureSlots.instances`): its business key, for a
 * called instance the definition its Call bound, kept per instance so recovery never re-resolves it (PC-SCOPE-03,
 * PC-MESSAGE-08), and whether it is suspended, absent when active (`suspensionOf`).
 */
export interface InstanceData {
  readonly businessKey: string | null;
  readonly definition: DefinitionRef | null;
  readonly suspension?: StoredSuspension;
}

/**
 * Feature-owned data. `parked` holds the occurrences that reached a join and wait for its other incoming flows
 * (`feature/flow.ts`), by occurrence: Lean's `parkedMap`, whose list view is `parkedList`; `held` holds those at an Activity whose InputSet is unavailable (BPMN 2.0.2 §10.4.2,
 * `feature/work.ts`), by occurrence: Lean's `heldMap`. `multiInstances` holds the running Multi-Instance Activities keyed
 * by body occurrence: Lean's `multiInstanceMap`. `parkedIndex` is the parking order index of `parked` (DC14, DC21), written
 * with it only by the State layer; `parkedBy` the closure's reports of it. `touchedBodies` names the Multi-Instance runs a
 * closure wrote (`setRun`), which the commit renames (`renameTouched`); empty in every committed state.
 */
export interface FeatureSlots {
  readonly parked: ParkedMap;
  readonly parkedIndex: ParkedIndex;
  readonly parkedBy: OrderedMap<UnitKey, readonly Parked[]>;
  readonly held: HeldMap;
  readonly multiInstances: MultiInstanceMap;
  readonly touchedBodies: OrderedMap<OccurrenceId, true>;
  readonly compensation: Compensations;
  /** Each process instance's facts under its root scope occurrence: content with no order of entry. */
  readonly instances: OrderedMap<ScopeOccurrenceId, InstanceData>;
}

/**
 * The scope occurrences a slot keeps alive. Every slot's own entry is an open occurrence or a child occurrence already,
 * so only the join and held waits count here. One of the three places that enumerate the slots.
 */
export function featureSlotsKeptAlive(slots: FeatureSlots): readonly ScopeOccurrenceId[] {
  return [...parkedList(slots.parked).map((entry) => entry.scope), ...heldList(slots.held).map((entry) => entry.scope)];
}

/**
 * The slot entries that survive removing the scope occurrences `inside`, of which `nested` are the children. The
 * arrivals parked in each are cut as its key range, since a parked key is its occurrence's, which leads with the scope
 * occurrence (DC21), and so are the occurrences held in each, the Multi-Instance runs by the owner of each (`owner`,
 * `clearRuns`), the called instances by the key of each child, and the retained compensation records of each child as
 * the keys the index lists there (`compensationsDropRetainedIn`). One of the three places that enumerate the slots.
 */
export function featureSlotsClear(
  slots: FeatureSlots,
  owner: ScopeOwner,
  inside: readonly ScopeOccurrenceId[],
  nested: readonly ScopeOccurrenceId[],
): FeatureSlots {
  return {
    parked: inside.reduce((parked, scope) =>
      eraseRange(parked, occurrenceAnchor(scope), (key) => occurrenceIdParts(key).scope === scope, compareOccurrenceId), slots.parked),
    parkedIndex: inside.reduce(parkedIndexClear, slots.parkedIndex),
    parkedBy: slots.parkedBy,
    held: inside.reduce((held, scope) =>
      eraseRange(held, occurrenceAnchor(scope), (key) => occurrenceIdParts(key).scope === scope, compareOccurrenceId), slots.held),
    multiInstances: clearRuns(owner, slots.multiInstances, inside),
    touchedBodies: slots.touchedBodies,
    compensation: compensationsDropRetainedIn(compensationsDropScopes(slots.compensation, inside), nested),
    instances: nested.reduce((instances, child) => orderedErase(instances, child, compareScopeOccurrenceId), slots.instances),
  };
}

/**
 * An occurrence a slot holds suspended: neither an open item nor a token, yet it continues in scope occurrence `scope`
 * once its wait ends, leaving as `leave` says.
 */
export interface Suspended { readonly element: ElementId; readonly scope: ScopeOccurrenceId; readonly leave: Leave; }

/**
 * Lean's `Resume.suspended?`: the occurrence a compensation run's resume holds suspended, a waiting Compensation throw's
 * or a caught Cancel's boundary, which continues once the run's handlers have completed. A group's nested run holds no
 * resume: it goes on in the run holding it, whose own resume counts.
 */
export function resumeSuspended(resume: Resume): Suspended {
  switch (resume.tag) {
    case ResumeTag.Complete: {
      const { element, scope } = occurrenceIdParts(resume.occurrence);
      return { element, scope, leave: resume.leave };
    }
    case ResumeTag.Occur:
      return { element: resume.element, scope: resume.scope, leave: resume.leave };
  }
  return assertNever(resume);
}

/**
 * Lean's `Suspended.reach`: a suspended occurrence is a position of the element it leaves from by its outgoing flows,
 * or of each flow it leaves on, in its scope occurrence; one that leaves raising continues on none.
 */
export function suspendedReach(waiting: Suspended): ReachEntry[] {
  switch (waiting.leave.tag) {
    case LeaveTag.Outgoing:
      return [[waiting.scope, reachKey(ReachKeyTag.Element, waiting.element)]];
    case LeaveTag.Flows:
      return waiting.leave.selected.map((flow): ReachEntry => [waiting.scope, reachKey(ReachKeyTag.Flow, flow)]);
    case LeaveTag.Raised:
      return [];
  }
  return assertNever(waiting.leave);
}

/** Lean's `RunRecord.reach`: a compensation run is the positions of the occurrence its resume holds suspended. */
export function runReach(run: CompensationRun | undefined): ReachEntry[] {
  const resume = run === undefined ? null : runResume(run);
  return resume === null ? [] : suspendedReach(resumeSuspended(resume));
}

/** Lean's `Parked.reach`: a parked arrival is a position of its flow, parked, in its scope occurrence. */
export function parkedReach(waiting: Parked | undefined): ReachEntry[] {
  return waiting === undefined ? [] : [[waiting.scope, reachKey(ReachKeyTag.Parked, waiting.flow)]];
}

/** Lean's `Held.reach`: a held occurrence is a position of its element in its scope occurrence. */
export function heldReach(held: Held | undefined): ReachEntry[] {
  return held === undefined ? [] : [[held.scope, reachKey(ReachKeyTag.Element, occurrenceIdParts(held.occurrence).element)]];
}

/** Lean's `HeldMap.insert` under the held occurrence's own key: it replaces the one there. */
export function insertHeld(held: HeldMap, entry: Held): HeldMap {
  return orderedInsert(held, entry.occurrence, entry, compareOccurrenceId);
}

/** Lean's `MultiInstanceMap.insert` under the body occurrence's key: it replaces the run there. */
export function insertRun(runs: MultiInstanceMap, run: MultiInstanceRun): MultiInstanceMap {
  return orderedInsert(runs, run.occurrence, run, compareOccurrenceId);
}

/** Lean's `RunMap.put`: `run` in place of the compensation run under its key. */
export function putRun(runs: RunMap, run: CompensationRun): RunMap {
  return orderedInsert(runs, runKeyOf(run), run, compareRunKey);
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

/** The scope occurrence an instance runs in, `null` for one waiting or completed. */
function runningIn(slot: Iteration): ScopeOccurrenceId | null {
  switch (slot.tag) {
    case IterationTag.Active:
      return slot.scope;
    case IterationTag.Waiting:
    case IterationTag.Completed:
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
      return false;
  }
  return assertNever(slot);
}

/** Whether an instance began. */
function started(slot: Iteration): boolean {
  switch (slot.tag) {
    case IterationTag.Active:
    case IterationTag.Completed:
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
function withAwaiting({ awaiting: _awaiting, ...run }: MultiInstanceRun, awaiting: OrderedMap<number, readonly Binding[]>): MultiInstanceRun {
  return awaiting === null ? run : { ...run, awaiting };
}

/** The writes of the instance `index` whose `asyncAfter` job stands (Lean's `run.awaiting[index]?`), if any. */
export function runAwaiting(run: MultiInstanceRun, index: number): readonly Binding[] | null {
  return orderedGet(run.awaiting ?? null, index, compareItem) ?? null;
}

/** The run keeping `writes` for the instance `index` until its `asyncAfter` job runs (Lean's `awaiting.insert`, R-04). */
export function runAwait(run: MultiInstanceRun, index: number, writes: readonly Binding[]): MultiInstanceRun {
  return withAwaiting(run, orderedInsert(run.awaiting ?? null, index, writes, compareItem));
}

/** The items whose instances keep writes for their `asyncAfter` job, in item order, with the writes (the wire form). */
export function runAwaitingList(run: MultiInstanceRun): (readonly [number, readonly Binding[]])[] {
  return orderedEntries(run.awaiting ?? null);
}

/** The writes kept by item, from the wire's list in item order, or `undefined` when the list is out of order. */
export function runAwaitingOf(entries: readonly (readonly [number, readonly Binding[]])[]): OrderedMap<number, readonly Binding[]> | undefined {
  return orderedOfSortedChecked(entries, compareItem);
}

/**
 * Lean's `MultiInstanceRun.fill`: the run with its instance `index` completed with `output`, counted, no longer listed
 * by the running-scope index under the scope occurrence it ran in, and no longer awaiting its `asyncAfter` job (R-04).
 */
export function runFill(run: MultiInstanceRun, index: number, output: Value | null): MultiInstanceRun {
  const slot = orderedGet(run.iterations, index, compareItem);
  const scope = slot === undefined ? null : runningIn(slot);
  return withAwaiting({
    ...run, iterations: orderedInsert(run.iterations, index, { tag: IterationTag.Completed, output }, compareItem),
    completed: run.completed + 1, active: scope === null ? run.active : activeDrop(run.active, scope, index),
  }, orderedErase(run.awaiting ?? null, index, compareItem));
}

/**
 * Lean's `MultiInstanceRecord.cancelsInstances`: whether the loop began an instance that has not completed, one still
 * running or one whose `asyncAfter` job stands, which the loop's end cancels.
 */
export function cancelsInstances(run: MultiInstanceRun): boolean {
  return run.completed !== run.begun;
}

/**
 * The instances `iterations` in item order with the run's indexes rebuilt over them, as the state decode reads a run:
 * the codec writes the list view alone, as it writes no other index.
 */
export function runIndexes(iterations: readonly Iteration[]): Pick<MultiInstanceRun, "iterations" | "begun" | "completed" | "active"> {
  let active: ActiveIndex = null;
  iterations.forEach((iteration, index) => {
    const scope = runningIn(iteration);
    if (scope !== null) active = activeAdd(active, scope, index);
  });
  return {
    iterations: orderedOfSorted(iterations.map((iteration, index) => [index, iteration] as const)),
    begun: iterations.filter(started).length, completed: iterations.filter(isFilled).length, active,
  };
}

/** Lean's `MultiInstanceMap` lookup `runs[body]?`: the run under the body occurrence's key. */
export function lookupRun(runs: MultiInstanceMap, body: OccurrenceId): MultiInstanceRun | null {
  return orderedGet(runs, body, compareOccurrenceId) ?? null;
}

/** Lean's `TreeMap.insert` on a variable set: `value` under `name`, replacing the value there, kept in name order. */
export function insertVariable(variables: Variables, name: string, value: Value): Variables {
  return orderedInsert(variables, name, value, compareStrings);
}

/** Lean's `TreeMap.insertIfNew` on a variable set: `value` under `name` unless the set binds `name` already. */
export function insertVariableIfNew(variables: Variables, name: string, value: Value): Variables {
  return orderedInsertIfNew(variables, name, value, compareStrings);
}

/** Lean's `Variables.ofBindings`: `bindings` as a variable set, a name bound twice keeping the value bound last (#147). */
export function variablesOfBindings(bindings: readonly Binding[]): Variables {
  return bindings.reduce<Variables>((set, [name, value]) => insertVariable(set, name, value), null);
}
