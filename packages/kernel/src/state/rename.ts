/**
 * The renaming at commit (DC12), transcribed from `Kernel/State/Rename.lean`: an issue renaming applied to every identity
 * a committed state holds, scope occurrence keys, occurrence keys and item keys, wherever the state holds them. Part of
 * the State layer, above `state.ts`, since it writes the state's families (guard 17); `step/commit.ts` chooses the
 * renaming and renames continuations.
 */
import {
  activeMerge, type ActiveIndex, CauseTag, childScope, compareItemKey, type Cause, type Compensable, type CompensationRun, type Continuation, type FeatureSlots, freshIssue, holdersOf, putRun,
  type HeldMap, insertHeld, insertRun, insertOccurrence, insertScope, type Issue, type ItemKey, type Iteration, IterationTag, type OccurrenceId,
  occurrenceId, type OccurrenceMap, occurrenceIdParts, type OccurrenceKey, type OccurrenceName, renameInstanceName, type InstanceFailure,
  type Resume, ResumeTag, type ScopeMap, type ScopeOccurrenceId, scopeHead, type State, type Transition,
  busyMark, reachMark, compareOccurrenceId, compareScopeOccurrenceId, parkedList, parkedMapOf, orderedEntries, orderedInsert, occurrenceList, heldList, multiInstanceList, type MultiInstanceMap,
  type ReportList, type RunMap, runList, orderedMapValues, type ParkedMap, type UnitKey, orderedGet, orderedErase, orderedSize,
  scopeList,
  insertItem, itemList, type OpenItems, allTokens, featureSlotsKeptAlive, heldReach, resumesOf, occurrenceBusy, openItemBusy, openItemReach,
  parkedReach, type ReachEntry, scopeOccurrenceParent, scopeReach, tokenReach, compareInstanceName, runTriggersOf,
} from "../state.js";
import { assertNever, compareStrings } from "../il/types.js";
import { calledNames, countMark, idleSeedOf, itemByElement, itemsOf, ownersOf } from "./busy.js";
import { compareParkedPlace, type ParkedIndex, parkedIndexOf, placeOfArrival } from "./parked-order.js";
import { ClaimSlotTag, positionUnit, type IssueTable } from "./issue.js";

/** An issue renaming that fixes every committed issue. */
export type Rename = (issue: Issue) => Issue;

/**
 * Lean's `renameScope`: `scope` with every fresh segment renamed by `rename`. A committed segment has only committed
 * segments above it, since a scope occurrence entered in a closure is entered in one that stands, so the walk stops at
 * the first committed segment and a committed key is returned as it is.
 */
export function renameScope(rename: Rename, scope: ScopeOccurrenceId): ScopeOccurrenceId {
  const head = scopeHead(scope);
  if (head === null || freshIssue(head[0].ordinal) === null) return scope;
  const [{ element, ordinal }, parent] = head;
  return childScope(renameScope(rename, parent), element, rename(ordinal));
}

export function renameId(rename: Rename, id: OccurrenceId): OccurrenceId {
  const { scope, element, ordinal } = occurrenceIdParts(id);
  return occurrenceId(renameScope(rename, scope), element, rename(ordinal));
}

function renameItemKey(rename: Rename, key: ItemKey): ItemKey {
  return { ...key, occurrence: renameId(rename, key.occurrence), ordinal: rename(key.ordinal) };
}

/** Lean's `renameKey`: a public key with its process instance's name and its activation committed. */
function renameKey(rename: Rename, key: OccurrenceKey): OccurrenceKey {
  return { ...key, processInstanceId: renameInstanceName(key.processInstanceId, rename), activation: rename(key.activation) };
}

function renameName(rename: Rename, name: OccurrenceName): OccurrenceName {
  return { ...name, processInstanceId: renameInstanceName(name.processInstanceId, rename), activation: rename(name.activation) };
}

function renameFailure(rename: Rename, failure: InstanceFailure): InstanceFailure {
  return { ...failure, occurrence: renameName(rename, failure.occurrence),
    related: failure.related.map(([role, name]) => [role, renameName(rename, name)] as const) };
}

function renameCompensable(rename: Rename, record: Compensable): Compensable {
  return { ...record, scope: renameScope(rename, record.scope), occurrence: renameKey(rename, record.occurrence),
    children: record.children.map((child) => ({ ...child, occurrence: renameKey(rename, child.occurrence) })) };
}

function renameResume(rename: Rename, resume: Resume): Resume {
  switch (resume.tag) {
    case ResumeTag.Complete:
      return { ...resume, occurrence: renameId(rename, resume.occurrence) };
    case ResumeTag.Occur:
      return { ...resume, scope: renameScope(rename, resume.scope) };
    case ResumeTag.Group:
      return { ...resume, context: renameScope(rename, resume.context) };
  }
  return assertNever(resume);
}

function renameIteration(rename: Rename, iteration: Iteration): Iteration {
  switch (iteration.tag) {
    case IterationTag.Active:
      return { ...iteration, scope: renameScope(rename, iteration.scope) };
    case IterationTag.Waiting:
    case IterationTag.Completed:
      return iteration;
  }
  return assertNever(iteration);
}

/**
 * Lean's `freshOccurrences`: the occurrence keys of the fresh occurrence issues of `issued`, each from its claim's scope
 * occurrence and element: the only keys the commit's renaming moves.
 */
function freshOccurrences(issued: IssueTable): OccurrenceId[] {
  return orderedEntries(issued).flatMap(([issue, entry]) =>
    freshIssue(issue) !== null && entry.slot.tag === ClaimSlotTag.Occurrence ? [occurrenceId(entry.slot.slot.parent, entry.slot.slot.element, issue)] : []);
}

/**
 * Lean's `touchedArrivals`: the arrivals of `parked` the commit's renaming may move, from the smaller source: the map's
 * keys of fresh issue when it is no larger than the issue table `issued`, else the table's fresh occurrence keys, so a
 * commit pays for the fewer of its parked arrivals and its issues.
 */
export function touchedArrivals(parked: ParkedMap, issued: IssueTable): OccurrenceId[] {
  return orderedSize(parked) <= orderedSize(issued)
    ? parkedList(parked).flatMap((waiting) => freshIssue(occurrenceIdParts(waiting.occurrence).ordinal) === null ? [] : [waiting.occurrence])
    : freshOccurrences(issued);
}

/** Lean's `offerSeed.map (renameScope r)`, in its order. */
function renameSeed(seed: ReportList, scope: (key: ScopeOccurrenceId) => ScopeOccurrenceId): ReportList {
  const renamed: ScopeOccurrenceId[] = [];
  for (let at = seed; at !== null; at = at.rest) renamed.push(scope(at.scope));
  return renamed.reduceRight<ReportList>((rest, key) => ({ scope: key, rest }), null);
}

/**
 * Lean's `renameParkedIndex`: the parking order index `index` of `parked` renamed at the arrivals `touched`, their places
 * erased, then their renamed places inserted, every other place kept, so a commit pays for the closure's issues, not for
 * the map. A fresh place names its issue's unit, which the closure's issue table `issued` holds.
 */
function renameParkedIndex(rename: Rename, issued: IssueTable, parked: ParkedMap, index: ParkedIndex, touched: readonly OccurrenceId[]): ParkedIndex {
  const unitOf = (issue: Issue): UnitKey => positionUnit(issued, issue);
  const kept = touched.reduce((places, id) => {
    const waiting = orderedGet(parked, id, compareOccurrenceId);
    return waiting === undefined ? places : orderedErase(places, placeOfArrival(0, id, waiting.flow, unitOf), compareParkedPlace);
  }, index);
  return touched.reduce((places, id) => {
    const waiting = orderedGet(parked, id, compareOccurrenceId);
    return waiting === undefined ? places : orderedInsert(places, placeOfArrival(0, renameId(rename, id), waiting.flow, unitOf), true, compareParkedPlace);
  }, kept);
}

function renameSlots(rename: Rename, issued: IssueTable, slots: FeatureSlots): FeatureSlots {
  const scope = (key: ScopeOccurrenceId): ScopeOccurrenceId => renameScope(rename, key);
  const id = (key: OccurrenceId): OccurrenceId => renameId(rename, key);
  // Renamed runs are inserted afresh under their renamed keys, as Lean's fold into an empty map inserts them.
  const runs = runList(slots.compensation.runs).reduce<RunMap>((renamed, run) => putRun(renamed, {
    ...run, scope: scope(run.scope), trigger: renameName(rename, run.trigger), pending: run.pending.map((record) => renameCompensable(rename, record)),
    running: run.running.map(([context, record]) => [scope(context), renameCompensable(rename, record)] as const),
    leave: run.leave === null ? null : id(run.leave), resume: run.resume === null ? null : renameResume(rename, run.resume),
  }), null);
  const renamedParked = parkedList(slots.parked).map((waiting) => ({ ...waiting, occurrence: id(waiting.occurrence), scope: scope(waiting.scope) }));
  return {
    // Renamed arrivals are inserted afresh under their renamed keys, as Lean's fold into an empty map inserts them.
    parked: parkedMapOf(renamedParked),
    // The parking order index moves only at the arrivals the closure issued, which `renameState` reads off the issue table
    // (`renameParkedIndex`).
    parkedIndex: slots.parkedIndex,
    // Keyed by unit keys, so empty at the commit (`orderJournal`), as `renameState` says of every such family.
    parkedBy: slots.parkedBy,
    // Renamed held occurrences are inserted afresh under their renamed keys, as Lean's fold into an empty map inserts them.
    held: heldList(slots.held).reduce<HeldMap>((renamed, held) =>
      insertHeld(renamed, { ...held, occurrence: id(held.occurrence), scope: scope(held.scope) }), null),
    // Renamed runs are inserted afresh under their renamed body occurrences, as Lean's fold into an empty map inserts them.
    multiInstances: multiInstanceList(slots.multiInstances).reduce<MultiInstanceMap>((renamed, run) => insertRun(renamed, {
      ...run, scope: scope(run.scope), occurrence: id(run.occurrence), iterations: orderedMapValues(run.iterations, (iteration) => renameIteration(rename, iteration)),
      active: orderedEntries(run.active).reduce<ActiveIndex>((renamed, [key, items]) => activeMerge(renamed, scope(key), items), null),
    }), null),
    // Every key and context may be renamed: the index is built afresh, as the renaming walks every run anyway.
    compensation: {
      retained: slots.compensation.retained.map((record) => renameCompensable(rename, record)), runs, holders: holdersOf(runs),
      resumes: resumesOf(runs), triggers: runTriggersOf(runs),
    },
    instances: slots.instances.map((data) => ({ ...data, root: scope(data.root) })),
  };
}

function renameCause(rename: Rename, cause: Cause): Cause {
  switch (cause.tag) {
    case CauseTag.Idle:
      return { ...cause, scope: renameScope(rename, cause.scope) };
    case CauseTag.Input:
    case CauseTag.Signal:
    case CauseTag.Arrive:
      return cause;
  }
  return assertNever(cause);
}

function renameTransition(rename: Rename, transition: Transition): Transition {
  return {
    ...transition, cause: renameCause(rename, transition.cause), owner: renameScope(rename, transition.owner),
    started: transition.started.map((fact) => ({ ...fact, owner: renameScope(rename, fact.owner), occurrence: renameKey(rename, fact.occurrence) })),
    ended: transition.ended.map(([key, terminal]) => [renameKey(rename, key), terminal] as const),
    ready: transition.ready.map((key) => renameKey(rename, key)),
  };
}

/**
 * Lean's `busyScopes`, one entry per thing that keeps a scope occurrence busy: a queued token, an open item that keeps it
 * alive, a begun occurrence, a child scope occurrence or a feature slot entry, which `busyCount` counts. The queued
 * signals that keep a scope occurrence busy are `idleIndexed`'s in `step.ts`, which alone builds a signal's work (DC5).
 */
export function busyEntries(state: State): ScopeOccurrenceId[] {
  return [
    ...allTokens(state).map((token) => token.scope),
    ...itemList(state.openItems).flatMap(openItemBusy),
    ...occurrenceList(state.occurrences).flatMap(occurrenceBusy),
    ...scopeList(state.scopes).flatMap((candidate) => scopeOccurrenceParent(candidate) ?? []),
    ...featureSlotsKeptAlive(state.slots),
  ];
}

/**
 * Lean's `reachEntries`, one entry per position `reachIn` counts: flow tokens, non-passive open items, child scope
 * occurrences with an element, parked arrivals and held occurrences; the compensation runs' resumes are
 * `Compensations.resumes`'.
 */
export function reachEntries(state: State): ReachEntry[] {
  return [
    ...allTokens(state).flatMap(tokenReach), ...itemList(state.openItems).flatMap(openItemReach), ...scopeList(state.scopes).flatMap(scopeReach),
    ...parkedList(state.slots.parked).flatMap(parkedReach), ...heldList(state.slots.held).flatMap(heldReach),
  ];
}

/**
 * The busy, reach, called-instance and idle indexes of `state` counted afresh from `busyEntries`, `reachEntries` and the
 * scope occurrences, Lean's `busyMark ∅ busyScopes`, `reachMark ∅ reachEntries`,
 * `countMark ∅ (scopes.filterMap (·.calledInstance))` and `idleSeed` of the scope occurrences under the recounted busy
 * index: what `renameState` writes, and what the host restores a decoded state's indexes to, since the wire carries no
 * derived index.
 */
export function recountBusy(state: State): State {
  const busyCount = busyMark(null, busyEntries(state));
  const scopes = scopeList(state.scopes);
  return {
    ...state, busyCount, reachIn: reachMark(null, reachEntries(state)),
    calledIn: countMark(null, calledNames(scopes), compareInstanceName), idleSeed: idleSeedOf(busyCount, scopes.map((entry) => entry.id)),
  };
}

/**
 * Every derived index of `state` rebuilt from the content it summarizes: the busy and reach indexes recounted
 * (`recountBusy`), the owner, attachment and element indexes built afresh (`ownersOf`, `itemsOf`) and the running-context,
 * resume and trigger indexes built afresh (`holdersOf`, `resumesOf`, `runTriggersOf`), as `renameState` rebuilds them, and
 * the parking order index built afresh (`parkedIndexOf`), which `renameState` renames at the closure's arrivals instead.
 * What the host restores a decoded state to, since the wire carries no derived index. The wire carries no commit's
 * renamed arrivals either, so the offer seed holds every parked arrival's scope occurrence, which offers every join slot.
 */
export function restoreIndexes(state: State): State {
  const compensation = state.slots.compensation;
  return recountBusy({
    ...state, offerSeed: parkedList(state.slots.parked).reduceRight<ReportList>((rest, waiting) => ({ scope: waiting.scope, rest }), null), owners: ownersOf(state.scopes), attached: itemsOf((item) => item.attachedTo, state.openItems, compareOccurrenceId),
    elements: itemsOf(itemByElement, state.openItems, compareStrings),
    slots: {
      ...state.slots,
      parkedIndex: parkedIndexOf(parkedList(state.slots.parked), (issue) => positionUnit(state.issued, issue)),
      compensation: {
        ...compensation, holders: holdersOf(compensation.runs), resumes: resumesOf(compensation.runs), triggers: runTriggersOf(compensation.runs),
      },
    },
  });
}

/**
 * Lean's `renameState`: `rename` applied to every identity a committed state holds: its scope occurrences (their called
 * instances' names), occurrences (their activations, their continuations through `continuation`, which `step/commit.ts`
 * supplies, since only the step matches on `Continuation`), variable sets, open items, slots, journal, intents and
 * failure. The counters are keyed by committed keys already (`advanceCounters` inserts renamed ones), and the families
 * keyed by unit keys are empty (`orderJournal`) but the idle reports' seed unit, which it rescans (`recountBusy`).
 */
export function renameState(
  rename: Rename, position: Rename, continuation: (continuation: Continuation) => Continuation, state: State,
): State {
  const scope = (key: ScopeOccurrenceId): ScopeOccurrenceId => renameScope(rename, key);
  const id = (key: OccurrenceId): OccurrenceId => renameId(rename, key);
  // The busy, owner, attachment and element indexes are keyed by identities `rename` may rename: recounted and rebuilt,
  // in one pass over the renamed state, as the renaming itself walks every entry.
  const renamed = recountBusy({
    ...state,
    // Renamed scope occurrences are inserted afresh under their renamed keys, as Lean's fold into an empty map inserts them.
    scopes: scopeList(state.scopes).reduce<ScopeMap>((renamed, entry) => insertScope(renamed, {
      ...entry, id: scope(entry.id), position: rename(entry.position), occurrence: entry.occurrence === null ? null : id(entry.occurrence),
      calledInstance: entry.calledInstance === null ? null : renameInstanceName(entry.calledInstance, rename),
    }), null),
    // Renamed occurrences are inserted afresh under their renamed keys, as Lean's fold into an empty map inserts them.
    occurrences: occurrenceList(state.occurrences).reduce<OccurrenceMap>((renamed, occurrence) => insertOccurrence(renamed, {
      ...occurrence, id: id(occurrence.id), scope: scope(occurrence.scope), position: position(occurrence.position),
      continuation: continuation(occurrence.continuation), activation: rename(occurrence.activation),
    }), null),
    // Renamed keys are inserted afresh, in the renamed key order, as Lean's fold into an empty map inserts them.
    variables: orderedEntries(state.variables).reduce<State["variables"]>((renamed, [key, entries]) =>
      orderedInsert(renamed, scope(key), entries, compareScopeOccurrenceId), null),
    // Renamed keys are inserted afresh, in the renamed key order, as Lean's fold into an empty map inserts them.
    openItems: itemList(state.openItems).reduce<OpenItems>((renamed, item) => insertItem(renamed, {
      ...item, id: renameItemKey(rename, item.id), position: rename(item.position), scope: scope(item.scope),
      attachedTo: item.attachedTo === null ? null : id(item.attachedTo),
    }), null),
    slots: {
      ...renameSlots(rename, state.issued, state.slots),
      // With no arrival parked there is nothing to move, and the issue table is not walked.
      parkedIndex: state.slots.parked === null ? state.slots.parkedIndex
        : renameParkedIndex(rename, state.issued, state.slots.parked, state.slots.parkedIndex, touchedArrivals(state.slots.parked, state.issued)),
    },
    offerSeed: renameSeed(state.offerSeed, scope),
    journal: state.journal.map((transition) => renameTransition(rename, transition)),
    intents: state.intents.map((intent) => ({ ...intent, origin: renameName(rename, intent.origin) })),
    failure: state.failure === null ? null : renameFailure(rename, state.failure),
  });
  return {
    ...renamed, owners: ownersOf(renamed.scopes), attached: itemsOf((item) => item.attachedTo, renamed.openItems, compareOccurrenceId),
    elements: itemsOf(itemByElement, renamed.openItems, compareStrings),
  };
}
