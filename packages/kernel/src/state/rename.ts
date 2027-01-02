/**
 * The renaming at commit (DC12), transcribed from `Kernel/State/Rename.lean`: an issue renaming applied to every identity
 * a committed state holds, scope occurrence keys, occurrence keys and item keys, wherever the state holds them. Part of
 * the State layer, above `state.ts`, since it writes the state's families (guard 17); `step/commit.ts` chooses the
 * renaming and renames continuations.
 */
import {
  activeMerge, type ActiveIndex, CauseTag, childScope, compareItemKey, type Cause, type Compensable, type Continuation, type FeatureSlots, freshIssue, holdersOf, putRun,
  type Held, type HeldEntry, type HeldMap, insertHeld, insertRun, insertOccurrence, insertScope, insertItem, type OccurrenceMap, type ScopeMap,
  type OpenItems, type MultiInstanceMap, multiInstanceList, orderedMapValues, parkedMapOf, type Issue, type ItemKey, ItemRole, type Iteration, IterationTag, type MultiInstanceRun, type FlowSource, type Occurrence, type OccurrenceId,
  occurrenceId, occurrenceIdParts, mapDecisions, mapDropped, mapOpened, mapWriteFact, type OccurrenceKey, type OccurrenceName, type OpenItem, openItemAttachedTo, siteMapHost, type OrderedMap, type Parked, renameInstanceName,
  type InstanceFailure, type Resume, ResumeTag, type RunEnd, RunEndTag, type ScopeOccurrence, type ScopeOccurrenceId, scopeHead, type State, type Transition,
  busyMark, busyUnmark, reachMark, reachUnmark, compareOccurrenceId, compareScopeOccurrenceId, parkedList, orderedEntries, orderedHas,
  orderedInsert, occurrenceList, heldList, type ReportList, type RunMap, runList, type ParkedMap, type UnitKey, orderedGet, orderedErase, orderedSize,
  scopeList, itemList, allTokens, featureSlotsKeptAlive, heldReach, resumesOf, occurrenceBusy, openItemBusy, openItemReach,
  parkedReach, type ReachEntry, scopeOccurrenceParent, scopeReach, tokenReach, compareInstanceName, runTriggersOf,
  type CompensableChild, type InstanceData, type Records, compareIssue, type CompensationRun, type Compensations, compareRunKey, compensationsMoveRuns, retainedOf, retainedReindex, compareOccurrenceKey, keyOf, refsOf,
} from "../state.js";
import { assertNever, compareStrings } from "../il/types.js";
import { calledNames, countMark, countUnmark, idleSeedOf, itemByElement, itemsDrop, itemsOf, itemsPut, ownersDrop, ownersOf, ownersPut } from "./busy.js";
import { compareParkedPlace, type ParkedIndex, parkedIndexOf, placeOfArrival } from "./parked-order.js";
import { ClaimSlotTag, positionUnit, scopeFresh, type IssueTable } from "./issue.js";
import { foundEntries, moveFound, touchedFound } from "./touched.js";

/** An issue renaming that fixes every committed issue. */
export type Rename = (issue: Issue) => Issue;

/** Renamed keys are inserted afresh, in the renamed key order, as Lean's fold into an empty map inserts them. */
function renameInterrupted(rename: Rename, interrupted: State["interrupted"]): State["interrupted"] {
  return orderedEntries(interrupted).reduce<State["interrupted"]>((renamed, [scope, mark]) =>
    orderedInsert(renamed, renameScope(rename, scope), mark, compareScopeOccurrenceId), null);
}

/** The occurrences whose end listeners raised, renamed as `renameInterrupted` renames its keys. */
function renameEndRaised(rename: Rename, marks: State["endRaised"]): State["endRaised"] {
  return orderedEntries(marks).reduce<State["endRaised"]>((renamed, [id, mark]) =>
    orderedInsert(renamed, renameId(rename, id), mark, compareOccurrenceId), null);
}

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

/**
 * Lean's `renameRecords`: records keyed by their completion positions, each key and record renamed: a fresh position
 * takes the committed number the commit gave it, and renamed positions stay distinct, so no two records meet under one key.
 */
function renameRecords<V, W>(rename: Rename, records: Records<V>, change: (value: V) => W): Records<W> {
  return orderedEntries(records).reduce<Records<W>>(
    (renamed, [completion, value]) => orderedInsert(renamed, rename(completion), change(value), compareIssue), null);
}

function renameChild(rename: Rename, child: CompensableChild): CompensableChild {
  return { ...child, occurrence: renameKey(rename, child.occurrence), completion: rename(child.completion), group: child.group.map(rename) };
}

function renameCompensable(rename: Rename, record: Compensable): Compensable {
  return { ...record, scope: renameScope(rename, record.scope), occurrence: renameKey(rename, record.occurrence),
    completion: rename(record.completion), children: renameRecords(rename, record.children, (child) => renameChild(rename, child)) };
}

function renameResume(rename: Rename, resume: Resume): Resume {
  switch (resume.tag) {
    case ResumeTag.Complete:
      return { ...resume, occurrence: renameId(rename, resume.occurrence) };
    case ResumeTag.Occur:
      return { ...resume, scope: renameScope(rename, resume.scope) };
    case ResumeTag.Raise:
      return { ...resume, decided: { ...resume.decided, scope: renameScope(rename, resume.decided.scope) } };
  }
  return assertNever(resume);
}

/** Lean's `renameRunEnd`: the resume a run's end holds, if any, renamed. */
function renameRunEnd(rename: Rename, onEnd: RunEnd): RunEnd {
  switch (onEnd.tag) {
    case RunEndTag.Resume:
      return { ...onEnd, waiting: onEnd.waiting === null ? null : renameResume(rename, onEnd.waiting) };
    case RunEndTag.Group:
      return onEnd;
  }
  return assertNever(onEnd);
}

function renameIteration(rename: Rename, iteration: Iteration): Iteration {
  switch (iteration.tag) {
    case IterationTag.Active:
      return { ...iteration, scope: renameScope(rename, iteration.scope) };
    case IterationTag.Waiting:
    case IterationTag.Completed:
    case IterationTag.Terminated:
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

/** Lean's `renameRun`: a compensation run renamed by `rename`. */
function renameRun(rename: Rename, run: CompensationRun): CompensationRun {
  return {
    ...run, scope: renameScope(rename, run.scope), trigger: renameName(rename, run.trigger), pending: renameRecords(rename, run.pending, (record) => renameCompensable(rename, record)),
    running: orderedEntries(run.running).reduce<OrderedMap<ScopeOccurrenceId, Compensable>>((renamed, [context, record]) =>
      orderedInsert(renamed, renameScope(rename, context), renameCompensable(rename, record), compareScopeOccurrenceId), null),
    leave: run.leave === null ? null : renameId(rename, run.leave), onEnd: renameRunEnd(rename, run.onEnd),
    joins: renameRecords(rename, run.joins, (ordinal) => ordinal), readied: renameRecords(rename, run.readied, (mark) => mark),
  };
}

/**
 * Lean's `renameSlots`' compensation slot: only the runs and records the closure wrote (`touchedRunsOf`,
 * `Compensations.touchedRetained`) may hold an identity it issued, so only they move, the runs through the slot's
 * primitives, which shift the indexes at them alone, the records under their renamed keys; the marks emptied.
 */
function renameCompensations(rename: Rename, compensation: Compensations): Compensations {
  const marks = compensation.touchedRuns;
  const found = touchedFound((key) => orderedHas(marks, key, compareRunKey), orderedSize(marks),
    () => orderedEntries(marks).map(([key]) => key), compensation.runs, compareRunKey).map(([, run]) => run);
  const retained = renameRetained(rename, compensation);
  const moved = touchedRetainedOf(compensation);
  return {
    ...compensationsMoveRuns(found, found.map((run) => renameRun(rename, run)), compensation),
    retained,
    retainedIn: retainedReindex(compensation.retainedIn, compensation.retained, retained,
      [...moved.map(([completion]) => completion), ...moved.map(([completion]) => rename(completion))]),
    touchedRuns: null, touchedRetained: null,
  };
}

/**
 * Lean's `touchedRetainedOf`: the retained records a commit may move, from the smaller of the records and the closure's
 * marks: those it wrote (`Compensations.touchedRetained`).
 */
function touchedRetainedOf(compensation: Compensations): (readonly [Issue, Compensable])[] {
  const marks = compensation.touchedRetained;
  return touchedFound((completion) => orderedHas(marks, completion, compareIssue), orderedSize(marks),
    () => orderedEntries(marks).map(([completion]) => completion), compensation.retained, compareIssue);
}

/**
 * Lean's `renameRetained`: the retained records with the ones the closure wrote (`Compensations.touchedRetained`),
 * found from the smaller of the records and the marks (`touchedRetainedOf`), renamed under their renamed completions;
 * every other record keeps its committed key.
 */
function renameRetained(rename: Rename, compensation: Compensations): Records<Compensable> {
  const found = touchedRetainedOf(compensation);
  return moveFound(found, found.map(([completion, record]) => [rename(completion), renameCompensable(rename, record)] as const),
    compensation.retained, compareIssue);
}

/**
 * Lean's `renameInstances`: the called instances renamed at the scope occurrences `scopes` the closure issued
 * (`touchedScopes`), found from the smaller of the instances and `scopes` (`touchedFound`). A called instance's root is the
 * scope occurrence its Call entered (`enterCalled`), so only a root the closure issued holds a fresh issue, and the commit
 * never passes over the instances, whose count no index bounds.
 */
function renameInstances(
  rename: Rename, scopes: readonly ScopeOccurrenceId[], instances: OrderedMap<ScopeOccurrenceId, InstanceData>,
): OrderedMap<ScopeOccurrenceId, InstanceData> {
  const found = touchedFound(scopeFresh, scopes.length, () => scopes, instances, compareScopeOccurrenceId);
  return moveFound(found, found.map(([root, data]) => [renameScope(rename, root), data] as const), instances, compareScopeOccurrenceId);
}

/**
 * Lean's `renameSlots`: every slot family renamed, each walked but the compensation slot's unmarked part and the called
 * instances; the marks emptied.
 */
function renameSlots(rename: Rename, slots: FeatureSlots): FeatureSlots {
  const scope = (key: ScopeOccurrenceId): ScopeOccurrenceId => renameScope(rename, key);
  const id = (key: OccurrenceId): OccurrenceId => renameId(rename, key);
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
    compensation: renameCompensations(rename, slots.compensation),
    // Renamed at the scope occurrences the closure issued, which `renameState` reads off the issue table (`renameInstances`).
    instances: slots.instances,
    touchedBodies: null,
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
    started: transition.started.map((fact) => ({
      ...fact, parent: fact.parent === null ? null : renameKey(rename, fact.parent), occurrence: renameKey(rename, fact.occurrence),
    })),
    ended: transition.ended.map(([key, terminal]) => [renameKey(rename, key), terminal] as const),
    ready: transition.ready.map((key) => renameKey(rename, key)),
    activated: transition.activated.map((key) => renameKey(rename, key)),
    ...(transition.instances === undefined ? {} : {
      instances: transition.instances.map((fact) => ({
        ...fact, processInstanceId: renameInstanceName(fact.processInstanceId, rename),
        caller: fact.caller === null ? null : renameKey(rename, fact.caller),
      })),
    }),
    ...(transition.writes === undefined ? {} : {
      writes: transition.writes.map((fact) => mapWriteFact(fact, (key) => renameKey(rename, key), (scope) => renameScope(rename, scope),
        (name) => renameInstanceName(name, rename))),
    }),
    ...mapDropped(transition, (key) => renameKey(rename, key)),
    ...mapOpened(transition, (key) => renameKey(rename, key)),
    ...mapDecisions(transition, (key) => renameKey(rename, key)),
  };
}

/**
 * Lean's `busyScopes`, one entry per thing that keeps a scope occurrence busy: a queued token, an open item that keeps it
 * alive, a begun occurrence, a child scope occurrence or a feature slot entry, which `busyCount` counts. Queued signals
 * keep no scope occurrence busy: an idle check is enabled only once none is queued (`enabledUnits`, DC5).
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
    calledIn: countMark(null, calledNames(scopes), compareInstanceName), idleSeed: idleSeedOf(busyCount, scopes.filter((entry) => !entry.frame).map((entry) => entry.id)),
  };
}

/**
 * Every derived index of `state` rebuilt from the content it summarizes: the busy and reach indexes recounted
 * (`recountBusy`), the owner, attachment and element indexes built afresh (`ownersOf`, `itemsOf`), as the bulk rename
 * (`renameState`) rebuilds them, the running-context, resume and trigger indexes built afresh (`holdersOf`, `resumesOf`,
 * `runTriggersOf`), which `renameState` moves at the runs it renames instead (`compensationsMoveRuns`), the retained-record
 * index built afresh (`retainedOf`), which `renameState` moves at the records it renames instead, and the parking
 * order index built afresh (`parkedIndexOf`), which `renameState` renames at the closure's arrivals instead.
 * What the host restores a decoded state to, since the wire carries no derived index. The wire carries no commit's
 * renamed arrivals either, so the offer seed holds every parked arrival's scope occurrence, which offers every join slot.
 */
export function restoreIndexes(state: State): State {
  const compensation = state.slots.compensation;
  return recountBusy({
    ...state, refs: refsOf(state), offerSeed: parkedList(state.slots.parked).reduceRight<ReportList>((rest, waiting) => ({ scope: waiting.scope, rest }), null), owners: ownersOf(state.scopes), attached: itemsOf(openItemAttachedTo, state.openItems, compareOccurrenceId),
    elements: itemsOf(itemByElement, state.openItems, compareStrings),
    slots: {
      ...state.slots,
      parkedIndex: parkedIndexOf(parkedList(state.slots.parked), (issue) => positionUnit(state.issued, issue)),
      compensation: {
        ...compensation, holders: holdersOf(compensation.runs), resumes: resumesOf(compensation.runs), triggers: runTriggersOf(compensation.runs),
        retainedIn: retainedOf(compensation.retained),
      },
    },
  });
}

/** Lean's `touchedScopes`: the scope occurrence keys of the fresh scope issues of `issued`, the only ones the renaming moves. */
function touchedScopes(issued: IssueTable): ScopeOccurrenceId[] {
  return orderedEntries(issued).flatMap(([issue, entry]) =>
    freshIssue(issue) !== null && entry.slot.tag === ClaimSlotTag.Scope ? [childScope(entry.slot.slot.parent, entry.slot.slot.element, issue)] : []);
}

/** Lean's `touchedItems`: the item keys of the fresh item issues of `issued`, one per role, the only ones the renaming moves. */
function touchedItems(issued: IssueTable): ItemKey[] {
  return orderedEntries(issued).flatMap(([issue, entry]) => freshIssue(issue) !== null && entry.slot.tag === ClaimSlotTag.Item
    ? [{ occurrence: entry.slot.occurrence, role: ItemRole.Wait, ordinal: issue }, { occurrence: entry.slot.occurrence, role: ItemRole.Subscription, ordinal: issue }]
    : []);
}

/** Lean's `IssueCounts`: how many fresh scope occurrence, occurrence and item issues an issue table holds. */
interface IssueCounts {
  readonly scopes: number;
  readonly occurrences: number;
  readonly items: number;
}

/** Lean's `issueCounts`: the fresh issues of `issued` counted per claim, in one walk that builds no key. */
function issueCounts(issued: IssueTable): IssueCounts {
  let scopes = 0, occurrences = 0, items = 0;
  for (const [issue, entry] of orderedEntries(issued)) {
    if (freshIssue(issue) === null) continue;
    if (entry.slot.tag === ClaimSlotTag.Scope) scopes += 1;
    else if (entry.slot.tag === ClaimSlotTag.Occurrence) occurrences += 1;
    else if (entry.slot.tag === ClaimSlotTag.Item) items += 1;
  }
  return { scopes, occurrences, items };
}

/** Whether an occurrence key's own ordinal is fresh, which the issue table's fresh occurrence keys list (`freshOccurrences`). */
function ordinalFresh(id: OccurrenceId): boolean {
  return freshIssue(occurrenceIdParts(id).ordinal) !== null;
}

/** Lean's `TouchedEntries`: the entries of the families the indexes count, as the commit finds them under its touched keys. */
interface TouchedEntries {
  readonly scopes: readonly ScopeOccurrence[];
  readonly occurrences: readonly Occurrence[];
  readonly items: readonly OpenItem[];
  readonly parked: readonly Parked[];
  readonly held: readonly Held[];
}

/** Lean's `TouchedEntries.touchedBusy`. */
function touchedBusy(entries: TouchedEntries): ScopeOccurrenceId[] {
  return [
    ...entries.items.flatMap(openItemBusy), ...entries.occurrences.flatMap(occurrenceBusy),
    ...entries.scopes.flatMap((entry) => scopeOccurrenceParent(entry) ?? []), ...entries.parked.map((waiting) => waiting.scope),
    ...entries.held.map((held) => held.scope),
  ];
}

/** Lean's `TouchedEntries.touchedReach`. */
function touchedReach(entries: TouchedEntries): ReachEntry[] {
  return [
    ...entries.items.flatMap(openItemReach), ...entries.scopes.flatMap(scopeReach), ...entries.parked.flatMap(parkedReach),
    ...entries.held.flatMap(heldReach),
  ];
}

/** Lean's `renameScopeOccurrence`. */
function renameScopeOccurrence(rename: Rename, entry: ScopeOccurrence): ScopeOccurrence {
  return {
    ...entry, id: renameScope(rename, entry.id), position: rename(entry.position), occurrence: entry.occurrence === null ? null : renameId(rename, entry.occurrence),
    calledInstance: entry.calledInstance === null ? null : renameInstanceName(entry.calledInstance, rename),
  };
}

/** Lean's `renameOccurrence`. */
function renameOccurrence(rename: Rename, position: Rename, continuation: (continuation: Continuation) => Continuation, occurrence: Occurrence): Occurrence {
  return {
    ...occurrence, id: renameId(rename, occurrence.id), scope: renameScope(rename, occurrence.scope), position: position(occurrence.position),
    continuation: continuation(occurrence.continuation), activation: rename(occurrence.activation),
    released: renameFlowSource(rename, occurrence.released),
  };
}

/** An anchor's persisted source (`released`), its activation renamed, as Lean's `renameOccurrence` renames it. */
function renameFlowSource(rename: Rename, source: FlowSource | null): FlowSource | null {
  return source === null ? null : { ...source, activation: rename(source.activation) };
}

/** Lean's `renameOpenItem`. */
function renameOpenItem(rename: Rename, item: OpenItem): OpenItem {
  return {
    ...item, id: renameItemKey(rename, item.id), position: rename(item.position), scope: renameScope(rename, item.scope),
    site: siteMapHost(item.site, (host) => renameId(rename, host)),
  };
}

/** Lean's `renamedParked` and the held entry renamed: a parked arrival's scope occurrence is its key's. */
function renamedParked(rename: Rename, waiting: Parked): Parked {
  return { ...waiting, occurrence: renameId(rename, waiting.occurrence), scope: renameScope(rename, waiting.scope) };
}

function renamedHeld(rename: Rename, held: HeldEntry): HeldEntry {
  return { ...held, occurrence: renameId(rename, held.occurrence), scope: renameScope(rename, held.scope) };
}

/**
 * Lean's `renameIdled` on the seed unit's reports (`State.idleSeed`): the touched scope occurrences `scopes` it holds
 * renamed, every count kept by the renaming; every one held is erased before any is put back renamed.
 */
function renameIdleSeed(rename: Rename, scopes: readonly ScopeOccurrenceId[], seeded: State["idleSeed"]): State["idleSeed"] {
  if (seeded === null) return seeded;
  const held = scopes.filter((scope) => orderedHas(seeded, scope, compareScopeOccurrenceId));
  const kept = held.reduce<State["idleSeed"]>((set, scope) => orderedErase(set, scope, compareScopeOccurrenceId), seeded);
  return held.reduce<State["idleSeed"]>((set, scope) => orderedInsert(set, renameScope(rename, scope), true, compareScopeOccurrenceId), kept);
}

/** The instances' item order (`MultiInstanceRun.iterations`). */
function compareIndex(left: number, right: number): number {
  return left - right;
}

/**
 * Lean's `renameRecordAt`: a Multi-Instance run renamed at the scope occurrences `scopes`: its own scope occurrence and
 * each running instance whose scope occurrence moves, in its active index and its instances, found from the smaller of
 * the index and `scopes` (`touchedFound`).
 */
function renameRecordAt(rename: Rename, scopes: readonly ScopeOccurrenceId[], run: MultiInstanceRun): MultiInstanceRun {
  const moved = touchedFound(scopeFresh, scopes.length, () => scopes, run.active, compareScopeOccurrenceId);
  const iterations = moved.reduce((current, [, items]) => orderedEntries(items).reduce((inner, [item]) => {
    const iteration = orderedGet(inner, item, compareIndex);
    return iteration === undefined ? inner : orderedInsert(inner, item, renameIteration(rename, iteration), compareIndex);
  }, current), run.iterations);
  const erased = moved.reduce((active, [scope]) => orderedErase(active, scope, compareScopeOccurrenceId), run.active);
  return {
    ...run, scope: renameScope(rename, run.scope), iterations,
    active: moved.reduce((active, [scope, items]) => activeMerge(active, renameScope(rename, scope), items), erased),
  };
}

/**
 * Lean's `bulkRename`: whether the closure issued at least as many identities as the state holds entries in the families
 * the commit renames, so the commit renames every entry and recounts every index (`renameState`).
 */
function bulkRename(state: State): boolean {
  return orderedSize(state.scopes) + orderedSize(state.occurrences) + orderedSize(state.openItems) + orderedSize(state.slots.parked) +
    orderedSize(state.slots.held) <= orderedSize(state.issued);
}

/**
 * Lean's `renameState`: `rename` applied to every identity a committed state holds: its scope occurrences (their called
 * instances' names), occurrences (their activations, their continuations through `continuation`, which `step/commit.ts`
 * supplies, since only the step matches on `Continuation`), variable sets, open items, slots, journal, intents and
 * failure, every family walked and every index recounted (Lean's `recountIndexes`): the commit's renaming where the
 * closure issued at least as much as the state holds (`bulkRename`). The counters are keyed by committed keys already
 * (`advanceCounters` inserts renamed ones), and the families keyed by unit keys are empty (`orderJournal`) but the idle
 * reports' seed unit, which it rescans (`recountBusy`).
 */
function renameState(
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
      released: renameFlowSource(rename, occurrence.released),
    }), null),
    // Renamed keys are inserted afresh, in the renamed key order, as Lean's fold into an empty map inserts them.
    variables: orderedEntries(state.variables).reduce<State["variables"]>((renamed, [key, entries]) =>
      orderedInsert(renamed, scope(key), entries, compareScopeOccurrenceId), null),
    interrupted: renameInterrupted(rename, state.interrupted),
    endRaised: renameEndRaised(rename, state.endRaised),
    // Renamed keys are inserted afresh, in the renamed key order, as Lean's fold into an empty map inserts them.
    openItems: itemList(state.openItems).reduce<OpenItems>((renamed, item) => insertItem(renamed, {
      ...item, id: renameItemKey(rename, item.id), position: rename(item.position), scope: scope(item.scope),
      site: siteMapHost(item.site, id),
    }), null),
    slots: {
      ...renameSlots(rename, state.slots),
      // With no arrival parked there is nothing to move, and the issue table is not walked.
      parkedIndex: state.slots.parked === null ? state.slots.parkedIndex
        : renameParkedIndex(rename, state.issued, state.slots.parked, state.slots.parkedIndex, touchedArrivals(state.slots.parked, state.issued)),
      instances: renameInstances(rename, touchedScopes(state.issued), state.slots.instances),
    },
    offerSeed: renameSeed(state.offerSeed, scope),
    journal: state.journal.map((transition) => renameTransition(rename, transition)),
    intents: state.intents.map((intent) => ({ ...intent, origin: renameName(rename, intent.origin) })),
    failure: state.failure === null ? null : renameFailure(rename, state.failure),
    handledError: state.handledError === null ? null : renameFailure(rename, state.handledError),
  });
  return {
    ...renamed, refs: refsOf(renamed), owners: ownersOf(renamed.scopes), attached: itemsOf(openItemAttachedTo, renamed.openItems, compareOccurrenceId),
    elements: itemsOf(itemByElement, renamed.openItems, compareStrings),
  };
}

/**
 * Lean's `touchedBodiesOf`: the Multi-Instance runs the commit may move, from the smaller of the runs and the closure's
 * issued occurrences (`occurrences`, how many) and marks: those the closure wrote (`FeatureSlots.touchedBodies`) or issued.
 */
function touchedBodiesOf(issued: IssueTable, occurrences: number, slots: FeatureSlots): (readonly [OccurrenceId, MultiInstanceRun])[] {
  const marks = slots.touchedBodies;
  return touchedFound((body) => ordinalFresh(body) || orderedHas(marks, body, compareOccurrenceId), occurrences + orderedSize(marks),
    () => [...orderedEntries(marks).map(([body]) => body), ...freshOccurrences(issued).filter((body) => !orderedHas(marks, body, compareOccurrenceId))],
    slots.multiInstances, compareOccurrenceId);
}

/**
 * Lean's `renameTouched`: `rename` applied to every identity a committed state holds, whole when the closure issued at
 * least as much as the state holds (`bulkRename`), else at the entries the closure touched (`touchedFoundOf`): each
 * family moved there (`moveFound`) and every index shifted there, so an issuing commit pays for the fewer of the
 * closure's issues and the state's entries. The one exception is `State.interrupted`, rebuilt whole at one step for each
 * standing mark: the set is empty unless an interrupting Event Sub-Process runs. The compensation records and runs the closure wrote move
 * (`renameCompensations`), and the called instances rooted in the scope occurrences it issued (`renameInstances`). The counters are keyed by committed keys already (`advanceCounters` inserts renamed ones),
 * and the families keyed by unit keys are empty (`orderJournal`) but the idle reports' seed unit (`State.idleSeed`).
 */
export function renameTouched(
  rename: Rename, position: Rename, continuation: (continuation: Continuation) => Continuation, state: State,
): State {
  if (bulkRename(state)) return renameState(rename, position, continuation, state);
  const issued = state.issued;
  const counts = issueCounts(issued);
  const slots = state.slots;
  const scopes = touchedFound(scopeFresh, counts.scopes, () => touchedScopes(issued), state.scopes, compareScopeOccurrenceId);
  const occurrences = touchedFound(ordinalFresh, counts.occurrences, () => freshOccurrences(issued), state.occurrences, compareOccurrenceId);
  const items = touchedFound((key: ItemKey) => freshIssue(key.ordinal) !== null, 2 * counts.items, () => touchedItems(issued), state.openItems,
    compareItemKey);
  const arrivals = slots.parked === null ? [] : touchedArrivals(slots.parked, issued);
  const parked = foundEntries(arrivals, slots.parked, compareOccurrenceId);
  const held = touchedFound(ordinalFresh, counts.occurrences, () => freshOccurrences(issued), slots.held, compareOccurrenceId);
  const movedScopes = scopes.map(([, entry]) => {
    const moved = renameScopeOccurrence(rename, entry);
    return [moved.id, moved] as const;
  });
  const movedOccurrences = occurrences.map(([, occurrence]) => {
    const moved = renameOccurrence(rename, position, continuation, occurrence);
    return [moved.id, moved] as const;
  });
  const movedItems = items.map(([, item]) => {
    const moved = renameOpenItem(rename, item);
    return [moved.id, moved] as const;
  });
  const movedParked = parked.map(([, waiting]) => {
    const moved = renamedParked(rename, waiting);
    return [moved.occurrence, moved] as const;
  });
  const movedHeld = held.map(([, entry]) => {
    const moved = renamedHeld(rename, entry);
    return [moved.occurrence, moved] as const;
  });
  const old: TouchedEntries = {
    scopes: scopes.map(([, entry]) => entry), occurrences: occurrences.map(([, entry]) => entry), items: items.map(([, entry]) => entry),
    parked: parked.map(([, entry]) => entry), held: held.map(([, entry]) => entry),
  };
  const renamed: TouchedEntries = {
    scopes: movedScopes.map(([, entry]) => entry), occurrences: movedOccurrences.map(([, entry]) => entry),
    items: movedItems.map(([, entry]) => entry), parked: movedParked.map(([, entry]) => entry), held: movedHeld.map(([, entry]) => entry),
  };
  const variables = touchedFound(scopeFresh, counts.scopes, () => touchedScopes(issued), state.variables, compareScopeOccurrenceId);
  const bodies = touchedBodiesOf(issued, counts.occurrences, slots);
  const claims = bodies.length === 0 ? [] : touchedScopes(issued);
  const movedBodies = bodies.map(([, run]) => {
    const moved = { ...renameRecordAt(rename, claims, run), occurrence: renameId(rename, run.occurrence) };
    return [moved.occurrence, moved] as const;
  });
  const moved: State = {
    ...state,
    scopes: moveFound(scopes, movedScopes, state.scopes, compareScopeOccurrenceId),
    occurrences: moveFound(occurrences, movedOccurrences, state.occurrences, compareOccurrenceId),
    variables: moveFound(variables, variables.map(([key, entries]) => [renameScope(rename, key), entries] as const), state.variables,
      compareScopeOccurrenceId),
    interrupted: renameInterrupted(rename, state.interrupted),
    endRaised: renameEndRaised(rename, state.endRaised),
    openItems: moveFound(items, movedItems, state.openItems, compareItemKey),
    slots: {
      ...slots, compensation: renameCompensations(rename, slots.compensation),
      instances: renameInstances(rename, touchedScopes(issued), slots.instances),
      parked: moveFound(parked, movedParked, slots.parked, compareOccurrenceId),
      // With no arrival parked there is nothing to move, and the issue table is not walked.
      parkedIndex: slots.parked === null ? slots.parkedIndex : renameParkedIndex(rename, issued, slots.parked, slots.parkedIndex, arrivals),
      held: moveFound(held, movedHeld, slots.held, compareOccurrenceId),
      multiInstances: moveFound(bodies, movedBodies, slots.multiInstances, compareOccurrenceId),
      // the closure's marks, which only the renaming commit reads
      touchedBodies: null,
    },
    offerSeed: renameSeed(state.offerSeed, (key) => renameScope(rename, key)),
    journal: state.journal.map((transition) => renameTransition(rename, transition)),
    intents: state.intents.map((intent) => ({ ...intent, origin: renameName(rename, intent.origin) })),
    failure: state.failure === null ? null : renameFailure(rename, state.failure),
    handledError: state.handledError === null ? null : renameFailure(rename, state.handledError),
    busyCount: busyUnmark(busyMark(state.busyCount, touchedBusy(renamed)), touchedBusy(old)),
    reachIn: reachUnmark(reachMark(state.reachIn, touchedReach(renamed)), touchedReach(old)),
    calledIn: countUnmark(countMark(state.calledIn, calledNames(renamed.scopes), compareInstanceName), calledNames(old.scopes), compareInstanceName),
    owners: renamed.scopes.reduce((index, entry) => ownersPut(index, entry.id, entry.occurrence),
      old.scopes.reduce((index, entry) => ownersDrop(index, entry.id, entry.occurrence), state.owners)),
    attached: renamed.items.reduce((index, item) => itemsPut(index, item.id, openItemAttachedTo(item), compareOccurrenceId),
      old.items.reduce((index, item) => itemsDrop(index, item.id, openItemAttachedTo(item), compareOccurrenceId), state.attached)),
    elements: renamed.items.reduce((index, item) => itemsPut(index, item.id, itemByElement(item), compareStrings),
      old.items.reduce((index, item) => itemsDrop(index, item.id, itemByElement(item), compareStrings), state.elements)),
    idleSeed: renameIdleSeed(rename, old.scopes.map((entry) => entry.id), state.idleSeed),
  };
  // Each moved occurrence's key is read in the renamed state, whose scope occurrences name its process instance.
  return {
    ...moved,
    refs: renamed.occurrences.reduce((index, occurrence) => orderedInsert(index, keyOf(moved, occurrence), occurrence.id, compareOccurrenceKey),
      old.occurrences.reduce((index, occurrence) => orderedErase(index, keyOf(state, occurrence), compareOccurrenceKey), state.refs)),
  };
}
