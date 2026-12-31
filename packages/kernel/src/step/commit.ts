/**
 * How a micro-step's effects become the input's journal, transcribed from `Kernel/Step/Commit.lean`: `journalDraft`
 * turns the draft into one `Transition` of the closure, keyed by the unit that ran it, and `orderJournal` commits a
 * settled closure: its transitions and intents in run order, read from the run log (`runPosition`), every family keyed by
 * a unit key emptied, so no unit key outlives its closure (DC4), and every identity the closure issued renamed to its
 * committed ordinal (`compact`, DC12). `step.ts#conclude` applies the first once it has told the features what the
 * micro-step removed and wrote, since what they add to the draft (a dropped firing) is this micro-step's; only `step.ts`
 * calls those hooks (guard 17). The renaming itself writes the state, so it is `state/rename.ts`'s, which takes the
 * continuation renaming from here: `continuationRekey` is `step.ts`'s match on `Continuation`.
 */
import {
  assertNever, BranchSchedule, compareStrings, type ElementId, type Program,
  utf8ByteSize,
} from "../il/types.js";
import {
  committed, type Continuation, ContinuationTag, compareUnitKey, draftTransition, emptyDraft, type OccurrenceId,
  orderedEntries, orderedInsert, type OrderedMap, type Outcome, sameIssuerFields, sameUnitKey, seedUnit, semanticFailure,
  failed, FailureTag, type Issued, SemanticCause, type BroadcastIntent, type Cause,
  type InstanceName, type ActivationSlot, type ScopeOccurrenceId, type State, type Transition, type UnitKey, compareIssue, compareOccurrenceId,
  compareScopeSlot, type FreshIssue, freshIssue, type Issue, type ClaimSlot, ClaimSlotTag, compareClaimSlot,
  occurrenceFresh, scopeFresh, activationCount, instanceText, renameInstanceName,
  ActivationRole, activationRoleIsElement, iterationList, runningIn, lookupRun, compareScopeOccurrenceId, breadthUnitKey, busyUnmark, allTokens, orderedSize, orderedGetD,
  stands, reachUnmark, tokenReach, idleReportedScopes, idleSeedOf, orderedGet,
  occurrenceOf, compareOccurrenceKey,
  compareActivationSlot, compareInstanceName, sameInstanceName, type ReportList, unitRoot, UnitRootTag, root, parkedList,
  occurrenceIdScope, continuationBody, instanceFacts, compareItemKey, type Failure, failedWith, haltCode, itemByElement, itemsIn, type OpenItem, openKindView,
} from "../state.js";
import { type Ctx, type Hooks, offerCounted, subscribers, triggerModeledKeys } from "../hooks.js";
import { eraseRange } from "../state/range.js";
import { instanceCallDepth } from "../state/call-depth.js";
import { dropTransients } from "../state/variables.js";
import { renameId, type Rename, renameScope, renameTouched, touchedArrivals } from "../state/rename.js";
import { orderKey, runPositions, type RunLog } from "./order.js";

/** The draft as the transition of the unit `unit`, the draft and the write log emptied. */
export function journalDraft(unit: UnitKey, cause: Cause, element: ElementId | null, owner: ScopeOccurrenceId, state: State): State {
  return {
    ...state, transitions: orderedInsert(state.transitions, unit, draftTransition(state.draft, cause, element, owner), compareUnitKey), offerRounds: offerCounted(state, unit),
    draft: emptyDraft, writes: [],
  };
}

/** Lean's `byRun`: the entries of a unit-keyed family in run order, by position (`position`, the log's `runPositions`), then by key. */
function byRun<T>(position: (unit: UnitKey) => number, entries: OrderedMap<UnitKey, T>): T[] {
  return orderedEntries(entries).map(([unit, value]) => [position(unit), unit, value] as const)
    .sort((a, b) => a[0] - b[0] || compareUnitKey(a[1], b[1])).map(([, , value]) => value);
}

// Compaction at commit (DC12)

/** Lean's `Continuation.rekey`: a continuation with its identities renamed. */
function continuationRekey(
  occurrence: (id: OccurrenceId) => OccurrenceId, scope: (key: ScopeOccurrenceId) => ScopeOccurrenceId, continuation: Continuation,
): Continuation {
  switch (continuation.tag) {
    case ContinuationTag.Flow:
      return continuation;
    case ContinuationTag.MultiInstance:
      return { ...continuation, body: occurrence(continuation.body) };
    case ContinuationTag.Compensation:
      return { ...continuation, home: scope(continuation.home) };
  }
  return assertNever(continuation);
}

/** An issue's committed ordinal (`assign`) and, for an occurrence's issue, its committed order position (`positionsOf`). */
type Assigned = readonly [ordinal: number, position: number | null];

/**
 * Lean's `TreeMap Issue Nat` of `assign` and `positionsOf`, which the commit only inserts each fresh issue into once and
 * looks issues up in: held as each issuer's issues by index, under the issuer's run ordinal, so neither compares issues.
 * Two fresh issues are one key exactly when their indexes and issuers' texts are equal (`compareIssue`), and the map is
 * never read in key order. As an ordered map its issue comparisons were most of a long closure's commit
 * (`automatic-loop-tail-at-closure-bound`, 2026-11-25), and keyed by the issuers' texts, hashing each text was a third of
 * its numbering (2026-11-30). A run ordinal names one unit of the closure, and the closure's ordinals are dense from 0,
 * so the rows are an array indexed by ordinal, sized once; as a hash map its growth was again a third of the numbering
 * (2026-11-30). The row keeps its issuer's text, which a lookup checks, so an issue of the seed's issuer, which shares the
 * next unit's ordinal, never reads that unit's row.
 */
type Assignments = (AssignedRow | undefined)[];
type AssignedRow = { readonly run: number; readonly issuer: string; readonly entries: Assigned[] };

/** The entry `assign` gave the fresh issue `issue`, `undefined` for a committed issue or one it did not assign. */
function assignedTo(assigned: Assignments, issue: Issue): Assigned | undefined {
  const fresh = freshIssue(issue);
  if (fresh === null) return undefined;
  const row = assigned[fresh.run];
  return row !== undefined && row.issuer === fresh.issuer ? row.entries[fresh.index] : undefined;
}

/**
 * Lean's `renameBy` over `assign`'s ordinals or `positionsOf`'s positions, as `pick` reads them: an assigned fresh
 * issue's committed number, every other issue itself. One map holds both, so the commit inserts each issue once.
 */
function renameBy(assigned: Assignments, pick: (entry: Assigned) => number | null): Rename {
  return (issue) => {
    const entry = assignedTo(assigned, issue);
    return entry === undefined ? issue : pick(entry) ?? issue;
  };
}

/**
 * Lean's `slotBase`: a slot's first ordinal for the closure's issues, its counter in `state`, the closure's starting
 * state (`compact`), or 0 for a slot whose owner the closure issued, which has no counter yet.
 */
function slotBase(state: State, claim: ClaimSlot): number {
  switch (claim.tag) {
    case ClaimSlotTag.Scope:
      return scopeFresh(claim.slot.parent) ? 0 : orderedGetD(state.scopeOrdinals, claim.slot, compareScopeSlot, 0);
    case ClaimSlotTag.Occurrence:
      return scopeFresh(claim.slot.parent) ? 0 : orderedGetD(state.occurrenceOrdinals, claim.slot, compareScopeSlot, 0);
    case ClaimSlotTag.Item:
      return occurrenceFresh(claim.occurrence) ? 0 : orderedGetD(state.itemOrdinals, claim.occurrence, compareOccurrenceId, 0);
    case ClaimSlotTag.Position:
      return state.nextOrder;
    case ClaimSlotTag.Activation:
      return activationCount(state, claim.slot) + 1;
  }
  return assertNever(claim);
}

/** Lean's `issueRank` of a fresh issue of `unit`: under `declarationDepthFirst` its unit's run position, above every committed issue's 0; under `orderInvariant` 0, since that order reads no log. */
export function issueRank(schedule: BranchSchedule, log: RunLog, unit: UnitKey): number {
  return rankAt(schedule, () => orderKey(log, unit, 0)[0]);
}

/** `issueRank` of a unit whose run position `position` reads. */
function rankAt(schedule: BranchSchedule, position: () => number): number {
  switch (schedule) {
    case BranchSchedule.DeclarationDepthFirst:
      return position() + 1;
    case BranchSchedule.OrderInvariant:
      return 0;
  }
  return assertNever(schedule);
}

/** Lean's `tieOrder`: `issuerOrder` between two units of one `issueRank`, the unit keys under `declarationDepthFirst`, the breadth order under `orderInvariant`. */
function tieOrder(schedule: BranchSchedule): (a: UnitKey, b: UnitKey) => number {
  switch (schedule) {
    case BranchSchedule.DeclarationDepthFirst:
      return compareUnitKey;
    case BranchSchedule.OrderInvariant:
      return breadthUnitKey;
  }
  return assertNever(schedule);
}

/**
 * Lean's `issueOrder`: the closure's issues in the closure's position order under `schedule` (`issuerOrder`, DC13), by
 * their units, then by their index in the unit, from the issue table's key order by a stable sort. So the commit numbers
 * positions in the order the closure's bodies compared them, and under `orderInvariant` every slot's numbering is a
 * function of the end state (KD1).
 */
function issueOrder(
  schedule: BranchSchedule, position: (unit: UnitKey) => number, runs: number, entries: readonly (readonly [Issue, Issued])[],
): (readonly [Issue, ClaimSlot])[] {
  const tie = tieOrder(schedule);
  // The order is read once per unit, never per issue: the distinct units sort by run position (`issueRank`), then by
  // `tieOrder`, which compares only units of one rank, and each unit's issues follow at its place in the table's order,
  // which runs them by index, as Lean's stable sort keeps them. Searching the table or the run log, or comparing unit
  // keys, at every comparison of the issues made this sort most of a long closure's commit
  // (`automatic-loop-tail-at-closure-bound`, 2026-11-24 and 2026-11-25, as Lean's `issueOrder` records). Units that tie
  // in both share a place, their issues in the table's order. A committed issue ranks 0 and comes first, by its number
  // (`Issue.notAfter`); the table holds none. Each unit's issues gather in one pass, under their issuer's run ordinal
  // (`runs` bounds them), which names one unit of the closure once `compact` has refused the seed's issues: keyed by the
  // unit keys, hashing each new key was most of this pass (2026-11-30).
  const units = new Array<UnitIssues | undefined>(runs).fill(undefined);
  const committedClaims: (readonly [Issue, ClaimSlot])[] = [];
  entries.forEach(([issue, { slot, unit }], at) => {
    const fresh = freshIssue(issue);
    if (fresh === null) {
      committedClaims.push([issue, slot]);
      return;
    }
    const held = units[fresh.run];
    if (held === undefined) units[fresh.run] = { unit, issuer: fresh.issuer, rank: rankAt(schedule, () => position(unit)), claims: [[issue, slot, at]] };
    // `compact` refuses the seed's issues, the only ones whose ordinal another issuer shares, before it numbers any; this
    // first pass keyed by run ordinal fails rather than merge two units, and `assign`, which reads its order, relies on it.
    else if (held.issuer !== fresh.issuer) throw new Error("issuer-run-collision");
    else held.claims.push([issue, slot, at]);
  });
  const ordered = units.filter((held) => held !== undefined).sort((a, b) => a.rank - b.rank || tie(a.unit, b.unit));
  const claims: (readonly [Issue, ClaimSlot])[] = committedClaims.sort(([a], [b]) => (a as number) - (b as number));
  for (let at = 0; at < ordered.length;) {
    let end = at + 1;
    while (end < ordered.length && ordered[end]!.rank === ordered[at]!.rank && tie(ordered[at]!.unit, ordered[end]!.unit) === 0) end += 1;
    const place = end === at + 1 ? ordered[at]!.claims : ordered.slice(at, end).flatMap((held) => held.claims).sort((a, b) => a[2] - b[2]);
    for (const [issue, slot] of place) claims.push([issue, slot]);
    at = end;
  }
  return claims;
}

/** One unit's issues for `issueOrder`: its rank and its claims with their places in the table's order. */
type UnitIssues = {
  readonly unit: UnitKey; readonly issuer: FreshIssue["issuer"]; readonly rank: number; readonly claims: (readonly [Issue, ClaimSlot, number])[];
};

const positionSlot: ClaimSlot = { tag: ClaimSlotTag.Position };

/**
 * The entry of `assign`'s counters (Lean's `TreeMap ClaimSlot Nat`, kept as its entries in key order) under `slot`, added
 * at its place with the value `base` gives when there is none. The counters live only while `assign` runs, so it updates
 * the entry in place: copying the counters at every insert and searching them twice per issue compared slots for most of
 * a long closure's numbering (`automatic-loop-tail-at-closure-bound`, 2026-11-25).
 */
function counterEntry(next: [ClaimSlot, number][], slot: ClaimSlot, base: () => number): [ClaimSlot, number] {
  let [low, high] = [0, next.length];
  while (low < high) {
    const middle = (low + high) >> 1;
    if (compareClaimSlot(next[middle]![0], slot) < 0) low = middle + 1;
    else high = middle;
  }
  if (low < next.length && compareClaimSlot(next[low]![0], slot) === 0) return next[low]!;
  const entry: [ClaimSlot, number] = [slot, base()];
  next.splice(low, 0, entry);
  return entry;
}

/**
 * Lean's `instanceItem?`: the body and the active slot's index of the instance an activation numbers, else null. The
 * occurrence carrying the activation is found under its public key in the reference index (`refs`), one lookup.
 */
function instanceItem(state: State, issue: Issue, slot: ActivationSlot): readonly [OccurrenceId, number] | null {
  if (!activationRoleIsElement(slot.role)) return null;
  const id = orderedGet(state.refs, { processInstanceId: slot.processInstance, element: slot.element, activation: issue, role: ActivationRole.Element },
    compareOccurrenceKey);
  const occurrence = id === undefined ? null : occurrenceOf(state, id);
  if (occurrence === null) return null;
  const body = continuationBody(occurrence.continuation);
  if (body === null) return null;
  const run = lookupRun(state.slots.multiInstances, body);
  if (run === null) return null;
  const item = iterationList(run).findIndex((iteration) => runningIn(iteration) === occurrence.scope);
  return item < 0 ? null : [body, item] as const;
}

/**
 * Lean's `activationPlace` over every activation at once: each activation's place is its issue-order index, but under
 * `orderInvariant` one body's instances take that body's places in item order (`instanceItem`, KD5).
 */
function activationPlaces(schedule: BranchSchedule, state: State, activations: readonly (readonly [Issue, ActivationSlot])[]): number[] {
  const places = activations.map((_, index) => index);
  switch (schedule) {
    case BranchSchedule.DeclarationDepthFirst:
      return places;
    case BranchSchedule.OrderInvariant:
      return instancePlaces(state, activations, places);
  }
  return assertNever(schedule);
}

/** `activationPlaces` under `orderInvariant`: one body's instances take that body's places in item order. */
function instancePlaces(state: State, activations: readonly (readonly [Issue, ActivationSlot])[], places: number[]): number[] {
  const groups: { readonly body: OccurrenceId; readonly members: [number, number][] }[] = [];
  activations.forEach(([issue, slot], index) => {
    const tag = instanceItem(state, issue, slot);
    if (tag === null) return;
    const group = groups.find((candidate) => compareOccurrenceId(candidate.body, tag[0]) === 0);
    if (group === undefined) groups.push({ body: tag[0], members: [[index, tag[1]]] });
    else group.members.push([index, tag[1]]);
  });
  for (const { members } of groups) {
    const byItem = [...members].sort(([leftIndex, left], [rightIndex, right]) => left - right || leftIndex - rightIndex);
    byItem.forEach(([index], rank) => { places[index] = members[rank]![0]; });
  }
  return places;
}

/**
 * Lean's `assign`: every issue's committed ordinal, per slot in issue order above the slot's base, and each advanced
 * slot's next ordinal; an occurrence's issue also counts the position slot (`assignStep`). The identities count on the
 * slot as issued (`identityClaims`), then the activations on their slot under the instance's resolved name
 * (`activationStep`), by the call depth of that name (`instanceCallDepth`), by place within one depth (`activationOrder`, `activationPlaces`), so
 * every activation a name carries is numbered before the name resolves and one body's instances in item order (KD5). Lean's `positionsOf` beside it: the order
 * position each occurrence issue commits to, the position counter where the same pass counts it, which activations
 * leave, so one walk of the identities gives both.
 */
function assign(
  schedule: BranchSchedule, start: State, position: (unit: UnitKey) => number, state: State, entries: readonly (readonly [Issue, Issued])[],
): readonly [Assignments, readonly (readonly [ClaimSlot, number])[]] {
  // One past the greatest run ordinal of the closure's issues. Filled, so the array keeps fast elements whatever order the
  // rows arrive in.
  const runs = entries.reduce((most, [issue]) => Math.max(most, (freshIssue(issue)?.run ?? -1) + 1), 0);
  const assigned: Assignments = new Array<AssignedRow | undefined>(runs).fill(undefined);
  const next: [ClaimSlot, number][] = [];
  let lastRow: AssignedRow | null = null;
  // The position counter's entry, found once: `counterEntry` updates an entry in place and never replaces it.
  let positions: [ClaimSlot, number] | null = null;
  const take = (issue: Issue, slot: ClaimSlot): void => {
    const counter = counterEntry(next, slot, () => slotBase(start, slot));
    const taken = counter[1];
    counter[1] = taken + 1;
    let position: number | null = null;
    if (slot.tag === ClaimSlotTag.Occurrence) {
      positions ??= counterEntry(next, positionSlot, () => start.nextOrder);
      position = positions[1];
      positions[1] = position + 1;
    }
    const fresh = freshIssue(issue);
    if (fresh === null) return;
    // Issue order runs one unit's issues together, so the row of the last issuer serves most of them.
    if (lastRow === null || lastRow.run !== fresh.run) {
      const held = assigned[fresh.run];
      if (held === undefined) assigned[fresh.run] = lastRow = { run: fresh.run, issuer: fresh.issuer, entries: [] };
      else lastRow = held;
    }
    // One run ordinal names one issuer: `issueOrder`, whose order this walks, refused a collision.
    lastRow.entries[fresh.index] = [taken, position] as const;
  };
  const activations: (readonly [Issue, ActivationSlot])[] = [];
  for (const [issue, slot] of issueOrder(schedule, position, runs, entries)) {
    if (slot.tag === ClaimSlotTag.Activation) activations.push([issue, slot.slot]);
    else take(issue, slot);
  }
  const places = activationPlaces(schedule, state, activations);
  // Each name's call depth is read once, not in every comparison: spelling it out at every comparison was a long
  // closure's largest sort (`automatic-loop-tail-at-closure-bound`, 2026-11-25).
  const ordered = activations.map((activation, index) => [activation, instanceCallDepth(activation[1].processInstance), places[index]!] as const);
  ordered.sort(([, aDepth, aPlace], [, bDepth, bPlace]) => aDepth - bDepth || aPlace - bPlace);
  const resolve = renameBy(assigned, ([ordinal]) => ordinal);
  for (const [[issue, slot]] of ordered) {
    take(issue, { tag: ClaimSlotTag.Activation, slot: { ...slot, processInstance: renameInstanceName(slot.processInstance, resolve) } });
  }
  return [assigned, next];
}

/** Lean's `raiseCounter`: a counter never decreases, so an advanced slot's next ordinal replaces it only upward. */
function raiseCounter<K>(counters: OrderedMap<K, number>, slot: K, ordinal: number, compare: (left: K, right: K) => number): OrderedMap<K, number> {
  return orderedInsert(counters, slot, Math.max(ordinal, orderedGetD(counters, slot, compare, 0)), compare);
}

/**
 * One advanced slot's next ordinal raised into its renamed counter, where its renamed owner stands in `renamed`. An
 * activation counter keeps the last activation numbered, one below the slot's next, under the instance's committed
 * name; an instance the closure left keeps none (DC24's prune, `instanceLive`).
 */
function advanceSlot(rename: Rename, renamed: State, state: State, claim: ClaimSlot, ordinal: number): State {
  switch (claim.tag) {
    case ClaimSlotTag.Scope:
    case ClaimSlotTag.Occurrence: {
      const slot = { ...claim.slot, parent: renameScope(rename, claim.slot.parent) };
      if (!stands(renamed, slot.parent)) return state;
      return claim.tag === ClaimSlotTag.Scope
        ? { ...state, scopeOrdinals: raiseCounter(state.scopeOrdinals, slot, ordinal, compareScopeSlot) }
        : { ...state, occurrenceOrdinals: raiseCounter(state.occurrenceOrdinals, slot, ordinal, compareScopeSlot) };
    }
    case ClaimSlotTag.Item: {
      const occurrence = renameId(rename, claim.occurrence);
      return occurrenceOf(renamed, occurrence) !== null
        ? { ...state, itemOrdinals: raiseCounter(state.itemOrdinals, occurrence, ordinal, compareOccurrenceId) } : state;
    }
    case ClaimSlotTag.Position:
      return { ...state, nextOrder: Math.max(ordinal, state.nextOrder) };
    case ClaimSlotTag.Activation: {
      const slot = { ...claim.slot, processInstance: renameInstanceName(claim.slot.processInstance, rename) };
      if (!instanceLive(renamed, slot.processInstance)) return state;
      return { ...state, activations: raiseCounter(state.activations, slot, ordinal - 1, compareActivationSlot) };
    }
  }
  return assertNever(claim);
}

/**
 * Lean's `advance`, renamed since `advance` names `feature/compensation.ts`'s (guard 8): the counters after the commit,
 * each advanced slot's next ordinal under its renamed slot, where its renamed owner stands; a counter whose owner the
 * closure removed goes, as it went with its owner.
 */
function advanceCounters(rename: Rename, next: readonly (readonly [ClaimSlot, number])[], renamed: State): State {
  return next.reduce((state, [claim, ordinal]) => advanceSlot(rename, renamed, state, claim, ordinal), renamed);
}

/** Lean's `sameIssuerName`: whether two fresh issues share their index and their units agree on depth, fingerprint and root. */
function sameIssuerName(left: readonly [Issue, Issued], right: readonly [Issue, Issued]): boolean {
  const [a, b] = [freshIssue(left[0]), freshIssue(right[0])];
  return a !== null && b !== null && a.index === b.index && sameIssuerFields(left[1].unit, right[1].unit);
}

/**
 * Lean's `issuerCollision`: whether two distinct units of the closure issued at a common index and agree on depth,
 * fingerprint and root, which a fresh issue's text (`IssuerText`) orders by the order they ran in where Lean orders by
 * path. Distinct steps have distinct fingerprint codes (`unitStepCode`), so only a 64-bit fingerprint collision makes
 * such a pair. One pass in the table's order, which runs the fresh issues by index, then by depth, fingerprint and root, so such
 * a pair has a neighbouring pair of the same kind, and the table's keys are distinct, so the neighbours' units differ.
 */
function issuerCollision(entries: readonly (readonly [Issue, Issued])[]): boolean {
  let previous: readonly [Issue, Issued] | null = null;
  let collides = false;
  for (const entry of entries) {
    collides ||= previous !== null && sameIssuerName(previous, entry);
    previous = entry;
  }
  return collides;
}

/**
 * Lean's `compact`: rename every identity the closure issued to its committed form (DC12). In issue order, every issue
 * takes its slot's next ordinal above the slot's counter in `start`, the closure's starting state, so the committed keys
 * are the ones a counter at issue gave, even for a slot whose owner the closure removed, which prunes its counters
 * (`leaveScope`); the counters of owners that stand advance past them; the issue table empties. An issue no unit made (issued between
 * micro-steps) is an invariant failure. A closure that issued nothing commits its state as it is, so only an issuing
 * commit renames the whole state, linear in its size.
 */
export function compact(schedule: BranchSchedule, start: State, log: RunLog, state: State): Outcome {
  return compactAt(schedule, start, runPositions(log), state);
}

/** `compact` with the run log read through `position` (`runPositions`), which `orderJournal` reads its journal through too. */
function compactAt(schedule: BranchSchedule, start: State, position: (unit: UnitKey) => number, state: State): Outcome {
  if (state.issued === null) return committed(state);
  // The table's entries in key order, listed once for every reader below.
  const entries = orderedEntries(state.issued);
  if (entries.some(([, { unit }]) => sameUnitKey(unit, seedUnit))) return semanticFailure(SemanticCause.Invariant, "issue-outside-unit");
  // dynamic-only(capacity): a 64-bit fingerprint collision between two units of one closure, which no model property predicts
  if (issuerCollision(entries)) return failed(FailureTag.Unsupported, "unit-fingerprint-collision");
  const [assigned, next] = assign(schedule, start, position, state, entries);
  // The activations as well as the ordinals (KD5, owner decision 2026-11-25): numbered in issue order on their resolved
  // name's counter, so under `orderInvariant` same-element activations of one closure take the schedule-free order, and
  // the names of the instances its Calls entered resolve with them (`renameInstanceName`).
  const rename = renameBy(assigned, ([ordinal]) => ordinal);
  const continuation = (kept: Continuation): Continuation =>
    continuationRekey((id) => renameId(rename, id), (key) => renameScope(rename, key), kept);
  const renamed = advanceCounters(rename, next, renameTouched(rename, renameBy(assigned, ([, position]) => position), continuation, state));
  return committed({ ...renamed, issued: null, issuing: null, issueNext: 0 });
}

/**
 * Lean's `instanceLive`: whether `state` still names the process instance `name`, so the commit keeps its activation
 * counters (DC24): the process instance itself, one a standing scope occurrence calls, or the thrower's of a
 * compensation run in progress, which in an admitted model is the run's own instance and so adds none. Read off the
 * called-instance and trigger indexes, each a lookup.
 */
function instanceLive(state: State, name: InstanceName): boolean {
  return sameInstanceName(name, state.instanceId) || orderedGetD(state.calledIn, name, compareInstanceName, 0) !== 0 ||
    orderedGetD(state.slots.compensation.triggers, name, compareInstanceName, 0) !== 0;
}

/**
 * Lean's `pruneLeft`: the activation counters once the commit prunes the instances the closure left (DC24): for each
 * name a writer recorded leaving (`leftInstances`) that `state` no longer names, its counters as the one key range they
 * form, since a slot leads with its process instance (`compareActivationSlot`), never a pass over the counters.
 */
function pruneLeft(state: State): State["activations"] {
  return orderedEntries(state.leftInstances).reduce((counters, [name]) => instanceLive(state, name) ? counters
    : eraseRange(counters, { processInstance: name, element: "", role: ActivationRole.Element },
      (slot) => sameInstanceName(slot.processInstance, name), compareActivationSlot), state.activations);
}

/**
 * Lean's `boundIdentities`: refuse a closure that entered a called instance whose name the commit resolves past
 * `Bounds.instanceIdentityBytes` (OD14), whether the instance still stands or ended in the closure, and no schedule
 * changes the number the commit gives its Call's activation. The journal's instance facts give the name of every
 * instance the closure entered (`enterCalled`), one that begins nothing in the closure included, as a called start marked
 * `asyncBefore` stands its job instead (`invoke`, R-37); reading them, not the standing scope occurrences, keeps the
 * check to what the closure created (DC21). A name the start state calls is within the bound, as the commit that made
 * that state, or the host's decode of it, checked. The process instance's own name is the host's. Under
 * `declarationDepthFirst` the Call refused such a name already (`ctxNameFits`).
 */
function boundIdentities(bound: number, state: State): Outcome {
  if (state.journal.some((transition) => instanceFacts(transition).some(({ processInstanceId: name }) =>
    !sameInstanceName(name, state.instanceId) && utf8ByteSize(instanceText(name)) > bound))) {
    return failed(FailureTag.Unsupported, "instance-identity-bound"); // dynamic-only(capacity): a Call's activation number grows with its closure
  }
  return committed(state);
}

/**
 * The first refusal without a code (a request a scan reached), before any other, so a publication that asks the host
 * is left to `refused`'s harness failure whatever else it refuses; otherwise the refusal with the least code (`code`)
 * in the codes' string order (`compareStrings`, Lean's `String` order), so the code a scan of open items reports never
 * depends on the order it scans them in. Of two refusals with one code the first is kept, which only a scan's refusal
 * kinds could tell apart, and a scan refuses only as `unsupported` (Lean's `leastRefusal`). Generic over the refusal's
 * form for the hosted driver, which reaches it as `leastScanRefusal`.
 */
export function leastRefusal<R>(refusals: readonly R[], code: (refusal: R) => string | null): R | null {
  const request = refusals.find((refusal) => code(refusal) === null);
  if (request !== undefined) return request;
  let least: R | null = null;
  let leastCode: string | null = null;
  for (const refusal of refusals) {
    const refusalCode = code(refusal);
    if (refusalCode === null) continue;
    if (leastCode === null || compareStrings(refusalCode, leastCode) < 0) {
      least = refusal;
      leastCode = refusalCode;
    }
  }
  return least;
}

/** Each program's `keyedElements`, found once per program object, which is immutable. */
const keyedElementLists = new WeakMap<Program, readonly ElementId[]>();

/**
 * Lean's `keyedElements`: the elements whose subscription models a correlation key, of all that open an item with one
 * (`subscribers`), read by the definition `Hooks.correlates` reads (`triggerModeledKeys`), so a key admission comes to
 * allow on another kind of element is among them. Read off the program alone, so a model without a key has none, whatever
 * stands open; the hooks' reading of an Event Sub-Process's start is one for every context of a program.
 */
function keyedElements(ctx: Ctx): readonly ElementId[] {
  const held = keyedElementLists.get(ctx.program);
  if (held !== undefined) return held;
  const keyed = subscribers(ctx).filter(([, subscription]) => triggerModeledKeys(subscription.trigger).length > 0).map(([id]) => id);
  keyedElementLists.set(ctx.program, keyed);
  return keyed;
}

/** Lean's `keyedWaits`: the open items of the elements that model a key, read off the element index (DC21): each keyed wait once, and nothing of the other open items. */
function keyedWaits(ctx: Ctx, state: State): OpenItem[] {
  return keyedElements(ctx).flatMap((element) => itemsIn(state.elements, state.openItems, itemByElement, element, compareStrings));
}

/**
 * Lean's `keyRefusal?`: why no Message can be matched with the waiting `item` of `state`, or `null`: a key it models that
 * is outside the key domain. A delivery that names no key evaluates every one the wait models (`Hooks.correlates`) and
 * compares none.
 */
function keyRefusal(hooks: Hooks, ctx: Ctx, state: State, item: OpenItem): Failure | null {
  const channel = openKindView(item.kind).channel;
  if (channel === null) return null;
  const matched = hooks.correlates(ctx, item, channel, [], state);
  return matched.ok ? null : matched.failure;
}

/**
 * Lean's `usableKeys`: refuse a step that leaves a wait open whose modelled key is unbound, empty or no String, one that
 * opens it so and one that takes the key of a standing wait alike: a publication that reaches such a wait is refused
 * whole (`messageReceivers`), so one instance would keep the Message from every other. A wait that was unusable in
 * `before` refuses no step, or nothing could run on its instance any more, not even what cures it. The refusal is a
 * function of the settled state and `before`, never of the order the closure's units ran in: it reads no run log and no
 * journal, and of several refusals the least code stands (`leastRefusal`).
 *
 * Every commit reads each open keyed wait once, whatever the step touched: the one pass of a commit that departs from
 * DC21. Asking only the waits the step opened, or whose variable it wrote, would take the answer from what the closure did,
 * which the refusal must not depend on, and a second reading of which variables a wait's key reads. An instance whose
 * model has no key pays nothing.
 */
function usableKeys(hooks: Hooks, ctx: Ctx, before: State | null, state: State): Outcome {
  const refusals = keyedWaits(ctx, state).flatMap((item) => {
    const refusal = keyRefusal(hooks, ctx, state, item);
    if (refusal === null) return [];
    const stood = before === null ? undefined : orderedGet(before.openItems, item.id, compareItemKey);
    return before !== null && stood !== undefined && keyRefusal(hooks, ctx, before, stood) !== null ? [] : [refusal];
  });
  const least = leastRefusal(refusals, haltCode);
  return least === null ? committed(state) : failedWith(least);
}

/**
 * Lean's `checkedCommit` on a settled closure's commit: what it must satisfy as a whole, checked on the compacted state of
 * the input that ran on `before`: the called instances' names (`boundIdentities`), then the open waits' keys
 * (`usableKeys`).
 */
export function checkedCommit(hooks: Hooks, ctx: Ctx, before: State | null, settled: Outcome): Outcome {
  const bounded = settled.ok ? boundIdentities(ctx.program.options.bounds.instanceIdentityBytes, settled.value) : settled;
  return bounded.ok ? usableKeys(hooks, ctx, before, bounded.value) : bounded;
}

/**
 * Lean's `idleCandidates`: the scope occurrences a settled closure may leave idle, those `state` reports under any unit
 * (the seed unit's in `idleSeed`) and those its queued tokens, which the commit drops (`dropped`), kept busy; the ones
 * standing that are no frame (`idleSeedOf`).
 */
function idleCandidates(state: State, dropped: readonly ScopeOccurrenceId[]): ScopeOccurrenceId[] {
  return [...orderedEntries(state.idleSeed).map(([scope]) => scope), ...idleReportedScopes(state.idled), ...dropped]
    .filter((scope) => orderedGet(state.scopes, scope, compareScopeOccurrenceId)?.frame === false);
}

/**
 * Lean's `commitSeed`: the scope occurrences a commit leaves the next closure's offer queue, before its renaming, none
 * while nothing is parked: those of the arrivals the renaming may move, or every parked arrival's when the closure
 * journalled the instance's completion, a pass made once in the instance's life. A held occurrence's reach entry stands in its own scope occurrence and a
 * compensation run's resume in an issued one, which the renaming moves onto no standing one but itself, so neither
 * needs a seed.
 */
function commitSeed(state: State): ReportList {
  if (state.slots.parked === null) return null;
  const finished = orderedGet(state.transitions, unitRoot({ tag: UnitRootTag.Idle, scope: root }), compareUnitKey) !== undefined;
  const scopes = finished ? parkedList(state.slots.parked).map((waiting) => waiting.scope)
    : touchedArrivals(state.slots.parked, state.issued).map(occurrenceIdScope);
  return scopes.reduceRight<ReportList>((rest, scope) => ({ scope, rest }), null);
}

/**
 * Lean's `orderJournal`: commit a settled closure, its transitions as the journal and its batches' intents as the input's
 * intents, each in the order its units ran, every family keyed by a unit key emptied, and every identity it issued
 * compacted (`compact`) against the counters of `start`, the state the closure began from. Queued work an instance that ended mid-closure left behind is dropped with them: no input runs
 * on an ended instance. The activation counters of every called instance the closure left go (DC24), and the draft goes
 * with the transitions. The idle reports leave only the committed state's idle scope occurrences (`idleSeed`), which
 * the next input's closure starts its idle index from.
 */
export function orderJournal(schedule: BranchSchedule, start: State, state: State, log: RunLog): Outcome {
  const position = runPositions(log);
  const dropped = allTokens(state).slice(0, orderedSize(state.queuedTokens));
  const busyCount = busyUnmark(state.busyCount, dropped.map((token) => token.scope));
  return compactAt(schedule, start, position, {
    ...dropTransients(state), journal: byRun(position, state.transitions), intents: byRun<readonly BroadcastIntent[]>(position, state.outboxes).flat(),
    transitions: null, offerRounds: null, outboxes: null, queuedTokens: null, queuedSignals: null, draft: emptyDraft, busyCount,
    reachIn: reachUnmark(state.reachIn, dropped.flatMap(tokenReach)),
    idled: null, idleSeed: idleSeedOf(busyCount, idleCandidates(state, dropped.map((token) => token.scope))), tokensIn: null,
    activations: pruneLeft(state), leftInstances: null, reporting: null, offerSeed: commitSeed(state),
    slots: {
      ...state.slots, parkedBy: null, touchedBodies: state.issued === null ? null : state.slots.touchedBodies,
      compensation: {
        ...state.slots.compensation, touchedRuns: state.issued === null ? null : state.slots.compensation.touchedRuns,
        touchedRetained: state.issued === null ? null : state.slots.compensation.touchedRetained,
      },
    },
  });
}
