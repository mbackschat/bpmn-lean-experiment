/**
 * Committed key forms and in-closure issue slots, transcribed from `Kernel/State/Issue.lean`: what the closure in
 * progress issues (DC12) reads of a key: whether it holds only committed issues (`committedScope`), whether it names an
 * issue of the closure in progress (`scopeFresh`, `occurrenceFresh`), the unit keys of the idle check, the offer, the
 * finish and the readiness it owns (`idleUnit`, `offerUnit`, `finishUnit`, `readyUnit`), and the slot an issue takes its committed ordinal in at commit (`ClaimSlot`), the issue
 * table's value (`State.issued`), beside the issuing unit's key, which a fresh issue's text names only by its digest
 * (`IssuerText`), and the opaque key of a listener request, which writes an in-closure name (`listenerKey`). Part of
 * `state.ts`, which re-exports it.
 */
import { assertNever, compareStrings, type ElementId, type FlowId, utf8ByteSize } from "../il/types.js";
import {
  ActivationRole, compareInstanceName, compareIssue, compareOccurrenceId, compareScopeSlot, type InstanceName, type FreshIssue, freshIssue, type Issue, occurrenceIdParts, type OccurrenceId, type OccurrenceKey, pushUnit,
  type IssuerLead, issuerLead, type IssuerText, type OccurrenceName, roleRank, rootScope, sameUnitKey, scopeHead, type ScopeOccurrenceId, scopeSegments,
  type ScopeSlot, spelledRole, type UnitKey, unitRoot, type UnitRoot, UnitRootTag, type UnitStep, UnitStepTag,
} from "./key.js";
import { ListenerEvent } from "./request.js";
import { orderedGet, type OrderedMap, orderedOfSortedChecked, orderedSize } from "./map.js";
/** Re-exported for `parked-order.ts`, as Lean's `Kernel.State.ParkedOrder` sees `Kernel.State.Key` only through this module. */
export {
  breadthUnitKey, compareOccurrenceId, compareScopeOccurrenceId, type FreshIssue, freshIssue, issueNumber, occurrenceAnchor,
  occurrenceIdParts, type OccurrenceId, type ScopeOccurrenceId, type UnitKey,
} from "./key.js";
import type { State } from "../state.js";

/**
 * Lean's `ScopeOccurrenceId.committed?`: `scope` itself, the text of its committed path, when every segment is
 * committed; `null` when one was issued in the closure in progress.
 */
export function committedScope(scope: ScopeOccurrenceId): ScopeOccurrenceId | null {
  for (let head = scopeHead(scope); head !== null; head = scopeHead(head[1])) {
    if (freshIssue(head[0].ordinal) !== null) return null;
  }
  return scope;
}

/**
 * Lean's `ScopeOccurrenceId.fresh`: whether the scope occurrence was entered in the closure in progress, its innermost
 * segment fresh, since a scope occurrence entered in a closure is entered in one that stands.
 */
export function scopeFresh(scope: ScopeOccurrenceId): boolean {
  const head = scopeHead(scope);
  return head !== null && freshIssue(head[0].ordinal) !== null;
}

/** Lean's `OccurrenceId.fresh`: whether the key names an issue of the closure in progress, its own or its scope's. */
export function occurrenceFresh(id: OccurrenceId): boolean {
  const { scope, ordinal } = occurrenceIdParts(id);
  return freshIssue(ordinal) !== null || scopeFresh(scope);
}

/** The key of the unit that issued the fresh issue `issue`, read from the issue table, `null` for one it does not hold. */
export function issuerOf(issued: IssueTable, issue: Issue): UnitKey | null {
  return orderedGet(issued, issue, compareIssue)?.unit ?? null;
}

/**
 * Lean's `UnitKey.idleUnit?`: the unit key of the idle check of `scope` (DC12), a root naming it when it is committed, a
 * step below the unit that issued it when it was issued in the closure, read from the issue table `issued`; `null` for a
 * committed segment above a fresh one, which no issue makes, or a fresh one the table does not hold.
 */
export function idleUnit(issued: IssueTable, scope: ScopeOccurrenceId): UnitKey | null {
  const head = scopeHead(scope);
  if (head === null) return unitRoot({ tag: UnitRootTag.Idle, scope: rootScope });
  const fresh = freshIssue(head[0].ordinal);
  if (fresh === null) {
    const path = committedScope(scope);
    return path === null ? null : unitRoot({ tag: UnitRootTag.Idle, scope: path });
  }
  const issuer = issuerOf(issued, fresh);
  return issuer === null ? null : pushUnit(issuer, { tag: UnitStepTag.Idle, index: fresh.index });
}

/**
 * Lean's `UnitKey.offerUnit?`: the unit key of the `round`th offer of the parked occurrence `occurrence` (DC12), as
 * `idleUnit` keys an idle check.
 */
export function offerUnit(issued: IssueTable, occurrence: OccurrenceId, round: number): UnitKey | null {
  const { scope, ordinal } = occurrenceIdParts(occurrence);
  const fresh = freshIssue(ordinal);
  if (fresh === null) return committedScope(scope) === null ? null : unitRoot({ tag: UnitRootTag.Offer, occurrence, round });
  const issuer = issuerOf(issued, fresh);
  return issuer === null ? null : pushUnit(issuer, { tag: UnitStepTag.Offer, index: fresh.index, round });
}

/**
 * Lean's `UnitKey.finishUnit?`: the unit key of the `ordinal`th finish of the Multi-Instance body of `element` whose
 * instances `scope` holds (DC30), as `idleUnit` keys an idle check; `null` for the process root, which holds no body's
 * instances, a committed segment above a fresh one, or a fresh one the table does not hold.
 */
export function finishUnit(issued: IssueTable, scope: ScopeOccurrenceId, element: ElementId, ordinal: number): UnitKey | null {
  const head = scopeHead(scope);
  if (head === null) return null;
  const fresh = freshIssue(head[0].ordinal);
  if (fresh === null) {
    const path = committedScope(scope);
    return path === null ? null : unitRoot({ tag: UnitRootTag.Finish, scope: path, element, ordinal });
  }
  const issuer = issuerOf(issued, fresh);
  return issuer === null ? null : pushUnit(issuer, { tag: UnitStepTag.Finish, index: fresh.index, ordinal });
}

/**
 * Lean's `UnitKey.readyUnit?`: the unit key of the `ordinal`th readiness of a compensation run in `scope` whose trigger's
 * occurrence is `trigger`, `null` for a group's nested run (DC30, `runAnchor`): a root naming both when they are
 * committed, a step below the unit that issued the trigger's occurrence, or a nested run's scope occurrence, when that was
 * issued in the closure; `null` for the process root without a trigger, a committed segment above a fresh one, or a fresh
 * issue the table does not hold.
 */
export function readyUnit(issued: IssueTable, scope: ScopeOccurrenceId, trigger: OccurrenceId | null, ordinal: number): UnitKey | null {
  const fresh = trigger === null ? freshScopeHead(scope) : freshIssue(occurrenceIdParts(trigger).ordinal);
  if (fresh === undefined) return null;
  if (fresh === null) {
    const path = committedScope(scope);
    if (path === null || (trigger !== null && committedScope(occurrenceIdParts(trigger).scope) === null)) return null;
    return unitRoot({ tag: UnitRootTag.Ready, scope: path, trigger, ordinal });
  }
  const issuer = issuerOf(issued, fresh);
  return issuer === null ? null : pushUnit(issuer, { tag: UnitStepTag.Ready, index: fresh.index, ordinal });
}

/** The fresh issue of `scope`'s innermost segment, `null` when it is committed, `undefined` for the process root. */
function freshScopeHead(scope: ScopeOccurrenceId): FreshIssue | null | undefined {
  const head = scopeHead(scope);
  return head === null ? undefined : freshIssue(head[0].ordinal);
}

/**
 * Lean's `UnitKey.offerBase?`: the round-0 offer unit (`offerUnit`) of the parked occurrence `key` offers, `null` for a key
 * that offers none: where `State.offerRounds` counts its offers. A root key reads Lean's `UnitRoot.offerOf?`: an offer's
 * occurrence, a readiness's trigger.
 */
export function offerBase(key: UnitKey): UnitKey | null {
  if (key.parent !== null) {
    return key.step?.tag === UnitStepTag.Offer ? pushUnit(key.parent, { tag: UnitStepTag.Offer, index: key.step.index, round: 0 }) : null;
  }
  const occurrence = key.root.tag === UnitRootTag.Offer ? key.root.occurrence : key.root.tag === UnitRootTag.Ready ? key.root.trigger : null;
  return occurrence === null ? null : unitRoot({ tag: UnitRootTag.Offer, occurrence, round: 0 });
}

/**
 * Lean's `ClaimSlot` tags: the slot a fresh issue takes its committed ordinal in at commit (DC12), one per counter map,
 * so the commit's assignment keys exactly what each counter compares: a scope occurrence's (parent, element)
 * (`State.scopeOrdinals`), an occurrence's (scope occurrence, element) (`State.occurrenceOrdinals`), an item's
 * occurrence (`State.itemOrdinals`), and an order position's one slot (`State.nextOrder`, DC13), which has no owner;
 * an occurrence's issue counts on it too, for the order position it is (DC25, `assignStep`); and an activation's counter
 * (`State.activations`), keyed by its `ActivationSlot`.
 */
export enum ClaimSlotTag { Scope = "scope", Occurrence = "occurrence", Item = "item", Position = "position", Activation = "activation" }
export type ClaimSlot =
  | Readonly<{ tag: ClaimSlotTag.Scope | ClaimSlotTag.Occurrence; slot: ScopeSlot }>
  | Readonly<{ tag: ClaimSlotTag.Item; occurrence: OccurrenceId }>
  | Readonly<{ tag: ClaimSlotTag.Position }>
  | Readonly<{ tag: ClaimSlotTag.Activation; slot: ActivationSlot }>;

/**
 * Lean's `ActivationSlot`: what an activation counter counts (R8), the activations of `element` under `role` in the
 * process instance `processInstance`, whose name is pending when a Call of the closure in progress entered it.
 */
export interface ActivationSlot {
  readonly processInstance: InstanceName;
  readonly element: ElementId;
  readonly role: ActivationRole;
}

/** Lean's `Ord ActivationSlot`: by process instance, element, then role. */
export function compareActivationSlot(left: ActivationSlot, right: ActivationSlot): number {
  return compareInstanceName(left.processInstance, right.processInstance) ||
    compareStrings(left.element, right.element) || roleRank(left.role) - roleRank(right.role);
}

/**
 * Lean's `OccurrenceKey` order: by the counter slot (`compareActivationSlot`), then the activation, the order of the
 * reference index (`State.refs`).
 */
export function compareOccurrenceKey(left: OccurrenceKey, right: OccurrenceKey): number {
  return compareInstanceName(left.processInstanceId, right.processInstanceId) || compareStrings(left.element, right.element) ||
    roleRank(left.role) - roleRank(right.role) || compareIssue(left.activation, right.activation);
}

/** The activation counters whose list view is `entries`, `undefined` when they are not in key order: the decode. */
export function activationsOf(entries: readonly (readonly [ActivationSlot, number])[]): OrderedMap<ActivationSlot, number> | undefined {
  return orderedOfSortedChecked(entries, compareActivationSlot);
}

/** Lean's `ClaimSlot.rank`: the counter map a slot counts in. */
function claimRank(slot: ClaimSlot): number {
  switch (slot.tag) {
    case ClaimSlotTag.Scope:
      return 0;
    case ClaimSlotTag.Occurrence:
      return 1;
    case ClaimSlotTag.Item:
      return 2;
    case ClaimSlotTag.Position:
      return 3;
    case ClaimSlotTag.Activation:
      return 4;
  }
  return assertNever(slot);
}

/** Lean's `ClaimSlot.scopeSlot?`. */
function claimScopeSlot(slot: ClaimSlot): ScopeSlot | null {
  switch (slot.tag) {
    case ClaimSlotTag.Scope:
    case ClaimSlotTag.Occurrence:
      return slot.slot;
    case ClaimSlotTag.Item:
    case ClaimSlotTag.Position:
    case ClaimSlotTag.Activation:
      return null;
  }
  return assertNever(slot);
}

/** Lean's `ClaimSlot.item?`. */
function claimItem(slot: ClaimSlot): OccurrenceId | null {
  switch (slot.tag) {
    case ClaimSlotTag.Scope:
    case ClaimSlotTag.Occurrence:
      return null;
    case ClaimSlotTag.Item:
      return slot.occurrence;
    case ClaimSlotTag.Position:
    case ClaimSlotTag.Activation:
      return null;
  }
  return assertNever(slot);
}

/** Lean's `ClaimSlot.claimActivation`. */
function claimActivation(slot: ClaimSlot): ActivationSlot | null {
  return slot.tag === ClaimSlotTag.Activation ? slot.slot : null;
}

/** Lean's `Option` order: `none` first. */
function compareOption<T>(left: T | null, right: T | null, compare: (a: T, b: T) => number): number {
  return left === null || right === null ? (left === null ? 0 : 1) - (right === null ? 0 : 1) : compare(left, right);
}

/** Lean's `Ord ClaimSlot`: the counter map, then the scope slot, the item's occurrence, then the activation slot. */
export function compareClaimSlot(left: ClaimSlot, right: ClaimSlot): number {
  return claimRank(left) - claimRank(right) || compareOption(claimScopeSlot(left), claimScopeSlot(right), compareScopeSlot) ||
    compareOption(claimItem(left), claimItem(right), compareOccurrenceId) ||
    compareOption(claimActivation(left), claimActivation(right), compareActivationSlot);
}

/**
 * An issue table entry: the slot the issue takes its committed ordinal in (Lean's value) and the key of the unit that
 * issued it, which the issue's own text names only by its digest (`IssuerText`).
 */
export type Issued = Readonly<{ slot: ClaimSlot; unit: UnitKey }>;

/** Lean's `State.issued`: every identity issued in the closure in progress, by issue. */
export type IssueTable = OrderedMap<Issue, Issued>;

/** A running micro-step's unit (`State.issuing`), with the text its fresh issues name it by and its leading fields (`IssuerLead`). */
export type IssuingUnit = Readonly<{ unit: UnitKey; lead: IssuerLead }>;

/**
 * Lean's `Issue.notAfter`: whether the order position `left` comes no later than `right` (DC13): a committed position by
 * its number, before every pending one, which the closure in progress issued; two pending positions by their units under
 * `units`, then by their index in the unit. A pending position names its unit only by its digest, so the unit is read
 * from the issue table `issued`, which holds every issue of the closure in progress.
 */
export function issueNotAfter(units: (a: UnitKey, b: UnitKey) => number, issued: IssueTable, left: Issue, right: Issue): boolean {
  return compareIssuePlace(units, (issue) => issuerOf(issued, issue) ?? positionOutsideIssueTable(), left, right) <= 0;
}

/**
 * `issueNotAfter` as a three-way order, negative when `left` comes first, each pending position's unit read by `unitOf`:
 * a caller that holds the issue table's entries reads the unit there instead of searching the table at every comparison.
 */
export function compareIssuePlace(
  units: (a: UnitKey, b: UnitKey) => number, unitOf: (issue: FreshIssue) => UnitKey, left: Issue, right: Issue,
): number {
  const [a, b] = [freshIssue(left), freshIssue(right)];
  if (a === null || b === null) return (a === null ? 0 : 1) - (b === null ? 0 : 1) || (left as number) - (right as number);
  return units(unitOf(a), unitOf(b)) || a.index - b.index;
}

/** A pending position the issue table does not hold: an invariant failure, since the table holds every issue of the closure. */
export function positionOutsideIssueTable(): never {
  throw new Error("position-outside-issue-table");
}

/** The unit that issued the fresh position `issue`, which the issue table holds (Lean's `Issue.unit?` of a position). */
export function positionUnit(issued: IssueTable, issue: Issue): UnitKey {
  return issuerOf(issued, issue) ?? positionOutsideIssueTable();
}

/** The seed's unit key, which no micro-step runs under: the issuer between micro-steps (`State.issuing`). */
export const seedUnit: UnitKey = unitRoot({ tag: UnitRootTag.Seed });

/** The unit `state` issues under: the running micro-step's, the seed's between micro-steps (Lean's `State.issuing`). */
export function issuerUnit(state: State): UnitKey {
  return state.issuing?.unit ?? seedUnit;
}

/**
 * The issuer of the micro-step of `unit` that starts on `state`: its run ordinal in the closure is the number of
 * transitions the closure journalled before it, since every unit that ran journalled one (`journalDraft`).
 */
export function issuerFor(state: State, unit: UnitKey): IssuingUnit {
  return issuerOfRun(unit, orderedSize(state.transitions));
}

/** The issuer of the unit `unit`, the `run`th unit its closure ran. */
export function issuerOfRun(unit: UnitKey, run: number): IssuingUnit {
  return { unit, lead: issuerLead(unit, run) };
}

/*
 * Listener request keys (Lean's `ListenerHolder.listenerKey`): the opaque key a listener request carries, a canonical,
 * injective text of what the listener runs for, its event and its position. Every part is self-delimiting (a string
 * behind its UTF-8 byte length, a number closed by `;`, one letter per form), so distinct keys have distinct texts by
 * construction, never by a fingerprint. A fresh issue is written as its unit key's root and path and its index, as Lean's
 * holds them; this kernel's fresh issue holds only its issuer's lead (`IssuerText`), so `unitOf` gives the unit that
 * issued it, the issue table's (`issuerOf`). The host only echoes a key and nothing decodes it.
 */

export enum ListenerHolderTag { Occurrence = "occurrence", Process = "process", Taken = "taken" }

/**
 * What a listener runs for (Lean's `ListenerHolder`): an element occurrence, a process instance for its process's own
 * listeners, or a Sequence Flow's take, named by the occurrence that left by it and the flow, since one occurrence takes
 * each of its flows once.
 */
export type ListenerHolder =
  | Readonly<{ tag: ListenerHolderTag.Occurrence; name: OccurrenceName }>
  | Readonly<{ tag: ListenerHolderTag.Process; name: InstanceName }>
  | Readonly<{ tag: ListenerHolderTag.Taken; source: OccurrenceName; flow: FlowId }>;

/** The unit that issued a fresh issue. */
export type UnitOf = (issue: FreshIssue) => UnitKey;

/** A string behind its UTF-8 byte length. */
const keyText = (value: string): string => `${utf8ByteSize(value)}:${value}`;

/** A number closed by `;`. */
const keyNumber = (value: number): string => `${value};`;

/** A committed scope key's path, innermost segment first, behind its length (Lean's `List CommittedSegment`). */
function keySegments(scope: ScopeOccurrenceId): string {
  const path = scopeSegments(scope);
  return keyNumber(path.length) + path.map((segment) => keyText(segment.element) + keyNumber(segment.ordinal as number)).join("");
}

/** A committed occurrence key (Lean's `CommittedOccurrence`). */
function keyCommitted(occurrence: OccurrenceId): string {
  const { scope, element, ordinal } = occurrenceIdParts(occurrence);
  return keySegments(scope) + keyText(element) + keyNumber(ordinal as number);
}

function keyRoot(unitRoot: UnitRoot): string {
  switch (unitRoot.tag) {
    case UnitRootTag.Seed:
      return "S";
    case UnitRootTag.Input:
      return "I";
    case UnitRootTag.Idle:
      return "D" + keySegments(unitRoot.scope);
    case UnitRootTag.Offer:
      return "O" + keyCommitted(unitRoot.occurrence) + keyNumber(unitRoot.round);
    case UnitRootTag.Finish:
      return "F" + keySegments(unitRoot.scope) + keyText(unitRoot.element) + keyNumber(unitRoot.ordinal);
    case UnitRootTag.Ready:
      return "R" + keySegments(unitRoot.scope) + (unitRoot.trigger === null ? "-" : "+" + keyCommitted(unitRoot.trigger)) + keyNumber(unitRoot.ordinal);
  }
  return assertNever(unitRoot);
}

function keyStep(unitStep: UnitStep): string {
  switch (unitStep.tag) {
    case UnitStepTag.Signal:
      return "s" + keyNumber(unitStep.index);
    case UnitStepTag.Token:
      return "t" + keyNumber(unitStep.index);
    case UnitStepTag.Idle:
      return "i" + keyNumber(unitStep.index);
    case UnitStepTag.Offer:
      return "o" + keyNumber(unitStep.index) + keyNumber(unitStep.round);
    case UnitStepTag.Finish:
      return "f" + keyNumber(unitStep.index) + keyNumber(unitStep.ordinal);
    case UnitStepTag.Ready:
      return "r" + keyNumber(unitStep.index) + keyNumber(unitStep.ordinal);
  }
  return assertNever(unitStep);
}

/** A unit key: its root, then its path, innermost step first, behind the path's length (Lean's `UnitKey.path`). */
function keyUnit(key: UnitKey): string {
  const steps: string[] = [];
  for (let at: UnitKey = key; at.step !== null && at.parent !== null; at = at.parent) steps.push(keyStep(at.step));
  return keyRoot(key.root) + keyNumber(steps.length) + steps.join("");
}

function keyIssue(unitOf: UnitOf, value: Issue): string {
  const fresh = freshIssue(value);
  return fresh === null ? "c" + keyNumber(value as number) : "f" + keyUnit(unitOf(fresh)) + keyNumber(fresh.index);
}

function keyInstance(unitOf: UnitOf, name: InstanceName): string {
  return typeof name === "string" ? "n" + keyText(name) : "k" + keyInstance(unitOf, name.caller) + keyText(name.call) + keyIssue(unitOf, name.activation);
}

/** An occurrence's name, its role by `roleRank`, which tells the roles apart. */
function keyOccurrence(unitOf: UnitOf, name: OccurrenceName): string {
  return keyInstance(unitOf, name.processInstanceId) + keyText(name.element as ElementId) + keyIssue(unitOf, name.activation) +
    keyNumber(roleRank(spelledRole(name)));
}

function keyEvent(value: ListenerEvent): string {
  switch (value) {
    case ListenerEvent.Start:
      return "s";
    case ListenerEvent.End:
      return "e";
    case ListenerEvent.CancelledEnd:
      return "c";
    case ListenerEvent.Take:
      return "t";
  }
  return assertNever(value);
}

/** The key of the `position`th `value` listener `holder` runs (Lean's `ListenerHolder.key`). */
export function listenerKey(unitOf: UnitOf, holder: ListenerHolder, value: ListenerEvent, position: number): string {
  return keyHolder(unitOf, holder) + keyEvent(value) + keyNumber(position);
}

function keyHolder(unitOf: UnitOf, holder: ListenerHolder): string {
  switch (holder.tag) {
    case ListenerHolderTag.Occurrence:
      return "o" + keyOccurrence(unitOf, holder.name);
    case ListenerHolderTag.Process:
      return "p" + keyInstance(unitOf, holder.name);
    case ListenerHolderTag.Taken:
      return "f" + keyOccurrence(unitOf, holder.source) + keyText(holder.flow);
  }
  return assertNever(holder);
}
