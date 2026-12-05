/**
 * The parking order index (DC14, DC21), transcribed from `Kernel/State/ParkedOrder.lean`. A join consumes on each flow
 * the arrival of least order position and offers each join slot its arrival of greatest one. An arrival's place orders
 * by its scope occurrence, its element (the join), its flow, then its issue as `issueNotAfter` orders it: committed
 * ordinals before fresh issues, fresh ones by a rank, their unit breadth first, then their index. The State's index places
 * every arrival at rank 0, which reads no run log (DC4); under `declarationDepthFirst` the fresh places at the issuing
 * unit's run position live in a settle record beside the log, never in the State. A bucket (scope occurrence, element,
 * flow) is one key range, bounded by tags 0 and 3. Part of the State layer.
 */
import { compareStrings, type ElementId, type FlowId } from "../il/types.js";
import {
  breadthUnitKey, compareOccurrenceId, compareScopeOccurrenceId, freshIssue, issueNumber, occurrenceAnchor, occurrenceIdParts,
  type FreshIssue, type OccurrenceId, type ScopeOccurrenceId, type UnitKey,
} from "./issue.js";
import { type OrderedMap, orderedGet, orderedInsert, orderedKeyAbove, orderedKeyBelow, orderedMinKey, orderedSize } from "./occurrence.js";
import { eraseRange } from "./range.js";

/**
 * Lean's `ParkedTie`: `tag` 1 for a committed ordinal (`number`), 2 for a fresh issue (`unit`, `number` its index), 0 and
 * 3 only for a bucket's bounds; `rank` is 0 but in a settle record. Lean's seed unit of a committed tie is `null` here:
 * units are compared only between ties of one tag, and every committed and bound tie holds the seed's.
 */
export interface ParkedTie { readonly tag: number; readonly rank: number; readonly unit: UnitKey | null; readonly number: number }

/** Lean's `ParkedPlace`. */
export interface ParkedPlace {
  readonly scope: ScopeOccurrenceId;
  readonly element: ElementId;
  readonly flow: FlowId;
  readonly tie: ParkedTie;
  readonly occurrence: OccurrenceId;
}

/** Lean's `ParkedTie.compareTies`: tag, then rank, then unit breadth first, then number. */
export function compareParkedTie(left: ParkedTie, right: ParkedTie): number {
  if (left.tag !== right.tag) return left.tag - right.tag;
  if (left.rank !== right.rank) return left.rank - right.rank;
  const units = left.unit === null || right.unit === null ? 0 : breadthUnitKey(left.unit, right.unit);
  return units || left.number - right.number;
}

/** Lean's `parkedOrder`: scope occurrence, element, flow, tie, then the occurrence key. */
export function compareParkedPlace(left: ParkedPlace, right: ParkedPlace): number {
  return compareScopeOccurrenceId(left.scope, right.scope) || compareStrings(left.element, right.element) ||
    compareStrings(left.flow, right.flow) || compareParkedTie(left.tie, right.tie) || compareOccurrenceId(left.occurrence, right.occurrence);
}

/** Lean's `ParkedIndex`: a set of places, the State's (rank 0) or a settle record's. */
export type ParkedIndex = OrderedMap<ParkedPlace, true>;

/** The parked map's shape as this module reads it (Lean's `TreeMap OccurrenceId FlowId`). */
type ParkedFlows = OrderedMap<OccurrenceId, Readonly<{ flow: FlowId }>>;

/**
 * Lean's `ParkedPlace.ofArrival`: the place of the arrival `occurrence` parked on `flow`, at `rank`; a fresh issue's unit
 * is read by `unitOf`, since a TypeScript issue names its unit only by its digest.
 */
export function placeOfArrival(rank: number, occurrence: OccurrenceId, flow: FlowId, unitOf: (issue: FreshIssue) => UnitKey): ParkedPlace {
  const parts = occurrenceIdParts(occurrence);
  const fresh = freshIssue(parts.ordinal);
  const tie: ParkedTie = fresh === null
    ? { tag: 1, rank: 0, unit: null, number: issueNumber(parts.ordinal) }
    : { tag: 2, rank, unit: unitOf(fresh), number: fresh.index };
  return { scope: parts.scope, element: parts.element, flow, tie, occurrence };
}

/** Lean's `ParkedPlace.bucketEdge`: tag 0 lies below and tag 3 above every place of the bucket. */
export function parkedBound(tag: number, scope: ScopeOccurrenceId, element: ElementId, flow: FlowId): ParkedPlace {
  return { scope, element, flow, tie: { tag, rank: 0, unit: null, number: 0 }, occurrence: occurrenceAnchor(scope) };
}

/** Lean's `ParkedPlace.inBucket`. */
function inBucket(place: ParkedPlace, scope: ScopeOccurrenceId, element: ElementId, flow: FlowId): boolean {
  return place.scope === scope && place.element === element && place.flow === flow;
}

/** Lean's `ParkedPlace.live`: whether `parked` holds the arrival `place` names, in the bucket's scope occurrence. */
export function placeLive(parked: ParkedFlows, place: ParkedPlace): boolean {
  return orderedGet(parked, place.occurrence, compareOccurrenceId)?.flow === place.flow && occurrenceIdParts(place.occurrence).scope === place.scope;
}

/** Lean's `ParkedIndex.first?`: the least place of a bucket, one successor lookup. */
export function parkedFirst(index: ParkedIndex, scope: ScopeOccurrenceId, element: ElementId, flow: FlowId): ParkedPlace | null {
  const place = orderedKeyAbove(index, parkedBound(0, scope, element, flow), compareParkedPlace);
  return place !== undefined && inBucket(place, scope, element, flow) ? place : null;
}

/** Lean's `ParkedIndex.last?`: the greatest place of a bucket, one predecessor lookup. */
export function parkedLast(index: ParkedIndex, scope: ScopeOccurrenceId, element: ElementId, flow: FlowId): ParkedPlace | null {
  const place = orderedKeyBelow(index, parkedBound(3, scope, element, flow), compareParkedPlace);
  return place !== undefined && inBucket(place, scope, element, flow) ? place : null;
}

/**
 * Lean's `ParkedIndex.firstLive` from the bucket's lower bound: its least place whose arrival `parked` still holds,
 * skipping the places of arrivals gone; bounded by the index's size.
 */
export function parkedFirstLive(index: ParkedIndex, parked: ParkedFlows, scope: ScopeOccurrenceId, element: ElementId, flow: FlowId): ParkedPlace | null {
  let cursor = parkedBound(0, scope, element, flow);
  for (let fuel = orderedSize(index); fuel > 0; fuel -= 1) {
    const place = orderedKeyAbove(index, cursor, compareParkedPlace);
    if (place === undefined || !inBucket(place, scope, element, flow)) return null;
    if (placeLive(parked, place)) return place;
    cursor = place;
  }
  return null;
}

/** Lean's `ParkedPlace.freshEdge`: above a bucket's committed places, which rank 0, below its fresh ones. */
function parkedFreshEdge(scope: ScopeOccurrenceId, element: ElementId, flow: FlowId): ParkedPlace {
  return { scope, element, flow, tie: { tag: 1, rank: 1, unit: null, number: 0 }, occurrence: occurrenceAnchor(scope) };
}

/** Lean's `ParkedIndex.lastCommitted?`: a bucket's last committed place, one predecessor lookup. */
export function parkedLastCommitted(index: ParkedIndex, scope: ScopeOccurrenceId, element: ElementId, flow: FlowId): ParkedPlace | null {
  const place = orderedKeyBelow(index, parkedFreshEdge(scope, element, flow), compareParkedPlace);
  return place !== undefined && inBucket(place, scope, element, flow) ? place : null;
}

/**
 * Lean's `ParkedIndex.bucketsAbove`: the first place of each bucket above `cursor`, a bucket bound, while `inside` holds,
 * in key order, one successor lookup per bucket; bounded by the index's size.
 */
function parkedBucketsAbove(index: ParkedIndex, inside: (place: ParkedPlace) => boolean, start: ParkedPlace): ParkedPlace[] {
  const found: ParkedPlace[] = [];
  let cursor = start;
  for (let fuel = orderedSize(index); fuel > 0; fuel -= 1) {
    const place = orderedKeyAbove(index, cursor, compareParkedPlace);
    if (place === undefined || !inside(place)) break;
    found.push(place);
    cursor = parkedBound(3, place.scope, place.element, place.flow);
  }
  return found;
}

/** Lean's `ParkedIndex.buckets`: the first place of each bucket, in key order, one successor lookup per bucket. */
export function parkedBuckets(index: ParkedIndex): ParkedPlace[] {
  const first = orderedMinKey(index);
  return first === undefined ? []
    : [first, ...parkedBucketsAbove(index, () => true, parkedBound(3, first.scope, first.element, first.flow))];
}

/** Lean's `ParkedIndex.scopeBuckets`: the first place of each bucket of the scope occurrence `scope`, one key range. */
export function parkedScopeBuckets(index: ParkedIndex, scope: ScopeOccurrenceId): ParkedPlace[] {
  return parkedBucketsAbove(index, (place) => place.scope === scope, parkedBound(0, scope, "", ""));
}

/** Lean's `SlotKey`: a join slot, a scope occurrence and the join its arrivals wait on. */
export interface SlotKey { readonly scope: ScopeOccurrenceId; readonly element: ElementId }

/** Lean's `slotOrder`: scope occurrence, then element. */
export function compareSlotKey(left: SlotKey, right: SlotKey): number {
  return compareScopeOccurrenceId(left.scope, right.scope) || compareStrings(left.element, right.element);
}

/** Lean's `keepRuns` over `ParkedPlace.slot`: the join slots of places in key order, each run of one slot kept once. */
export function placeSlots(places: readonly ParkedPlace[]): SlotKey[] {
  const slots: SlotKey[] = [];
  for (const place of places) {
    const last = slots.at(-1);
    if (last === undefined || last.scope !== place.scope || last.element !== place.element) slots.push({ scope: place.scope, element: place.element });
  }
  return slots;
}

/** Lean's `keepRuns` over `ParkedPlace.scope`: the scope occurrences of places in key order, each run kept once. */
export function placeScopes(places: readonly ParkedPlace[]): ScopeOccurrenceId[] {
  const scopes: ScopeOccurrenceId[] = [];
  for (const place of places) if (scopes.at(-1) !== place.scope) scopes.push(place.scope);
  return scopes;
}

/** Lean's `ParkedIndex.clearScope`: the index without the places of the arrivals parked in `scope`, one key range. */
export function parkedIndexClear(index: ParkedIndex, scope: ScopeOccurrenceId): ParkedIndex {
  return eraseRange(index, parkedBound(0, scope, "", ""), (place) => place.scope === scope, compareParkedPlace);
}

/**
 * Lean's `parkedIndexOf`: the index built from a parked map, every arrival at rank 0, a fresh issue's unit read by
 * `unitOf`: what the host's decode rebuilds.
 */
export function parkedIndexOf(parked: readonly Readonly<{ occurrence: OccurrenceId; flow: FlowId }>[], unitOf: (issue: FreshIssue) => UnitKey): ParkedIndex {
  return parked.reduce<ParkedIndex>((index, waiting) =>
    orderedInsert(index, placeOfArrival(0, waiting.occurrence, waiting.flow, unitOf), true, compareParkedPlace), null);
}
