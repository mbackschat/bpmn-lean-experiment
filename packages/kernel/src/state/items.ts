/**
 * Open items, transcribed from `Kernel/State/Items.lean`: the open-item map (KD1), an item's structural key and its
 * order, the item itself, and the map's readings in key order and in the order the items opened. Part of `state.ts`,
 * which re-exports it.
 */
import { type ElementId, type FlowId } from "../il/types.js";
import {
  compareIssue, compareOccurrenceId, type Issue, issueText, type OccurrenceId, orientKeyOrder, type ScopeOccurrenceId,
} from "./slots.js";
import { jobPhaseContinuesOn, type OpenKind, openKindView } from "./wait.js";
import { type OrderedMap, orderedGet, orderedInsert, orderedOfSortedChecked, orderedValues } from "./map.js";

/** The role an open item plays for its occurrence (KD1's item role). */
export enum ItemRole {
  /** What a begun occurrence waits on (`openItem`). */
  Wait = "wait",
  /** A subscription holding its occurrence's reservation (`openSubscription`). */
  Subscription = "subscription",
}

const itemRoleIndex: Readonly<Record<ItemRole, number>> = { [ItemRole.Wait]: 0, [ItemRole.Subscription]: 1 };

/**
 * An open item's structural key (KD1): its occurrence, its role and its issue, once committed a per-occurrence ordinal
 * (`itemOrdinals`, DC12).
 */
export interface ItemKey { readonly occurrence: OccurrenceId; readonly role: ItemRole; readonly ordinal: Issue; }

/** The lexicographic key order of `Kernel.ItemKey`'s `Ord`, oriented (`orientKeyOrder`). */
export function compareItemKey(left: ItemKey, right: ItemKey): number {
  return compareOccurrenceId(left.occurrence, right.occurrence) ||
    orientKeyOrder(itemRoleIndex[left.role] - itemRoleIndex[right.role] || compareIssue(left.ordinal, right.ordinal));
}

/** A key as text, for sets and maps keyed by value. */
export function itemKeyText(key: ItemKey): string {
  return `${key.role}/${issueText(key.ordinal)}/${key.occurrence}`;
}

/** Two keys are one when their text forms are: keys never compare by object reference. */
export function sameItemKey(left: ItemKey, right: ItemKey): boolean {
  return itemKeyText(left) === itemKeyText(right);
}

/**
 * One open interaction. `id.occurrence` is the occurrence it waits for, or a subscription's reservation; the public
 * identity is the occurrence's activation of `element`. `attachedTo` is the occurrence the subscription hangs on (the
 * boundary's host, the Event-Based Gateway of an arm). A `passive` item, such as an Event Sub-Process start
 * subscription, keeps no scope occurrence alive and is removed when its scope completes.
 */
export interface OpenItem {
  readonly id: ItemKey;
  /**
   * The order position the item took when it opened (`issuePosition`, DC13): pending under the unit that opened it until
   * the commit numbers it, which every site that reads the items in order reads (`itemsInOrder`), never the key order of
   * `openItems` (KD1).
   */
  readonly position: Issue;
  readonly kind: OpenKind;
  readonly element: ElementId;
  readonly scope: ScopeOccurrenceId;
  readonly attachedTo: OccurrenceId | null;
  readonly passive: boolean;
}

/**
 * Lean's `OpenItem.committedFlow`: the flow an open item's token is committed to, read off its kind: an `after` job's
 * (`jobPhaseContinuesOn`); `null` for any other item.
 */
export function openItemCommittedFlow(item: OpenItem): FlowId | null {
  const job = openKindView(item.kind).job;
  return job === undefined || job === null ? null : jobPhaseContinuesOn(job.phase);
}

/** Lean's `OpenItems`: the open items, each under its own `id` (DC21), an AVL tree; the state codec writes `itemList`. */
export type OpenItems = OrderedMap<ItemKey, OpenItem>;

/** Lean's `itemList`: the open items in key order, the form the state codec writes. */
export function itemList(items: OpenItems): OpenItem[] {
  return orderedValues(items);
}

/** The open-item map whose list view is `items`, `undefined` when they are not in key order: the state decode. */
export function openItemsOf(items: readonly OpenItem[]): OpenItems | undefined {
  return orderedOfSortedChecked(items.map((item) => [item.id, item] as const), compareItemKey);
}

/**
 * Lean's `inOpenOrder`: `items` in the order they opened, by `OpenItem.position` under the position order `notAfter`
 * (`issueNotAfter`), a stable sort of the key order they come in, as Lean's `mergeSort`: for a part of the open items read
 * off an index, which then reads in the order the whole map's sort (`itemsInOrder`) gives that part.
 */
export function inOpenOrder(notAfter: (left: Issue, right: Issue) => boolean, items: readonly OpenItem[]): readonly OpenItem[] {
  return [...items].sort((left, right) => notAfter(left.position, right.position) ? (notAfter(right.position, left.position) ? 0 : -1) : 1);
}

/** Lean's `itemsInOrder`: the open items of `items` in the order they opened (`inOpenOrder`): for every reading that depends on order. */
export function itemsInOrder(notAfter: (left: Issue, right: Issue) => boolean, items: OpenItems): readonly OpenItem[] {
  return inOpenOrder(notAfter, itemList(items));
}

/** The open item keyed `key`: Lean's `items[key]?`. */
export function itemAt(items: OpenItems, key: ItemKey): OpenItem | undefined {
  return orderedGet(items, key, compareItemKey);
}

/** `items` with `item` under its own key, replacing an item with that key: `TreeMap.insert`. */
export function insertItem(items: OpenItems, item: OpenItem): OpenItems {
  return orderedInsert(items, item.id, item, compareItemKey);
}
