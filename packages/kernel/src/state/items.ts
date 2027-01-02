/**
 * Open items, transcribed from `Kernel/State/Items.lean`: the open-item map (KD1), an item's structural key and its
 * order, the item itself, and the map's readings in key order and in the order the items opened. Part of `state.ts`,
 * which re-exports it.
 */
import { assertNever, type ElementId, type FlowId } from "../il/types.js";
import {
  ActivationRole, compareIssue, compareOccurrenceId, type Issue, issueText, type OccurrenceId, orientKeyOrder, type ScopeOccurrenceId,
} from "./slots.js";
import { jobPhaseView, type OpenKind, openKindView } from "./wait.js";
/** Re-exported for `token.ts`, as Lean's `Kernel.State.Token` sees `Kernel.State.Slots` only through this module. */
export type { Leave, Resume } from "./slots.js";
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

/** Lean's `ItemSite` constructors. */
export enum ItemSiteTag {
  Wait = "wait", Boundary = "boundary", Arm = "arm", Start = "start", Job = "job", Staged = "staged", Timeout = "timeout",
  Delivery = "delivery",
}

/**
 * Lean's `ItemSite`: why an open item stands where it does, chosen by the one opener that makes it (hub classes H5 and H19).
 * A guarded type: its owners switch on it, and every other module reads it through `siteView`, `siteHost`,
 * `sitePassive` and `siteRole`.
 */
export type ItemSite =
  | { readonly tag: ItemSiteTag.Wait }
  | { readonly tag: ItemSiteTag.Boundary; readonly host: OccurrenceId }
  | { readonly tag: ItemSiteTag.Arm; readonly gateway: OccurrenceId }
  | { readonly tag: ItemSiteTag.Start }
  | { readonly tag: ItemSiteTag.Job }
  /** A Multi-Instance instance's job (R-01), on the instance's own reservation on its element's counter (`openInstanceJob`): its run begins that reservation. */
  | { readonly tag: ItemSiteTag.Staged }
  /**
   * The Timer of the timeout listener `listener` on the User Task occurrence `task` (R-N4), on the task's job counter
   * (`openTimers` in `feature/work.ts`): CIB's job of the task's activity, which leaves the task waiting when it runs
   * (`TimerTaskListenerJobHandler.java:38-54`) and goes with it.
   */
  | { readonly tag: ItemSiteTag.Timeout; readonly task: OccurrenceId; readonly listener: string }
  /**
   * A Signal delivery job (R-35) on the catch's job counter, hanging on `host`, the catch's begun occurrence or its
   * Event-Based Gateway's, and going with it (`scheduleDelivery` in `feature/subscriptions.ts`).
   */
  | { readonly tag: ItemSiteTag.Delivery; readonly host: OccurrenceId };

/** Lean's `SiteView`: what a site says of its item, read in one place. */
export interface SiteView {
  /** The occurrence an item hangs on and goes with: a boundary's host, an arm's gateway, a timeout's task. */
  readonly host: OccurrenceId | null;
  /**
   * Whether the item keeps no scope occurrence alive: an Event Sub-Process start's alone. No occurrence of its own holds
   * it, but the scope occurrence it waits in, whose variables are therefore its local ones to a correlation criterion
   * (`waitScope` in `feature/correlation.ts`).
   */
  readonly passive: boolean;
  /** The counter a subscription's reservation numbers on: a job's or a timeout's on its element's job counter, any other on the element's own. */
  readonly role: ActivationRole;
  /** The timeout listener the item's Timer is of. */
  readonly listener: string | null;
  /**
   * Whether a failed run of the item's job reads its element's retry cycle (`retryCycleOf` in `hooks.ts`): a timeout's
   * Timer and a Signal delivery job read none, CIB's job handlers of both being outside `DefaultJobRetryCmd.SUPPORTED_TYPES`.
   */
  readonly retryCycle: boolean;
}

const plainSite: SiteView = { host: null, passive: false, role: ActivationRole.Element, listener: null, retryCycle: true };
const startSite: SiteView = { ...plainSite, passive: true };
const jobSite: SiteView = { ...plainSite, role: ActivationRole.Job };

/** Lean's `ItemSite.siteView`. */
export function siteView(site: ItemSite): SiteView {
  switch (site.tag) {
    case ItemSiteTag.Boundary: return { ...plainSite, host: site.host };
    case ItemSiteTag.Arm: return { ...plainSite, host: site.gateway };
    case ItemSiteTag.Start: return startSite;
    case ItemSiteTag.Job: return jobSite;
    case ItemSiteTag.Timeout: return { ...jobSite, host: site.task, listener: site.listener, retryCycle: false };
    case ItemSiteTag.Delivery: return { ...jobSite, host: site.host, retryCycle: false };
    case ItemSiteTag.Wait: case ItemSiteTag.Staged: return plainSite;
  }
  return assertNever(site);
}

/** Lean's `ItemSite.host?` (`SiteView.host`). */
export const siteHost = (site: ItemSite): OccurrenceId | null => siteView(site).host;
/** Lean's `ItemSite.passive` (`SiteView.passive`). */
export const sitePassive = (site: ItemSite): boolean => siteView(site).passive;
/** Lean's `ItemSite.role` (`SiteView.role`). */
export const siteRole = (site: ItemSite): ActivationRole => siteView(site).role;

/** Lean's `ItemSite.mapHost`: the site with its host renamed by `rename`. */
export function siteMapHost(site: ItemSite, rename: (id: OccurrenceId) => OccurrenceId): ItemSite {
  switch (site.tag) {
    case ItemSiteTag.Boundary: return { tag: ItemSiteTag.Boundary, host: rename(site.host) };
    case ItemSiteTag.Arm: return { tag: ItemSiteTag.Arm, gateway: rename(site.gateway) };
    case ItemSiteTag.Timeout: return { tag: ItemSiteTag.Timeout, task: rename(site.task), listener: site.listener };
    case ItemSiteTag.Delivery: return { tag: ItemSiteTag.Delivery, host: rename(site.host) };
    case ItemSiteTag.Wait: case ItemSiteTag.Start: case ItemSiteTag.Job: case ItemSiteTag.Staged: return site;
  }
  return assertNever(site);
}

/** The site of what a begun occurrence waits on. */
export const waitSite: ItemSite = { tag: ItemSiteTag.Wait };

/**
 * One open interaction. `id.occurrence` is the occurrence it waits for, or a subscription's reservation; the public
 * identity is the occurrence's activation of `element`. `site` says why it stands there (`ItemSite`).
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
  readonly site: ItemSite;
}

/** Lean's `OpenItem.attachedTo`: the occurrence the item hangs on (`siteHost`). */
export function openItemAttachedTo(item: OpenItem): OccurrenceId | null {
  return siteHost(item.site);
}

/** Lean's `OpenItem.passive`: whether the item keeps no scope occurrence alive (`sitePassive`). */
export function openItemPassive(item: OpenItem): boolean {
  return sitePassive(item.site);
}

/**
 * Lean's `OpenItem.committedFlow`: the flow an open item's token is committed to, read off its kind: an `after` job's
 * (`JobPhaseView.flow`); `null` for any other item.
 */
export function openItemCommittedFlow(item: OpenItem): FlowId | null {
  const job = openKindView(item.kind).job;
  return job === undefined || job === null ? null : jobPhaseView(job.phase).flow;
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
