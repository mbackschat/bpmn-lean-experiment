/**
 * The whole-family answers the cost-witness mutants (`cost-witness-table.ts`) give in place of a kernel lookup: each
 * reads the family by a pass over every entry, through the counting `map.js`, so the pass counts as the work it is. The
 * loader imports this module into each edited kernel module as `__cw`; the probe program switches one mutant on at a time
 * (`activate`), and every edited expression answers as the kernel does until its mutant is on.
 */
import type { State } from "../../kernel/src/state.ts";
import type * as RealMap from "../../kernel/src/state/map.ts";
import type * as RealRename from "../../kernel/src/state/rename.ts";

// This module's parent is not the counting substitute, so the loader resolves this import to the counting module.
// guard-exception(16): harness: counts operations on the built TypeScript kernel and asserts no semantic answer
const map = await import(new URL("./state/map.js", import.meta.resolve("@bpmn-lean/kernel")).href) as typeof RealMap;

let rename: typeof RealRename | null = null;

/**
 * Load the kernel's recount of the reach index, which a mutant reads in place of the index; its own import of `map.js`
 * resolves to the counting module too, so the recount counts as the pass it is. Not at the top level: `state/rename.js`
 * imports the modules some witnesses edit, which import this one, and a top-level wait on it never settles (node exits
 * with 13, 2026-12-06). The probe program calls it once the kernel has loaded.
 */
export async function loadRecount(): Promise<void> {
  // guard-exception(16): harness: counts operations on the built TypeScript kernel and asserts no semantic answer
  rename = await import(new URL("./state/rename.js", import.meta.resolve("@bpmn-lean/kernel")).href) as typeof RealRename;
}

let active = "";

/** Switch the mutant `name` on, and every other off; `""` is the real kernel. */
export function activate(name: string): void {
  active = name;
}

/** Whether the mutant `name` is on. */
export function on(name: string): boolean {
  return active === name;
}

/** The comparator names whose key order each range mutant breaks (`range` is every one). */
const rangeOrders: Readonly<Record<string, readonly string[]>> = {
  range: [], "range-scopes": ["compareScopeOccurrenceId"], "range-occurrences": ["compareOccurrenceId"], "range-items": ["compareItemKey"],
  "range-ordinals": ["compareScopeSlot"], "range-activations": ["compareActivationSlot"],
};

/**
 * Whether a range mutant is on and applies to the key order `cmp`: by the comparator's name, so a renamed comparator
 * leaves its mutant without effect and its witness reports it.
 */
export function rangeScan(cmp: (left: never, right: never) => number): boolean {
  const orders = rangeOrders[active];
  return orders !== undefined && (orders.length === 0 || orders.includes(cmp.name));
}

/** `eraseRange`'s answer: `entries` without every key `inside` selects, tested one by one. */
export function eraseWhole<K, V>(entries: RealMap.OrderedMap<K, V>, inside: (key: K) => boolean): RealMap.OrderedMap<K, V> {
  return map.orderedFilter(entries, (_value, key) => !inside(key));
}

/** `rangeKeys`' answer: the keys `inside` selects, in key order, read off the whole list view. */
export function keysWhole<K, V>(entries: RealMap.OrderedMap<K, V>, inside: (key: K) => boolean): K[] {
  return map.orderedEntries(entries).filter(([key]) => inside(key)).map(([key]) => key);
}

/** `orderedGet`, found by testing every key. */
export function scanGet<K, V>(entries: RealMap.OrderedMap<K, V>, key: K, cmp: (left: K, right: K) => number): V | undefined {
  return map.orderedSelect(entries, (_value, found) => cmp(found, key) === 0)[0];
}

/** `orderedGetD`, found by testing every key. */
export function scanGetD<K, V>(entries: RealMap.OrderedMap<K, V>, key: K, cmp: (left: K, right: K) => number, fallback: V): V {
  return scanGet(entries, key, cmp) ?? fallback;
}

/** `orderedMinKey` or `orderedMaxKey`, read off the map's whole list view. */
export function scanEnd<K, V>(entries: RealMap.OrderedMap<K, V>, newest: boolean): K | undefined {
  const all = map.orderedEntries(entries);
  return (newest ? all.at(-1) : all[0])?.[0];
}

/** Whether some value satisfies `test`, asked of every value. */
export function scanSome<K, V>(entries: RealMap.OrderedMap<K, V>, test: (value: V) => boolean): boolean {
  return map.orderedCount(entries, (_key, value) => test(value)) > 0;
}

/** `entries` without those whose `scope` is one of `inside`: the filter of every entry that a key range replaced. */
export function filterByScope<K, V extends { readonly scope: string }>(entries: RealMap.OrderedMap<K, V>, inside: readonly string[]): RealMap.OrderedMap<K, V> {
  return map.orderedFilter(entries, (value) => !inside.includes(value.scope));
}

/** The values whose `scope` is one of `inside`, in key order, every entry visited: the filter an index lookup replaced. */
export function selectByScope<K, V extends { readonly scope: string }>(entries: RealMap.OrderedMap<K, V>, inside: readonly string[]): V[] {
  return map.orderedSelect(entries, (value) => inside.includes(value.scope));
}

/** `entries` without the keys `gone` names: the filter of every entry that per-key erases replaced. */
export function filterKeys<K, V>(entries: RealMap.OrderedMap<K, V>, gone: readonly K[]): RealMap.OrderedMap<K, V> {
  return map.orderedFilter(entries, (_value, key) => !gone.includes(key));
}

/** `entries` with the value under `key` changed, every value visited: the map over the whole family a keyed write replaced. */
export function modifyWhole<K, V>(entries: RealMap.OrderedMap<K, V>, key: K, cmp: (left: K, right: K) => number, change: (value: V) => V): RealMap.OrderedMap<K, V> {
  return map.orderedMapValues(entries, (value, at) => (cmp(key, at) === 0 ? change(value) : value));
}

/** The first value `test` selects, asked of the values in key order until one does: the pass a keyed lookup replaced. */
export function findValue<K, V>(entries: RealMap.OrderedMap<K, V>, test: (value: V) => boolean): V | undefined {
  return map.orderedFind(entries, test);
}

/** The values whose keys `inside` selects, in key order, read off the whole list view: `rangeValues`' answer. */
export function valuesWhere<K, V>(entries: RealMap.OrderedMap<K, V>, inside: (key: K) => boolean): V[] {
  return map.orderedEntries(entries).filter(([key]) => inside(key)).map(([, value]) => value);
}

/**
 * `reachKeys`' answer: the keys of the positions `scope` holds, recounted from every token, open item, scope occurrence,
 * parked arrival and held occurrence of the state (`reachEntries`), as the kernel read them before the reach index.
 */
export function reachKeysWhole(state: State, scope: string): string[] {
  if (rename === null) throw new Error("the cost-witness scan module's recount is not loaded: call loadRecount first");
  return [...new Set(rename.reachEntries(state).filter(([at]) => at === scope).map(([, key]) => key))].sort();
}
