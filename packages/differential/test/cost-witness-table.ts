/**
 * The cost witnesses and their mutants as data (`cost-witness.test.ts`), read by the test, the probe program
 * (`cost-witness-run.ts`) and the loader (`cost-witness.ts`): no import of the kernel, so every reader may load it first.
 */

/** A witness: the mechanisms its probe exercises, the family sizes it asserts before its probe, and what its count is divided by. */
export type Witness = Readonly<{
  /** The mechanisms of DC21 (`docs/REWRITE-2-PROPOSAL.md`, the decision's text) whose work the probe's closure exercises. */
  mechanisms: readonly string[];
  /** The family sizes read from the state before the probe, each of which must hold at least N. */
  families: readonly string[];
  /**
   * What the count is divided by before the ratio is taken: nothing for a probe that creates and removes O(1) entries, and
   * the probe's committed micro-steps for the one whose closure creates N entries, where DC21's O((created + removed) ·
   * log S) is per entry and the whole count grows as N.
   */
  per: "probe" | "microStep";
  /** The family size N; the probe also runs at 2N. */
  n: number;
}>;

export const witnesses = {
  subtree: {
    mechanisms: [
      "range removal of scopes", "range removal of occurrences", "range removal of open items", "range removal of ordinals", "removal of variables",
      "idleness through busyCount",
    ],
    families: ["scopes", "occurrences", "openItems", "variables", "occurrenceOrdinals", "busyCount"],
    per: "probe", n: 1024,
  },
  held: { mechanisms: ["held index"], families: ["held", "scopes"], per: "probe", n: 2048 },
  parked: { mechanisms: ["range removal of parked arrivals"], families: ["parked", "scopes"], per: "probe", n: 1024 },
  record: { mechanisms: ["Multi-Instance record index"], families: ["multiInstances", "scopes"], per: "probe", n: 2048 },
  queue: { mechanisms: ["token queue"], families: [], per: "microStep", n: 1024 },
  called: { mechanisms: ["called-instance index", "activation index"], families: ["calledIn", "activations", "scopes"], per: "probe", n: 2048 },
  cleared: { mechanisms: ["removal of called instances"], families: ["instances", "scopes"], per: "probe", n: 2048 },
  attached: { mechanisms: ["item index"], families: ["attached", "openItems"], per: "probe", n: 1024 },
  items: { mechanisms: ["reference index"], families: ["refs", "openItems", "occurrences"], per: "probe", n: 1024 },
  frames: { mechanisms: ["frames outside the idle reports"], families: ["scopes", "openItems"], per: "probe", n: 1024 },
  release: { mechanisms: ["held release by owner"], families: ["scopes"], per: "probe", n: 2048 },
  ordered: { mechanisms: ["instance items by reference"], families: ["occurrences"], per: "probe", n: 2048 },
  rekind: { mechanisms: ["item rekinding by key"], families: ["openItems"], per: "probe", n: 1024 },
  elements: { mechanisms: ["element index"], families: ["elementItems", "openItems", "scopes"], per: "probe", n: 1024 },
  reach: { mechanisms: ["reach index"], families: ["reachPositions", "openItems"], per: "probe", n: 1024 },
  retained: { mechanisms: ["retained-record index"], families: ["retained"], per: "probe", n: 1024 },
} as const satisfies Record<string, Witness>;

export type WitnessId = keyof typeof witnesses;

/** One stretch of a built kernel module replaced, which must occur exactly once so a kernel change that moves it fails the load. */
export type Edit = Readonly<{ module: RegExp; from: string; to: string }>;

/** A mutant: the mechanism it breaks, the witness that must see it, and its edits of built kernel modules. */
export type Mutant = Readonly<{ mechanism: string; witness: WitnessId; edits: readonly Edit[] }>;

// guard-exception(16): harness: counts operations on the built TypeScript kernel and asserts no semantic answer
const dist = (path: string): RegExp => new RegExp(`/packages/kernel/dist/${path.replaceAll(".", "\\.")}$`, "u");

/** `from`, an expression of the built module, answered by `mutant` while the probe program has switched mutant `name` on. */
const answered = (name: string, module: string, from: string, mutant: string): Edit => (
  { module: dist(module), from, to: `(__cw.on(${JSON.stringify(name)}) ? (${mutant}) : (${from}))` });

/** The head of a `range.js` function followed by a guard that answers by a pass over the whole map when `__cw.rangeScan` selects the caller's key order. */
const rangeHead = (name: string, guard: string): Edit => (
  { module: dist("state/range.js"), from: `export function ${name}(map, anchor, inside, cmp) {`, to: `export function ${name}(map, anchor, inside, cmp) { if (__cw.rangeScan(cmp)) ${guard}` });
const wholeRange = [rangeHead("eraseRange", "return __cw.eraseWhole(map, inside);"), rangeHead("rangeKeys", "return __cw.keysWhole(map, inside);")];

const scopeRange = "inside.reduce((held, scope) => eraseRange(held, occurrenceAnchor(scope), (key) => occurrenceIdParts(key).scope === scope, compareOccurrenceId), slots.held)";
const keyedWithin = (family: string): string =>
  `rangeValues(state.slots.${family}, occurrenceAnchor(scope), (key) => atOrBelow(scope, occurrenceIdParts(key).scope), compareOccurrenceId)`;
const keyedWithinWhole = (family: string): string => `__cw.valuesWhere(state.slots.${family}, (key) => atOrBelow(scope, occurrenceIdParts(key).scope))`;

/** `itemKeysWithin`'s one key range of an element's set of open item keys. */
const itemKeysRange =
  "rangeKeys(items, { occurrence: occurrenceAnchor(scope), role: ItemRole.Wait, ordinal: 0 }, (key) => atOrBelow(scope, occurrenceIdParts(key.occurrence).scope), compareItemKey)";

export const mutants: Readonly<Record<string, Mutant>> = {
  range: { mechanism: "range removal of scopes, occurrences, open items and ordinals", witness: "subtree", edits: wholeRange },
  "range-scopes": { mechanism: "range removal of scopes", witness: "subtree", edits: wholeRange },
  "range-occurrences": { mechanism: "range removal of occurrences", witness: "subtree", edits: wholeRange },
  "range-items": { mechanism: "range removal of open items", witness: "subtree", edits: wholeRange },
  "range-ordinals": { mechanism: "range removal of ordinals", witness: "subtree", edits: wholeRange },
  "range-activations": { mechanism: "range removal of activation counters", witness: "called", edits: wholeRange },
  release: {
    mechanism: "held release by owner", witness: "release",
    edits: [answered("release", "step/release.js", "ownedBy(state, id).length > 0", "__cw.scanSome(state.scopes, (scope) => scope.occurrence === id)")],
  },
  ordered: {
    mechanism: "instance items by reference", witness: "ordered",
    edits: [answered("ordered", "step/commit.js",
      "orderedGet(state.refs, { processInstanceId: slot.processInstance, element: slot.element, activation: issue, role: ActivationRole.Element }, compareOccurrenceKey)",
      "__cw.findValue(state.occurrences, (candidate) => compareIssue(candidate.activation, issue) === 0)?.id")],
  },
  rekind: {
    mechanism: "item rekinding by key", witness: "rekind",
    edits: [answered("rekind", "state/summarized.js", "orderedModify(state.openItems, id, compareItemKey, (item) => ({ ...item, kind }))",
      "__cw.modifyWhole(state.openItems, id, compareItemKey, (item) => ({ ...item, kind }))")],
  },
  "cleared-instances": {
    mechanism: "removal of called instances", witness: "cleared",
    edits: [answered("cleared-instances", "state/slots.js",
      "nested.reduce((instances, child) => orderedErase(instances, child, compareScopeOccurrenceId), slots.instances)",
      "__cw.filterKeys(slots.instances, nested)")],
  },
  variables: {
    mechanism: "removal of variables", witness: "subtree",
    edits: [
      answered("variables", "state/removal.js", "nested.reduce((variables, within) => orderedErase(variables, within, compareScopeOccurrenceId), journalled.variables)",
        "__cw.filterKeys(journalled.variables, nested)"),
      answered("variables", "state/removal.js", "orderedErase(cleared.variables, scope, compareScopeOccurrenceId)", "__cw.filterKeys(cleared.variables, [scope])"),
    ],
  },
  busy: {
    mechanism: "idleness through busyCount", witness: "subtree",
    edits: [answered("busy", "state.js", "(orderedGet(state.busyCount, scope, compareScopeOccurrenceId) ?? 0) === 0", "(__cw.scanGet(state.busyCount, scope, compareScopeOccurrenceId) ?? 0) === 0")],
  },
  parked: {
    mechanism: "range removal of parked arrivals", witness: "parked",
    edits: [
      answered("parked", "state/slots.js", scopeRange.replaceAll("held", "parked"), "__cw.filterByScope(slots.parked, inside)"),
      answered("parked", "state/tree.js", keyedWithin("parked"), keyedWithinWhole("parked")),
    ],
  },
  held: {
    mechanism: "held index", witness: "held",
    edits: [
      answered("held", "state/slots.js", scopeRange, "__cw.filterByScope(slots.held, inside)"),
      answered("held", "state/tree.js", keyedWithin("held"), keyedWithinWhole("held")),
    ],
  },
  "multi-instance-records": {
    mechanism: "Multi-Instance record index", witness: "record",
    edits: [
      answered("multi-instance-records", "state/multi-instance-run.js", "orderedGet(runs, body, compareOccurrenceId)?.scope === scope",
        "__cw.scanGet(runs, body, compareOccurrenceId)?.scope === scope"),
      answered("multi-instance-records", "state/multi-instance-run.js", "orderedGet(runs, body, compareOccurrenceId)?.active",
        "__cw.scanGet(runs, body, compareOccurrenceId)?.active"),
    ],
  },
  queue: {
    mechanism: "token queue", witness: "queue",
    edits: [answered("queue", "step/order.js", "newest ? orderedMaxKey(places) : orderedMinKey(places)", "__cw.scanEnd(places, newest)")],
  },
  called: {
    mechanism: "called-instance index", witness: "called",
    edits: [
      answered("called", "step/commit.js", "sameInstanceName(name, state.instanceId) || orderedGetD(state.calledIn, name, compareInstanceName, 0) !== 0",
        "sameInstanceName(name, state.instanceId) || __cw.scanGetD(state.calledIn, name, compareInstanceName, 0) !== 0"),
    ],
  },
  activations: {
    mechanism: "activation index", witness: "called",
    edits: [answered("activations", "state.js", "orderedGet(state.activations, slot, compareActivationSlot) ?? 0", "__cw.scanGet(state.activations, slot, compareActivationSlot) ?? 0")],
  },
  attached: {
    mechanism: "item index", witness: "attached",
    edits: [answered("attached", "state/busy.js", "orderedEntries(orderedGet(index, key, cmp) ?? null)", "orderedEntries(__cw.scanGet(index, key, cmp) ?? null)")],
  },
  elements: {
    mechanism: "element index", witness: "elements",
    edits: [answered("elements", "state/tree.js", itemKeysRange, "__cw.keysWhole(items, (key) => atOrBelow(scope, occurrenceIdParts(key.occurrence).scope))")],
  },
  frames: {
    mechanism: "frames outside the idle reports", witness: "frames",
    edits: [answered("frames", "step/idle.js", "orderedEntries(state.idleSeed).map(([scope]) => scope)", "__cw.keysWhole(state.scopes, () => true)")],
  },
  reach: {
    mechanism: "reach index", witness: "reach",
    edits: [answered("reach", "feature/flow/reach.js", "reachKeys(state.reachIn, scope)", "__cw.reachKeysWhole(state, scope)")],
  },
  "retained-completed": {
    mechanism: "retained-record index", witness: "retained",
    edits: [answered("retained-completed", "feature/compensation.js", "compensationsRetainedWithin(compensation, [owned.id])",
      "__cw.selectByScope(compensation.retained, [owned.id])")],
  },
  "retained-clear": {
    mechanism: "retained-record index", witness: "retained",
    edits: [answered("retained-clear", "state/slots.js", "compensationsDropRetainedIn(compensationsDropScopes(slots.compensation, inside), nested)",
      "{ ...compensationsDropScopes(slots.compensation, inside), retained: __cw.filterByScope(slots.compensation.retained, nested) }")],
  },
  "retained-leave": {
    mechanism: "retained-record index", witness: "retained",
    edits: [answered("retained-leave", "state/removal.js", "compensationsDropRetainedIn(cleared.slots.compensation, [scope])",
      "{ ...cleared.slots.compensation, retained: __cw.filterByScope(cleared.slots.compensation.retained, [scope]) }")],
  },
  refs: {
    mechanism: "reference index", witness: "items",
    edits: [answered("refs", "hooks.js",
      "orderedGet(state.refs, { processInstanceId: ref.processInstanceId, element, activation: ref.activation, role: spelledRole(ref) }, compareOccurrenceKey)",
      "__cw.scanGet(state.refs, { processInstanceId: ref.processInstanceId, element, activation: ref.activation, role: spelledRole(ref) }, compareOccurrenceKey)")],
  },
};
