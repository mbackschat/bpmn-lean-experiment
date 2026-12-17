/**
 * The checked-cache build's check (KD7, KD8): every DC29 index row of `Kernel/Laws/State/Fields.lean`
 * is recomputed from the content it summarizes and compared entry by entry. At every micro-step (the `written` hook,
 * which `conclude` calls once per micro-step) the check is incremental: the index's change since the previous
 * observation must equal the change of its content's projection, both read off a structural delta of the two states
 * that skips every subtree and array the two share by reference, so a dropped erase in a removal writer fails at the
 * micro-step that made it. At every commit, and at every input's starting state, the whole index is compared with the
 * whole projection. A row names only its Lean field, its TypeScript path, the projection that states its coherence law
 * and how its entries flatten to weighted tuples; the structural delta reads no family list, only each ordered map's key
 * order by its field path (`keyOrders`).
 */
import type { MultiInstanceRun, ParkedPlace, State, UnitKey } from "../../kernel/src/state.ts";
import { busy, rename, state as kernel, slots, types } from "./checked-cache-kernel.ts";

type Weights = Map<string, number>;

/** How the keys of one ordered map compare. */
type Order = (x: unknown, y: unknown) => number;

const by = <K>(compare: (x: K, y: K) => number): Order => compare as Order;

/**
 * The key order of every ordered map of a state, by its field path (`slots.compensation.runs`), a path ending in `[]`
 * naming the maps the entries of the map at the path before it hold: the comparator its writers insert with. Never
 * inferred from a key's shape, since a variable name and a scope key are both strings and a shape test would compare a
 * name as a scope key. `fieldTableGaps` names a map without an entry, and the delta throws on one it meets.
 */
export const keyOrders: Readonly<Record<string, Order>> = {
  scopes: by(kernel.compareScopeOccurrenceId),
  occurrences: by(kernel.compareOccurrenceId),
  queuedTokens: by(kernel.compareUnitKey),
  variables: by(kernel.compareScopeOccurrenceId),
  "variables[]": by(types.compareStrings),
  openItems: by(kernel.compareItemKey),
  itemOrdinals: by(kernel.compareOccurrenceId),
  scopeOrdinals: by(kernel.compareScopeSlot),
  occurrenceOrdinals: by(kernel.compareScopeSlot),
  activations: by(kernel.compareActivationSlot),
  issued: by(kernel.compareIssue),
  queuedSignals: by(kernel.compareUnitKey),
  outboxes: by(kernel.compareUnitKey),
  transitions: by(kernel.compareUnitKey),
  offerRounds: by(kernel.compareUnitKey),
  busyCount: by(kernel.compareScopeOccurrenceId),
  idled: by(kernel.compareUnitKey),
  "idled[]": by(kernel.compareScopeOccurrenceId),
  idleSeed: by(kernel.compareScopeOccurrenceId),
  tokensIn: by(kernel.compareScopeOccurrenceId),
  "tokensIn[]": by(kernel.compareUnitKey),
  owners: by(kernel.compareOccurrenceId),
  "owners[]": by(kernel.compareScopeOccurrenceId),
  attached: by(kernel.compareOccurrenceId),
  "attached[]": by(kernel.compareItemKey),
  elements: by(types.compareStrings),
  "elements[]": by(kernel.compareItemKey),
  reachIn: by(kernel.compareScopeOccurrenceId),
  "reachIn[]": by(types.compareStrings),
  calledIn: by(kernel.compareInstanceName),
  leftInstances: by(kernel.compareInstanceName),
  refs: by(kernel.compareOccurrenceKey),
  "slots.parked": by(kernel.compareOccurrenceId),
  "slots.parkedIndex": by(kernel.compareParkedPlace),
  "slots.parkedBy": by(kernel.compareUnitKey),
  "slots.held": by(kernel.compareOccurrenceId),
  "slots.multiInstances": by(kernel.compareOccurrenceId),
  "slots.touchedBodies": by(kernel.compareOccurrenceId),
  "slots.instances": by(kernel.compareScopeOccurrenceId),
  "slots.compensation.retained": by(kernel.compareIssue),
  "slots.compensation.runs": by(slots.compareRunKey),
  "slots.compensation.holders": by(kernel.compareScopeOccurrenceId),
  "slots.compensation.holders[]": by(slots.compareRunKey),
  "slots.compensation.resumes": by(kernel.compareScopeOccurrenceId),
  "slots.compensation.resumes[]": by(types.compareStrings),
  "slots.compensation.triggers": by(kernel.compareInstanceName),
  "slots.compensation.touchedRuns": by(slots.compareRunKey),
  "slots.compensation.touchedRetained": by(kernel.compareIssue),
  "slots.compensation.retainedIn": by(kernel.compareScopeOccurrenceId),
  "slots.compensation.retainedIn[]": by(kernel.compareIssue),
};

function keyOrderAt(path: string): Order {
  const order = keyOrders[path];
  if (order === undefined) throw new TypeError(`no key order for the ordered map at ${path === "" ? "the state" : path}`);
  return order;
}

/** An `OrderedMap` node of `state/map.ts`. */
type Node = { key: unknown; value: unknown; left: Node | null; right: Node | null; height: number; size: number };

const isNode = (value: unknown): value is Node => value !== null && typeof value === "object" && !Array.isArray(value) &&
  "key" in value && "left" in value && "right" in value && "height" in value && "size" in value;

const isPlain = (value: unknown): value is Record<string, unknown> =>
  value !== null && typeof value === "object" && !Array.isArray(value) && !isNode(value);

/**
 * A plain record that holds a container directly in some field: the State and its slot, compensation and draft records.
 * Not recursive: a unit key's parent chain is as deep as its causal chain, so a recursive test cost O(depth) per field.
 */
const isStruct = (value: unknown): value is Record<string, unknown> =>
  isPlain(value) && Object.values(value).some((field) => Array.isArray(field) || isNode(field));

function balancedOf(entries: readonly (readonly [unknown, unknown])[], from = 0, to = entries.length): Node | null {
  if (from >= to) return null;
  const middle = (from + to) >> 1;
  const left = balancedOf(entries, from, middle);
  const right = balancedOf(entries, middle + 1, to);
  const [key, value] = entries[middle]!;
  return { key, value, left, right, height: Math.max(left?.height ?? 0, right?.height ?? 0) + 1, size: to - from };
}

function emptyLike(value: unknown): unknown {
  if (Array.isArray(value)) return [];
  if (isNode(value)) return null;
  if (isStruct(value)) return Object.fromEntries(Object.entries(value).map(([name, field]) => [name, emptyLike(field)]));
  return value;
}

type Item = { tree: Node } | { entry: readonly [unknown, unknown] };

/**
 * The entries of two ordered maps that differ, by an in-order merge that skips a subtree both share by reference:
 * subtrees are expanded, the taller first, until the heads match or are single entries, which merge by key. Keys are
 * compared by `same` (a shared key object or equal text) and order by the merge position; the maps are in one key order.
 */
function treeDelta(a: Node | null, b: Node | null, order: (x: unknown, y: unknown) => number):
  { added: (readonly [unknown, unknown])[]; removed: (readonly [unknown, unknown])[]; paired: (readonly [unknown, unknown, unknown])[] } {
  const added: (readonly [unknown, unknown])[] = [], removed: (readonly [unknown, unknown])[] = [], paired: (readonly [unknown, unknown, unknown])[] = [];
  const left: Item[] = a === null ? [] : [{ tree: a }];
  const right: Item[] = b === null ? [] : [{ tree: b }];
  const expand = (stack: Item[]): void => {
    const top = stack.pop() as { tree: Node };
    if (top.tree.right !== null) stack.push({ tree: top.tree.right });
    stack.push({ entry: [top.tree.key, top.tree.value] });
    if (top.tree.left !== null) stack.push({ tree: top.tree.left });
  };
  for (;;) {
    const x = left.at(-1), y = right.at(-1);
    if (x === undefined && y === undefined) break;
    if (x === undefined) { if ("tree" in y!) expand(right); else { added.push(y!.entry); right.pop(); } continue; }
    if (y === undefined) { if ("tree" in x) expand(left); else { removed.push(x.entry); left.pop(); } continue; }
    if ("tree" in x && "tree" in y) {
      if (x.tree === y.tree) { left.pop(); right.pop(); continue; }
      if (x.tree.height >= y.tree.height) expand(left); else expand(right);
      continue;
    }
    if ("tree" in x) { expand(left); continue; }
    if ("tree" in y) { expand(right); continue; }
    const relation = order(x.entry[0], y.entry[0]);
    if (relation === 0) {
      left.pop(); right.pop();
      if (x.entry[1] !== y.entry[1]) paired.push([y.entry[0], x.entry[1], y.entry[1]]);
    } else if (relation < 0) { removed.push(x.entry); left.pop(); } else { added.push(y.entry); right.pop(); }
  }
  return { added, removed, paired };
}

/** A unit key: its depth and fingerprint, then its root and spine. */
const isUnitKey = (key: unknown): key is UnitKey => isPlain(key) && "fingerprint" in key && "depth" in key;

/** A total text of a key, so the flattened tuples compare keys by content. */
function keyText(key: unknown): string {
  if (typeof key === "string" || typeof key === "number") return String(key);
  if (isUnitKey(key)) {
    // A unit key's path is as long as its causal chain, so its full text would make each read O(depth); its depth and
    // 64-bit fingerprint name it up to a fingerprint collision, which the check accepts.
    return `${JSON.stringify(key.root)}/${String(key.depth)}/${String(key.fingerprint)}`;
  }
  return JSON.stringify(key);
}

/**
 * The structural delta of two values of one field: what `b` holds that `a` does not (`added`) and the reverse
 * (`removed`), each of the field's own shape, so a row's projection reads them as states. Shared references contribute
 * nothing; two values under one key of an ordered map that both are containers contribute their own delta. `path` is
 * the field path of `a` and `b` in the state, which names an ordered map's key order (`keyOrders`).
 */
export function delta(a: unknown, b: unknown, path = ""): { added: unknown; removed: unknown } {
  if (a === b) return { added: emptyLike(b), removed: emptyLike(a) };
  if (Array.isArray(a) && Array.isArray(b)) {
    const counts = new Map<unknown, number>();
    for (const element of a) counts.set(element, (counts.get(element) ?? 0) + 1);
    const added: unknown[] = [];
    for (const element of b) {
      const left = counts.get(element) ?? 0;
      if (left > 0) counts.set(element, left - 1); else added.push(element);
    }
    const removed: unknown[] = [];
    for (const element of a) {
      const left = counts.get(element) ?? 0;
      if (left > 0) { removed.push(element); counts.set(element, left - 1); }
    }
    return { added, removed };
  }
  if ((a === null || isNode(a)) && (b === null || isNode(b))) {
    const order = keyOrderAt(path);
    const { added, removed, paired } = treeDelta(a, b, order);
    const addedEntries = [...added], removedEntries = [...removed];
    for (const [key, before, after] of paired) {
      if ((Array.isArray(before) || isNode(before)) && (Array.isArray(after) || isNode(after))) {
        const inner = delta(before, after, `${path}[]`);
        addedEntries.push([key, inner.added]);
        removedEntries.push([key, inner.removed]);
      } else { addedEntries.push([key, after]); removedEntries.push([key, before]); }
    }
    const byKey = (x: readonly [unknown, unknown], y: readonly [unknown, unknown]): number => order(x[0], y[0]);
    return { added: balancedOf(addedEntries.sort(byKey)), removed: balancedOf(removedEntries.sort(byKey)) };
  }
  if (isStruct(a) && isStruct(b)) {
    const added: Record<string, unknown> = {}, removed: Record<string, unknown> = {};
    for (const name of new Set([...Object.keys(a), ...Object.keys(b)])) {
      const part = delta(a[name], b[name], path === "" ? name : `${path}.${name}`);
      added[name] = part.added;
      removed[name] = part.removed;
    }
    return { added, removed };
  }
  return { added: b, removed: a };
}

const entriesOf = (map: unknown): readonly (readonly [unknown, unknown])[] => kernel.orderedEntries(map as never) as never;

const add = (weights: Weights, key: string, weight: number): void => {
  const next = (weights.get(key) ?? 0) + weight;
  if (next === 0) weights.delete(key); else weights.set(key, next);
};

/** One index row: the Lean field it pairs, its TypeScript path, its law as a projection of content, and its entries. */
export type IndexRow = Readonly<{
  lean: string;
  read: (state: State) => unknown;
  /** The weighted tuples the index holds. */
  index: (value: unknown) => Weights;
  /**
   * The weighted tuples the content of `state` says the index holds: the row's coherence law. `state` may be a part of
   * the state `whole`, a step's structural delta, whose entries a row reads in `whole` where an entry's tuple reads more
   * of the state than the entry itself.
   */
  law: (state: State, whole: State) => Weights;
}>;

const busyWeights = (count: unknown): Weights => {
  const weights: Weights = new Map();
  for (const [scope, n] of entriesOf(count)) add(weights, keyText(scope), n as number);
  return weights;
};

const reachWeights = (outer: unknown): Weights => {
  const weights: Weights = new Map();
  for (const [scope, inner] of entriesOf(outer)) for (const [key, n] of entriesOf(inner)) add(weights, `${keyText(scope)}|${keyText(key)}`, n as number);
  return weights;
};

/** A map from a key to one value as tuples of the key and the value. */
const entryWeights = (index: unknown): Weights => {
  const weights: Weights = new Map();
  for (const [key, value] of entriesOf(index)) add(weights, `${keyText(key)}|${keyText(value)}`, 1);
  return weights;
};

const pairWeights = (outer: unknown): Weights => {
  const weights: Weights = new Map();
  for (const [key, inner] of entriesOf(outer)) {
    const members = Array.isArray(inner) ? inner : entriesOf(inner).map(([member]) => member);
    for (const member of members) add(weights, `${keyText(key)}|${keyText(member)}`, 1);
  }
  return weights;
};

/** The weighted tuples `tuples` reads off each Multi-Instance run of `runs`. */
const runWeights = (runs: unknown, tuples: (run: MultiInstanceRun) => readonly (readonly [string, number])[]): Weights => {
  const weights: Weights = new Map();
  for (const [, run] of entriesOf(runs)) for (const [key, weight] of tuples(run as MultiInstanceRun)) add(weights, key, weight);
  return weights;
};

/** A run's running-scope index as tuples of its body occurrence, scope occurrence and each item running there. */
const activeTuples = (body: unknown, active: unknown): (readonly [string, number])[] =>
  entriesOf(active).flatMap(([scope, items]) => entriesOf(items).map(([item]) => [`${keyText(body)}|${keyText(scope)}|${keyText(item)}`, 1] as const));

/**
 * A parking order place as a tuple of its arrival, flow and tie without the tie's unit: the unit is the issuing unit of
 * the occurrence's fresh issue, which the occurrence key names, and a micro-step's delta need not hold that issue's
 * entry in the issue table, so the law reads no unit (`placesOfParked`).
 */
const placeText = (place: ParkedPlace): string =>
  `${keyText(place.occurrence)}|${place.flow}|${String(place.tie.tag)}|${String(place.tie.rank)}|${String(place.tie.number)}`;

const placeWeights = (index: unknown): Weights => {
  const weights: Weights = new Map();
  for (const [place] of entriesOf(index)) add(weights, placeText(place as ParkedPlace), 1);
  return weights;
};

/** The places the parked arrivals of `state` take in the parking order index, each at rank 0 (DC14 revised). */
const placesOfParked = (state: State): Weights => {
  const weights: Weights = new Map();
  for (const waiting of kernel.parkedList(state.slots.parked)) {
    add(weights, placeText(kernel.placeOfArrival(0, waiting.occurrence, waiting.flow, () => kernel.seedUnit)), 1);
  }
  return weights;
};

/**
 * The rows, by the Lean field of each `.index` row of `Kernel/Laws/State/Fields.lean`. `fieldTableGaps` fails a Lean
 * index row without one here.
 */
export const indexRows: readonly IndexRow[] = [
  {
    lean: "Kernel.State.busyCount", read: (state) => state.busyCount, index: busyWeights,
    law: (state) => busyWeights(kernel.busyMark(null, rename.busyEntries(state))),
  },
  {
    lean: "Kernel.State.offerRounds", read: (state) => state.offerRounds, index: busyWeights,
    law: (state) => {
      const weights: Weights = new Map();
      for (const [unit] of entriesOf(state.transitions)) {
        const base = kernel.offerBase(unit as UnitKey);
        if (base !== null) add(weights, keyText(base), 1);
      }
      return weights;
    },
  },
  {
    lean: "Kernel.State.reachIn", read: (state) => state.reachIn, index: reachWeights,
    law: (state) => reachWeights(kernel.reachMark(null, rename.reachEntries(state))),
  },
  {
    lean: "Kernel.FeatureSlots.parkedIndex", read: (state) => state.slots.parkedIndex, index: placeWeights, law: placesOfParked,
  },
  {
    lean: "Kernel.State.calledIn", read: (state) => state.calledIn, index: busyWeights,
    law: (state) => busyWeights(busy.countMark(null, busy.calledNames(kernel.scopeList(state.scopes)), kernel.compareInstanceName)),
  },
  {
    lean: "Kernel.State.tokensIn", read: (state) => state.tokensIn, index: pairWeights,
    law: (state) => {
      const weights: Weights = new Map();
      for (const [unit, token] of entriesOf(state.queuedTokens)) add(weights, `${keyText((token as { scope: string }).scope)}|${keyText(unit)}`, 1);
      return weights;
    },
  },
  {
    lean: "Kernel.State.owners", read: (state) => state.owners, index: pairWeights,
    law: (state) => {
      const weights: Weights = new Map();
      for (const [scope, entry] of entriesOf(state.scopes)) {
        const owner = (entry as { occurrence: unknown }).occurrence;
        if (owner !== null) add(weights, `${keyText(owner)}|${keyText(scope)}`, 1);
      }
      return weights;
    },
  },
  {
    lean: "Kernel.State.attached", read: (state) => state.attached, index: pairWeights,
    law: (state) => {
      const weights: Weights = new Map();
      for (const [key, item] of entriesOf(state.openItems)) {
        const site = (item as { site: { host?: unknown; gateway?: unknown } }).site;
        const host = site.host ?? site.gateway ?? null;
        if (host !== null) add(weights, `${keyText(host)}|${keyText(key)}`, 1);
      }
      return weights;
    },
  },
  {
    lean: "Kernel.State.elements", read: (state) => state.elements, index: pairWeights,
    law: (state) => {
      const weights: Weights = new Map();
      for (const [key, item] of entriesOf(state.openItems)) {
        add(weights, `${keyText((item as { element: unknown }).element)}|${keyText(key)}`, 1);
      }
      return weights;
    },
  },
  {
    // An occurrence's key reads its process instance off the scope occurrences (`keyOf`), which a step's delta holds
    // only where they changed, so the key is read in the whole state the occurrence stands in. A key that changes while
    // its record does not is outside the delta; Lean proves no micro-step changes one (`Laws.State.RefsIndexed.frame`).
    lean: "Kernel.State.refs", read: (state) => state.refs, index: entryWeights,
    law: (state, whole) => {
      const weights: Weights = new Map();
      for (const occurrence of kernel.occurrenceList(state.occurrences)) {
        add(weights, `${keyText(kernel.keyOf(whole, occurrence))}|${keyText(occurrence.id)}`, 1);
      }
      return weights;
    },
  },
  {
    lean: "Kernel.MultiInstanceRecord.begun", read: (state) => state.slots.multiInstances,
    index: (runs) => runWeights(runs, (run) => [[keyText(run.occurrence), run.begun]]),
    law: (state) => runWeights(state.slots.multiInstances, (run) => [[keyText(run.occurrence), kernel.runIndexes(kernel.iterationList(run)).begun]]),
  },
  {
    lean: "Kernel.MultiInstanceRecord.completed", read: (state) => state.slots.multiInstances,
    index: (runs) => runWeights(runs, (run) => [[keyText(run.occurrence), run.completed]]),
    law: (state) => runWeights(state.slots.multiInstances, (run) => [[keyText(run.occurrence), kernel.runIndexes(kernel.iterationList(run)).completed]]),
  },
  {
    lean: "Kernel.MultiInstanceRecord.terminated", read: (state) => state.slots.multiInstances,
    index: (runs) => runWeights(runs, (run) => [[keyText(run.occurrence), run.terminated]]),
    law: (state) => runWeights(state.slots.multiInstances, (run) => [[keyText(run.occurrence), kernel.runIndexes(kernel.iterationList(run)).terminated]]),
  },
  {
    lean: "Kernel.MultiInstanceRecord.active", read: (state) => state.slots.multiInstances,
    index: (runs) => runWeights(runs, (run) => activeTuples(run.occurrence, run.active)),
    law: (state) => runWeights(state.slots.multiInstances, (run) => activeTuples(run.occurrence, kernel.runIndexes(kernel.iterationList(run)).active)),
  },
  {
    lean: "Kernel.Compensations.holders", read: (state) => state.slots.compensation.holders, index: pairWeights,
    law: (state) => pairWeights(kernel.holdersOf(state.slots.compensation.runs)),
  },
  {
    lean: "Kernel.Compensations.retainedIn", read: (state) => state.slots.compensation.retainedIn, index: pairWeights,
    law: (state) => pairWeights(kernel.retainedOf(state.slots.compensation.retained)),
  },
  {
    lean: "Kernel.Compensations.resumes", read: (state) => state.slots.compensation.resumes, index: reachWeights,
    law: (state) => reachWeights(kernel.resumesOf(state.slots.compensation.runs)),
  },
  {
    lean: "Kernel.Compensations.triggers", read: (state) => state.slots.compensation.triggers, index: busyWeights,
    law: (state) => busyWeights(slots.runTriggersOf(state.slots.compensation.runs)),
  },
];

const minus = (left: Weights, right: Weights): Weights => {
  const out: Weights = new Map(left);
  for (const [key, weight] of right) add(out, key, -weight);
  return out;
};

const differing = (left: Weights, right: Weights): string[] => {
  const diff = minus(left, right);
  return [...diff].slice(0, 3).map(([key, weight]) => `${key}:${String(weight)}`);
};

export type Violation = Readonly<{ row: string; at: "micro-step" | "quiescent" | "commit" | "start"; detail: readonly string[] }>;

/** Every row's whole index against its whole law. */
export function checkWhole(state: State, at: Violation["at"]): Violation[] {
  return indexRows.flatMap((row) => {
    const detail = differing(row.index(row.read(state)), row.law(state, state));
    return detail.length === 0 ? [] : [{ row: row.lean, at, detail }];
  });
}

/**
 * Lean's `Laws.State.ReachReported` over the change from `before` to `after` (DC21): at every scope occurrence where
 * `before` parks an arrival, the reach entries and the records of the occurrences parked there stand as they were, or
 * `after` reports the scope occurrence (`reporting`) or an arrival parked or taken off there (`slots.parkedBy`), under
 * any unit, as the closure's offer record reads every unit's reports.
 */
export function reportViolations(before: State, after: State): Violation[] {
  const waiting = kernel.parkedList(before.slots.parked);
  if (waiting.length === 0) return [];
  const reported = new Set<string>();
  for (let list = after.reporting; list !== null; list = list.rest) reported.add(keyText(list.scope));
  for (const [, arrivals] of entriesOf(after.slots.parkedBy)) {
    for (const arrival of arrivals as readonly { occurrence: Parameters<typeof kernel.occurrenceIdParts>[0] }[]) {
      reported.add(keyText(kernel.occurrenceIdParts(arrival.occurrence).scope));
    }
  }
  const reach = (state: State): Map<string, string> =>
    new Map(entriesOf(state.reachIn).map(([scope, keys]) => [keyText(scope), JSON.stringify(entriesOf(keys))]));
  const records = (state: State): Map<string, string> =>
    new Map(entriesOf(state.occurrences).map(([id, record]) => [keyText(id), JSON.stringify(record)]));
  const [reachBefore, reachAfter, recordsBefore, recordsAfter] = [reach(before), reach(after), records(before), records(after)];
  const changed = new Set<string>();
  for (const arrival of waiting) {
    const scope = keyText(kernel.occurrenceIdParts(arrival.occurrence).scope);
    const id = keyText(arrival.occurrence);
    if (reachBefore.get(scope) !== reachAfter.get(scope) || recordsBefore.get(id) !== recordsAfter.get(id)) changed.add(scope);
  }
  const unreported = [...changed].filter((scope) => !reported.has(scope));
  return unreported.length === 0 ? [] : [{ row: "Kernel.State.reporting", at: "micro-step", detail: unreported.slice(0, 3) }];
}

/**
 * Every row's change from `before` to `after` against the change of its law, both read off the structural delta, each
 * ordered map merged in its field's key order (`keyOrders`), and the reach reports against what changed
 * (`reportViolations`).
 */
export function checkStep(before: State, after: State): Violation[] {
  const { added, removed } = delta(before, after) as { added: State; removed: State };
  return [...indexRows.flatMap((row) => {
    const indexChange = minus(row.index(row.read(added)), row.index(row.read(removed)));
    const lawChange = minus(row.law(added, after), row.law(removed, before));
    const detail = differing(indexChange, lawChange);
    return detail.length === 0 ? [] : [{ row: row.lean, at: "micro-step" as const, detail }];
  }), ...reportViolations(before, after)];
}

/**
 * The TypeScript fields whose Lean field has another name: the maps the TypeScript kernel keeps under their Lean list
 * view's name (T75). Every other field pairs by its own name.
 */
const leanNames: Readonly<Record<string, string>> = {
  "Kernel.State.scopes": "Kernel.State.scopeMap",
  "Kernel.State.occurrences": "Kernel.State.occurrenceMap",
  "Kernel.State.idleSeed": "Kernel.State.idled",
  "Kernel.FeatureSlots.parked": "Kernel.FeatureSlots.parkedMap",
  "Kernel.FeatureSlots.held": "Kernel.FeatureSlots.heldMap",
  "Kernel.FeatureSlots.multiInstances": "Kernel.FeatureSlots.multiInstanceMap",
  "Kernel.Compensations.runs": "Kernel.Compensations.runMap",
};

/**
 * The structural guard against a mirror enumeration: every field of a TypeScript state (`state`, its feature slots and
 * its compensation data) has a row in the Lean field table `fieldsLean` (the text of `Kernel/Laws/State/Fields.lean`),
 * and every Lean index row has a row in `indexRows`. Every ordered map `state` holds, and every map an entry of one
 * holds, has a key order in `keyOrders`, and every key order names a field. A new index or map in either kernel that
 * the check does not cover fails here, not silently.
 */
export function fieldTableGaps(state: State, fieldsLean: string): string[] {
  const rows = new Set([...fieldsLean.matchAll(/``(Kernel\.[A-Za-z.]+)/gu)].map((match) => match[1]!));
  const indexes = [...fieldsLean.matchAll(/⟨``(Kernel\.[A-Za-z.]+),\s*\.index/gu)].map((match) => match[1]!);
  const typed: ReadonlyArray<readonly [string, string, Record<string, unknown>]> = [
    ["Kernel.State", "", state as never], ["Kernel.FeatureSlots", "slots.", state.slots as never],
    ["Kernel.Compensations", "slots.compensation.", state.slots.compensation as never],
  ];
  const unpaired = typed.flatMap(([owner, , record]) => Object.keys(record).map((field) => `${owner}.${field}`))
    .filter((name) => !rows.has(leanNames[name] ?? name)).map((name) => `no Lean row: ${name}`);
  const unchecked = indexes.filter((name) => !indexRows.some((row) => row.lean === name)).map((name) => `no check: ${name}`);
  const paths = typed.flatMap(([, prefix, record]) => Object.entries(record).map(([field, value]) => [`${prefix}${field}`, value] as const));
  const unordered = paths.flatMap(([path, value]): string[] => {
    if (!isNode(value)) return [];
    const inner = entriesOf(value).some(([, entry]) => isNode(entry)) ? [`${path}[]`] : [];
    return [path, ...inner].filter((map) => keyOrders[map] === undefined).map((map) => `no key order: ${map}`);
  });
  const fields = new Set(paths.map(([path]) => path));
  const stale = Object.keys(keyOrders).filter((path) => !fields.has(path.replace(/\[\]$/u, ""))).map((path) => `key order of no field: ${path}`);
  return [...unpaired, ...unchecked, ...unordered, ...stale, ...(indexes.length === 0 ? ["no Lean index rows read"] : [])];
}
