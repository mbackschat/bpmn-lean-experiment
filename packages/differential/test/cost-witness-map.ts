/**
 * The cost-witness build's ordered-map module (`cost-witness.ts`): every export of the kernel's `state/map.js`, wrapped
 * to count the work that grows with the map into `cost-witness-count.ts`. A comparator call made inside a wrapped
 * function counts one (the `cmp` argument is wrapped), a callback invocation of a traversal counts one, and the entries
 * of a map materialized whole (`orderedEntries`, `orderedValues`, `orderedOfSorted*`) count one each. A descent that
 * calls `cmp` on O(log S) nodes therefore costs O(log S), and a walk of the whole map costs S whatever it does with the
 * entries.
 *
 * `exportCoverage` is the table every export is classified in. Its type is keyed by the real module's exports, and
 * `cost-witness.test.ts` compares the names this module exports with the real module's, so an export `map.ts` gains
 * fails the type check and the test instead of running uncounted.
 */
import type * as RealMap from "../../kernel/src/state/map.ts";
import { addCallbacks, addComparisons, addMaterialized, isCounting } from "./cost-witness-count.ts";

// The loader resolves this import to the real module: a substitute's own import of the module it replaces is exempt.
// guard-exception(16): harness: counts operations on the built TypeScript kernel and asserts no semantic answer
const real = await import(new URL("./state/map.js", import.meta.resolve("@bpmn-lean/kernel")).href) as typeof RealMap;

/** How a wrapped export is counted: which argument is the comparator, which the traversal's callback, and what it materializes. */
type Coverage = Readonly<{ cmp?: number; callback?: number; materializes?: "result" | "argument" }>;

/**
 * Every export of the real module. The empty classification is for an export that reads a cached size or walks one spine
 * and calls neither a comparator nor a callback (`orderedSize`, `orderedMinKey`, `orderedMaxKey`).
 */
export const exportCoverage: { readonly [Name in keyof typeof RealMap]: Coverage } = {
  orderedSize: {}, orderedInsert: { cmp: 3 }, orderedPut: { cmp: 3 }, orderedGet: { cmp: 2 }, orderedHas: { cmp: 2 }, orderedErase: { cmp: 2 },
  orderedTake: { cmp: 2 }, orderedMinKey: {}, orderedMaxKey: {}, orderedKeyAbove: { cmp: 2 }, orderedKeyBelow: { cmp: 2 },
  orderedAny: { callback: 1 }, orderedCount: { callback: 1 }, orderedEntries: { materializes: "result" }, orderedValues: { materializes: "result" },
  orderedSelect: { callback: 1 }, orderedFind: { callback: 1 }, orderedInsertIfNew: { cmp: 3 }, countMark: { cmp: 2 }, countUnmark: { cmp: 2 },
  orderedGetD: { cmp: 2 }, orderedModify: { cmp: 2 }, orderedMapValues: { callback: 1 }, orderedOfSorted: { materializes: "argument" },
  orderedOfSortedChecked: { cmp: 1, materializes: "argument" }, orderedFilter: { callback: 1 },
};

type Operation = (...args: never[]) => unknown;

/** `operation` called with arguments of any type: the wrappers read them by position, as the coverage table says. */
const applied = (operation: Operation, args: readonly unknown[]): unknown => (operation as (...given: unknown[]) => unknown)(...args);

function counting(operation: Operation, { cmp, callback, materializes }: Coverage): Operation {
  return (...args: never[]): unknown => {
    if (!isCounting()) return applied(operation, args);
    const given: readonly unknown[] = args;
    const passed = [...given];
    if (cmp !== undefined) {
      const compare = given[cmp] as (left: unknown, right: unknown) => number;
      passed[cmp] = (left: unknown, right: unknown): number => { addComparisons(1); return compare(left, right); };
    }
    if (callback !== undefined) {
      const visit = given[callback] as (...visited: unknown[]) => unknown;
      passed[callback] = (...visited: unknown[]): unknown => { addCallbacks(1); return visit(...visited); };
    }
    const result = applied(operation, passed);
    if (materializes === "result") addMaterialized((result as readonly unknown[]).length);
    if (materializes === "argument") addMaterialized((given[0] as readonly unknown[]).length);
    return result;
  };
}

const wrapped = Object.fromEntries(Object.entries(real).map(([name, operation]) =>
  [name, counting(operation as Operation, exportCoverage[name as keyof typeof RealMap])])) as unknown as typeof RealMap;

export const {
  orderedSize, orderedInsert, orderedPut, orderedGet, orderedHas, orderedErase, orderedTake, orderedMinKey, orderedMaxKey, orderedKeyAbove,
  orderedKeyBelow, orderedAny, orderedCount, orderedEntries, orderedValues, orderedSelect, orderedFind, orderedInsertIfNew, countMark, countUnmark,
  orderedGetD, orderedModify, orderedMapValues, orderedOfSorted, orderedOfSortedChecked, orderedFilter,
} = wrapped;
