/**
 * ENGINEERING-POLICY's large-value rule as a test-runtime guard: tests compare large values (results, states, journals,
 * ledgers) by digest or by their first disagreement, never with a whole-value deep assertion, because on 2026-11-13
 * rendering the failure diff of a large state ran away in memory outside the V8 heap, twice. Loaded with `--import`
 * before every engine test command, this module refuses a `deepEqual`, `deepStrictEqual` or their negations whose
 * either argument holds more than `deepAssertBudget` nodes, before it compares anything, so a large comparison fails at
 * its first run, passing or not, instead of when a regression would make it render.
 *
 * The budget sits above the largest value a passing comparison held when the guard landed (2026-12-06: 406 nodes in
 * the kernel suite, a whole program on a codec round trip; 1,812 in the host suite) and below the whole host states and
 * wire forms that were then compared (6,319 to 130,006 nodes).
 */
import strict from "node:assert/strict";
import loose from "node:assert";
import { syncBuiltinESMExports } from "node:module";

export const deepAssertBudget = 2_000;

/** The nodes of `value` (every primitive, object, array, map and set entry counted once), counted up to `limit + 1`. */
export function nodeCount(value: unknown, limit = deepAssertBudget): number {
  const seen = new Set<unknown>();
  const stack: unknown[] = [value];
  let count = 0;
  while (stack.length > 0 && count <= limit) {
    const next = stack.pop();
    count += 1;
    if (next === null || typeof next !== "object" || seen.has(next)) continue;
    seen.add(next);
    if (next instanceof Map) {
      for (const [key, entry] of next) stack.push(key, entry);
    } else if (next instanceof Set) {
      for (const entry of next) stack.push(entry);
    } else {
      for (const key of Object.keys(next)) stack.push((next as Readonly<Record<string, unknown>>)[key]);
    }
  }
  return count;
}

const deepAssertions = ["deepEqual", "deepStrictEqual", "notDeepEqual", "notDeepStrictEqual"] as const;
const installed = Symbol.for("bpmn-lean.deep-assert-budget");

type Assertions = Record<(typeof deepAssertions)[number], (...args: unknown[]) => void>;

function install(target: Assertions & { [installed]?: true }): void {
  if (target[installed] === true) return;
  for (const name of deepAssertions) {
    const original = target[name];
    // The arguments pass on as given: Node refuses an explicit `undefined` message.
    target[name] = function budgeted(this: unknown, ...args: unknown[]): void {
      for (const [side, value] of [["actual", args[0]], ["expected", args[1]]] as const) {
        const nodes = nodeCount(value);
        if (nodes > deepAssertBudget) {
          throw new Error(
            `assert.${name}: the ${side} value holds more than ${String(deepAssertBudget)} nodes; compare a large value by digest or ` +
              "by its first disagreement, never whole (ENGINEERING-POLICY.md)" +
              // A findings list that is expected empty grows large only when it fails; its message still carries the findings.
              (typeof args[2] === "string" ? `: ${args[2]}` : ""),
          );
        }
      }
      original.apply(this, args);
    };
  }
  Object.defineProperty(target, installed, { value: true });
}

install(strict as unknown as Assertions);
install(loose as unknown as Assertions);
syncBuiltinESMExports();
