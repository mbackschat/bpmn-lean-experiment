/**
 * The comparison of a large value the engineering policy allows: by its first disagreement, never whole, so a failing
 * test prints one path and two leaves instead of rendering a whole state (`scripts/deep-assert-budget.ts` refuses a deep
 * assertion over 2,000 nodes). Values are compared as JSON-like data: plain objects by own keys, arrays by position,
 * primitives by `Object.is`; the walk is iterative, so a deep value cannot overflow the stack.
 */

const render = (value: unknown): string => {
  const text = typeof value === "object" && value !== null ? (Array.isArray(value) ? `array(${String(value.length)})` : "object")
    : Object.is(value, -0) ? "-0" : JSON.stringify(value) ?? String(value);
  return text.length > 80 ? `${text.slice(0, 80)}…` : text;
};

/** The first path at which `actual` and `expected` differ, with both leaves, or `null` when they agree. */
export function firstDisagreement(actual: unknown, expected: unknown): string | null {
  const stack: Array<readonly [unknown, unknown, string]> = [[actual, expected, "$"]];
  while (stack.length > 0) {
    const [left, right, at] = stack.pop()!;
    if (Object.is(left, right)) continue;
    const leftObject = typeof left === "object" && left !== null;
    const rightObject = typeof right === "object" && right !== null;
    if (!leftObject || !rightObject || Array.isArray(left) !== Array.isArray(right)) {
      return `${at}: ${render(left)} where ${render(right)} was expected`;
    }
    if (left instanceof Map || right instanceof Map || left instanceof Set || right instanceof Set) {
      // Own keys would read every map or set as empty, so they compare by their entries in insertion order.
      if (Object.getPrototypeOf(left) !== Object.getPrototypeOf(right)) return `${at}: ${left.constructor.name} where ${right.constructor.name} was expected`;
      stack.push([[...(left as Iterable<unknown>)], [...(right as Iterable<unknown>)], `${at}.entries`]);
      continue;
    }
    if (Array.isArray(left) && Array.isArray(right)) {
      if (left.length !== right.length) return `${at}: ${String(left.length)} entries where ${String(right.length)} were expected`;
      for (let index = left.length - 1; index >= 0; index -= 1) stack.push([left[index], right[index], `${at}[${String(index)}]`]);
      continue;
    }
    const leftRecord = left as Readonly<Record<string, unknown>>;
    const rightRecord = right as Readonly<Record<string, unknown>>;
    const keys = [...new Set([...Object.keys(leftRecord), ...Object.keys(rightRecord)])].sort().reverse();
    for (const key of keys) {
      if (!Object.hasOwn(leftRecord, key)) return `${at}.${key}: missing where ${render(rightRecord[key])} was expected`;
      if (!Object.hasOwn(rightRecord, key)) return `${at}.${key}: ${render(leftRecord[key])} where nothing was expected`;
      stack.push([leftRecord[key], rightRecord[key], `${at}.${key}`]);
    }
  }
  return null;
}
