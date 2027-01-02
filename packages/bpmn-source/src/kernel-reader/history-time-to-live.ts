/** The one rule for the text of a `camunda:historyTimeToLive`, on a Process (`index.ts`) and on a DMN decision (`decision.ts`), which has none when it is empty. */

/** The largest Java `int`, the bound of `Integer.parseInt`. */
const javaIntMax = 2n ** 31n - 1n;

/**
 * What an element says of the days that the history of an ended instance is kept: so many, nothing at all, or a text that is no number of
 * days. The last is never taken for the second, or a model that is misread could lose what it asks to keep.
 */
export type HistoryTimeToLive =
  | Readonly<{ kind: "days"; days: number }>
  | Readonly<{ kind: "none" }>
  | Readonly<{ kind: "notUnderstood"; text: string }>;

/**
 * Reads the attribute's `text`, `null` where the element has none, as CIB's `ParseUtil.parseHistoryTimeToLive` (`:37-74`) does
 * under `enforceHistoryTimeToLive`: `P<n>D` or `n`, where `n` parses as a Java `int` of 0 or more (an optional sign, leading zeros allowed). Only ASCII digits and no
 * line terminator after `P<n>D` are read, so the further spellings CIB accepts through Unicode digits or Java's `$` are
 * refused as a declared kernel restriction.
 */
export function historyTimeToLive(text: string | null): HistoryTimeToLive {
  if (text === null) return { kind: "none" };
  const days = /^P([0-9]+)D$/u.exec(text)?.[1] ?? text;
  const value = /^[+-]?[0-9]+$/u.test(days) ? BigInt(days.replace(/^\+/u, "")) : -1n;
  return value >= 0n && value <= javaIntMax ? { kind: "days", days: Number(value) } : { kind: "notUnderstood", text };
}
