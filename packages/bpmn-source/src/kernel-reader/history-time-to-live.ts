/** The one rule for the text of a `camunda:historyTimeToLive`, on a Process (`index.ts`) and on a DMN decision (`decision.ts`), which has none when it is empty. */

/** The largest Java `int`, the bound of `Integer.parseInt`. */
const javaIntMax = 2n ** 31n - 1n;

/**
 * Whether CIB's `ParseUtil.parseHistoryTimeToLive` (`:37-74`) accepts `text` under `enforceHistoryTimeToLive`: `P<n>D`
 * or `n`, where `n` parses as a Java `int` of 0 or more (an optional sign, leading zeros allowed). Only ASCII digits and no
 * line terminator after `P<n>D` are read, so the further spellings CIB accepts through Unicode digits or Java's `$` are
 * refused as a declared kernel restriction.
 */
export function historyTimeToLiveAccepted(text: string): boolean {
  const days = /^P([0-9]+)D$/u.exec(text)?.[1] ?? text;
  if (!/^[+-]?[0-9]+$/u.test(days)) return false;
  const value = BigInt(days.replace(/^\+/u, ""));
  return value >= 0n && value <= javaIntMax;
}
