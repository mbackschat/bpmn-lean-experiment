/**
 * K3's schedule comparison: a run under a `choose` schedule agrees with the kernel's own order when its result and its
 * host views are equal, each view's journal and the input's facts beside it (`runFactNames`) compared as multisets. A
 * free choice changes the order units ran in, which those lists show (run order, `orderJournal`), and nothing else, so
 * every other list, the population's broadcast intents included, must agree in order. The schedule oracle excuses the
 * intents' order alone (`listOrder`, issue #216), which
 * is the one difference between the two (`schedule-comparators.test.ts`). K5b's `Alike`
 * (`Kernel/Proofs/Concurrency.lean`) is a different, weaker statement: it reads the status, failure and variables, the
 * journal's start and end facts, the open waits' keys and kinds, and the intents' address, variables and business key,
 * the facts and the waits and intents each as a multiset.
 */
import { isDeepStrictEqual } from "node:util";

type HostViewRun = Readonly<{ result: unknown; hostViews: ReadonlyArray<Readonly<{ journal: ReadonlyArray<unknown> }>> }>;

/** The lists of a run's host view that hold its micro-steps' facts in run order (`Kernel.Run.runViewJson`). */
const runFactNames = ["journal", "writes", "opened", "decisions"] as const;

/** Where `variant` departs from `base`, or `null` when they agree up to the run order of their facts. */
export function scheduleDisagreement(base: HostViewRun, variant: HostViewRun): string | null {
  if (!isDeepStrictEqual(base.result, variant.result)) return "result";
  if (base.hostViews.length !== variant.hostViews.length) return "host view count";
  for (const [index, view] of base.hostViews.entries()) {
    const [facts, rest] = splitFacts(view);
    const [otherFacts, otherRest] = splitFacts(variant.hostViews[index]!);
    if (!isDeepStrictEqual(rest, otherRest)) return `host view ${String(index)}`;
    for (const [at, name] of runFactNames.entries()) {
      if (!isDeepStrictEqual(facts[at], otherFacts[at])) return `host view ${String(index)} ${name}`;
    }
  }
  return null;
}

/** The facts of `view` in `runFactNames`' order, each list as a multiset of whole entries, and the rest of it. */
export function splitFacts(view: Readonly<Record<string, unknown>>): readonly [facts: string[][], rest: Record<string, unknown>] {
  const listed = (name: string) => (view[name] as readonly unknown[] | undefined ?? []).map((entry) => JSON.stringify(entry)).sort();
  const facts = new Set<string>(runFactNames);
  return [runFactNames.map(listed), Object.fromEntries(Object.entries(view).filter(([name]) => !facts.has(name)))];
}

/** A deterministic pseudo-random pick for seed `seed` (mulberry32), so a failing seed replays. */
export function seededPick(seed: number): (options: number, round: number) => number {
  let state = seed | 0;
  return (options) => {
    state = (state + 0x6d2b79f5) | 0;
    let mixed = Math.imul(state ^ (state >>> 15), 1 | state);
    mixed = (mixed + Math.imul(mixed ^ (mixed >>> 7), 61 | mixed)) ^ mixed;
    return (((mixed ^ (mixed >>> 14)) >>> 0) % options);
  };
}
