/**
 * K3's schedule comparison: a run under a `choose` schedule agrees with the kernel's own order when its result and its
 * host views are equal, each view's journal compared as a multiset. A free choice changes the order units ran in, which
 * the journal publishes (run order, `orderJournal`), and nothing else; K5b's `Alike` compares the same way.
 */
import { isDeepStrictEqual } from "node:util";

type HostViewRun = Readonly<{ result: unknown; hostViews: ReadonlyArray<Readonly<{ journal: ReadonlyArray<unknown> }>> }>;

/** Where `variant` departs from `base`, or `null` when they agree up to each journal's transition order. */
export function scheduleDisagreement(base: HostViewRun, variant: HostViewRun): string | null {
  if (!isDeepStrictEqual(base.result, variant.result)) return "result";
  if (base.hostViews.length !== variant.hostViews.length) return "host view count";
  for (const [index, view] of base.hostViews.entries()) {
    const other = variant.hostViews[index]!;
    const { journal, ...rest } = view;
    const { journal: otherJournal, ...otherRest } = other;
    if (!isDeepStrictEqual(rest, otherRest)) return `host view ${String(index)}`;
    const sorted = (entries: ReadonlyArray<unknown>) => entries.map((entry) => JSON.stringify(entry)).sort();
    if (!isDeepStrictEqual(sorted(journal), sorted(otherJournal))) return `host view ${String(index)} journal`;
  }
  return null;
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
