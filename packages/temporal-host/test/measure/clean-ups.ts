/** PROBE, never merged: what a Worker started with `--trace-gc` says of the clean-ups of its memory, and whether slow Messages met one. */
/** One clean-up of the whole heap of one thread. From `fromMs` to `toMs` the thread stood still or shared its processor with it. */
export interface CleanUp { readonly thread: string; readonly fromMs: number; readonly toMs: number; /** In use when it was over. */ readonly heapMiB: number }

/** `log` has the time of the machine before each line (`docker logs --timestamps`). The short ones of the young memory are left out. */
export function cleanUpsIn(log: string): readonly CleanUp[] {
  return log.split("\n").flatMap((line) => {
    const [, at, thread, heap, pause] = /^(\S+) \[\d+:(0x[0-9a-f]+)\]\s+\d+ ms: .*?Mark-Compact.*? [\d.]+ \([\d.]+\) -> ([\d.]+) \([\d.]+\) MB,.*? ([\d.]+) \/ [\d.]+ ms/u.exec(line) ?? [];
    if (at === undefined || thread === undefined) return [];
    // Where it marked in steps, the steps began before the pause.
    const all = Number(/walltime since start of marking ([\d.]+) ms/u.exec(line)?.[1] ?? 0);
    const toMs = Date.parse(at);
    return [{ thread, fromMs: toMs - Math.max(Number(pause), all), toMs, heapMiB: Number(heap) }];
  });
}

export interface Times { readonly sentMs: number; readonly tookMs: number }
/** The share of `messages` that were under way during a clean-up of at least `leastMs`, in percent. */
export function metOne(messages: readonly Times[], cleanUps: readonly CleanUp[], leastMs: number): number | null {
  const long = cleanUps.filter(({ fromMs, toMs }) => toMs - fromMs >= leastMs);
  const met = messages.filter(({ sentMs, tookMs }) => long.some(({ fromMs, toMs }) => fromMs < sentMs + tookMs && toMs > sentMs));
  return messages.length === 0 ? null : Math.round(met.length / messages.length * 100);
}

/** One bundle in one job: the healthy Messages in the calm and while Messages wait for silent instances, and the clean-ups in the second time. */
export interface Half { readonly calmP95Ms: number | null; readonly p95Ms: number | null; readonly longestMs: number; readonly heapMiB: number; readonly slow: number; readonly slowMetOne: number | null }
/** Whether the kernel in the bundle is what slows the healthy ones. Each job has both bundles on one machine. */
export function causeWord(whole: Half, own: Half): { readonly word: "IT IS THE BUNDLE" | "REFUTED" | "SAYS NOTHING"; readonly why: readonly string[] } {
  if (whole.p95Ms === null || own.p95Ms === null || whole.calmP95Ms === null || own.calmP95Ms === null) return { word: "SAYS NOTHING", why: ["no times"] };
  // Without the fault in the old bundle there is nothing to explain.
  if (whole.p95Ms < whole.calmP95Ms * 1.5 || whole.p95Ms < whole.calmP95Ms + 500) return { word: "SAYS NOTHING", why: [`with the whole bundle from ${String(whole.calmP95Ms)} to ${String(whole.p95Ms)} ms only`] };
  const why = [
    ...own.p95Ms / own.calmP95Ms > 0.6 * whole.p95Ms / whole.calmP95Ms ? [`its own bundle slows them nearly as much, from ${String(own.calmP95Ms)} to ${String(own.p95Ms)} ms`] : [],
    ...own.longestMs > 0.7 * whole.longestMs ? [`the longest clean-up took ${String(own.longestMs)} instead of ${String(whole.longestMs)} ms`] : [],
    ...own.heapMiB > 0.6 * whole.heapMiB ? [`the fullest thread held ${String(own.heapMiB)} instead of ${String(whole.heapMiB)} MiB`] : [],
    ...(whole.slowMetOne ?? 0) < 50 ? [`only ${String(whole.slowMetOne)} % of the ${String(whole.slow)} slow ones met a clean-up`] : [],
  ];
  return { word: why.length === 0 ? "IT IS THE BUNDLE" : "REFUTED", why };
}
