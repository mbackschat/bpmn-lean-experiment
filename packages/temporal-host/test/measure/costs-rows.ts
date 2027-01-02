/** PROBE, never merged: what the trial intake-costs-1 makes of its readings. Reads no clock. */

/** The milliseconds of processor time that each container used in so many milliseconds. */
export interface Span { readonly ms: number; readonly used: Readonly<Record<string, number>> }
/** One thing done alone: from its beginning until so long after its end that nothing of it is left, and the same time once more behind it, which shows whether that is so. */
export interface Tried { readonly tookMs: number; readonly during: Span; readonly after: Span }

const rounded = (value: number): number => Math.round(value * 100) / 100;
const mean = (values: readonly number[]): number => values.reduce((sum, value) => sum + value, 0) / values.length;
function at(values: readonly number[], share: number): number {
  const sorted = [...values].sort((left, right) => left - right);
  return sorted[Math.max(0, Math.ceil(share * sorted.length) - 1)]!;
}

/** What each container uses in a millisecond in which nothing is asked of it. */
export function idleOf(spans: readonly Span[]): Readonly<Record<string, number>> {
  const ms = spans.reduce((sum, span) => sum + span.ms, 0);
  return Object.fromEntries(Object.keys(spans[0]?.used ?? {}).map((name) => [name, spans.reduce((sum, { used }) => sum + used[name]!, 0) / ms]));
}

/** What one of them cost each container in ms of a processor, less what it uses for nothing. `lateMs` is the same for the time behind it and should be near 0. */
export function costOf(tried: readonly Tried[], idle: Readonly<Record<string, number>>) {
  const own = ({ ms, used }: Span, name: string): number => used[name]! - idle[name]! * ms;
  return { n: tried.length, tookMs: Math.round(at(tried.map(({ tookMs }) => tookMs), 0.5)), ms: Object.fromEntries(Object.keys(idle).map((name) => {
    const costs = tried.map(({ during }) => own(during, name));
    return [name, { median: rounded(at(costs, 0.5)), p95: rounded(at(costs, 0.95)), mean: rounded(mean(costs)), lateMs: rounded(at(tried.map(({ after }) => own(after, name)), 0.5)) }];
  })) };
}

/** One rate at which a Worker was watched. */
export interface Rate { readonly aMinute: number; readonly finishedAMinute: number; readonly workerPercent: number; readonly machinePercent: number; readonly held: boolean }
/** The machine has to have room left, or the Worker waits for it and not for itself; and what was begun has to be finished, or the use is that of fewer instances. */
export const whyNoRate = ({ held, machinePercent }: Rate): readonly string[] => [...held ? [] : ["the instances did not keep up"], ...machinePercent > 85 ? [`the machine was ${String(Math.round(machinePercent))} % busy`] : []];
/**
 * What one instance costs a Worker, over all rates that count, and the rate at which one Worker would be so busy. Two and four Workers are calculated, as if
 * each did its share and nothing more came with a second one.
 */
export function pricesOf(rates: readonly Rate[]) {
  const counted = rates.filter((rate) => whyNoRate(rate).length === 0);
  if (counted.length === 0) return null;
  const msForOne = counted.map(({ workerPercent, finishedAMinute }) => workerPercent / 100 * 60_000 / finishedAMinute);
  const price = mean(msForOne);
  const rateAt = (percent: number, workers: number): number => Math.round(workers * percent / 100 * 60_000 / price);
  return { rates: counted.length, msForOne: msForOne.map(rounded), mean: rounded(price), useOfOneWorkerPercent: Object.fromEntries([300, 600].map((aMinute) => [aMinute, Math.round(aMinute * price / 600)])),
    aMinuteAt: Object.fromEntries([50, 75, 90].map((percent) => [percent, Object.fromEntries([1, 2, 4].map((workers) => [workers, rateAt(percent, workers)]))])) };
}

/** Open Messages at the return of a Worker that stood still, and each minute after it, as the first line of INTAKE-9 reads them. */
export function falls(beforeTheStop: number, eachMinute: readonly number[]): boolean {
  return eachMinute.slice(1).every((open, before) => open < eachMinute[before]! || open <= beforeTheStop + 5);
}
