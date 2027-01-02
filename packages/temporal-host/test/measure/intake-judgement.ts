/** The limits of INTAKE-2-LIMITS.md as code, set before anything ran. Nothing here reads a clock or asks a server. */
import type { Book, Step } from "./throughput-load.ts";
import { spread, type Window } from "./throughput-statistics.ts";

/** 95 % of the Messages of a step that is held are done within so long. */
export const limitMs = 5_000;
/** The shares of what the Workers could do, of which a step is one. */
export const steps = [0.5, 0.6, 0.7, 0.8, 0.9] as const;
export const leastMessages = 200;
/** How much fuller than this the machine may not be at the step that decides, in percent. */
export const machineLimit = { step: 70, overload: 85 };

const messages: readonly Step[] = ["message by key", "message by variable"];

/** When each of the Messages was sent that had their answer in this time, and how long it took. */
export const answeredFrom = (book: Book, fromMs: number, toMs: number): readonly { readonly sentMs: number; readonly tookMs: number }[] =>
  book.answers.filter(({ step, fromMs: sent, tookMs }) => messages.includes(step) && sent + tookMs >= fromMs && sent + tookMs < toMs).map(({ fromMs: sentMs, tookMs }) => ({ sentMs, tookMs }));
/** The Messages that had their answer from `fromMs` to `toMs`, and those without one that already wait longer than the limit. */
export function messageTimes(book: Book, fromMs: number, toMs: number): readonly number[] {
  const done = answeredFrom(book, fromMs, toMs).map(({ tookMs }) => tookMs);
  const late = [...book.open.values()].filter(({ step, fromMs: sent }) => messages.includes(step) && toMs - sent > limitMs).map(({ fromMs: sent }) => toMs - sent);
  return [...done, ...late];
}

/** Why a step was not held; none if it was. `expected` is the number of Messages that the step was to have. */
export function whyNotHeld(window: Window, times: readonly number[], expected: number): readonly string[] {
  const p95 = spread(times).p95Ms;
  const late = times.filter((ms) => ms > limitMs).length;
  const over30 = Object.entries(window.troubles).filter(([what]) => what.includes("took over 30 s")).reduce((sum, [, count]) => sum + count, 0);
  return [
    ...(late > 0.05 * expected ? [`${String(late)} of ${String(Math.round(expected))} Messages took over ${String(limitMs)} ms`] : []),
    ...(p95 === null || p95 > limitMs ? [`95th percentile ${String(p95)} ms`] : []),
    ...window.whyNot,
    ...(over30 > 0 ? [`${String(over30)} calls over 30 s`] : []),
    ...(window.lost > 0 ? [`${String(window.lost)} instances lost`] : []),
  ];
}

export interface Climb { readonly workers: number; /** The highest step held, 0 if none was. */ readonly held: number; /** How full the machine was at the step that decides, and whether the lowest step not held was tried. */ readonly machinePercent: number }

/** One job's word on growth (section 4). `isPlainHeld` is the plain comparison at the step that the most Workers did not hold, `null` if they held all or it did not run. */
export function growthVerdict(few: Climb, many: Climb, unit: { readonly before: number; readonly after: number | null }, isPlainHeld: boolean | null): { readonly verdict: string; readonly why: readonly string[] } {
  const apart = unit.after === null ? null : Math.abs(unit.after - unit.before) / Math.min(unit.after, unit.before);
  const void_ = [
    ...(apart === null ? ["U was not measured again"] : apart > 0.1 ? [`U changed by ${String(Math.round(apart * 100))} %`] : []),
    ...[few, many].filter(({ machinePercent }) => machinePercent > machineLimit.step).map(({ workers, machinePercent }) => `machine ${String(machinePercent)} % with ${String(workers)} Workers`),
    ...(isPlainHeld === false ? ["the plain comparison does not hold either"] : []),
    ...(isPlainHeld === null && many.held < 0.9 ? ["the plain comparison did not run"] : []),
  ];
  const lower = Math.round((few.held - many.held) * 10);
  const why = [...(lower > 1 ? [`${String(lower)} steps lower with ${String(many.workers)} Workers`] : []), ...(many.workers === 4 && many.held < 0.6 ? [`4 Workers hold ${String(many.held)}`] : [])];
  return void_.length > 0 ? { verdict: "SAYS NOTHING", why: [...void_, ...why] } : { verdict: why.length > 0 ? "REFUTED" : "NOT REFUTED", why };
}

/** What an engine without waste finishes, in parts of what it could do, if `load` times that is asked of it and it serves `count` steps of each instance in order of arrival. */
export function finishedInOrder(load: number, count = 12): number {
  if (load <= 1) return load;
  let [low, high] = [0, 1];
  for (let round = 0; round < 60; round += 1) {
    const middle = (low + high) / 2;
    const work = Array.from({ length: count }, (_, at) => middle ** (at + 1)).reduce((sum, value) => sum + value, 0) * load / count;
    if (work > 1) high = middle; else low = middle;
  }
  return load * low ** count;
}

/** Twice the time that the work left over by `overloadMs` at twice the highest rate takes, when half of that rate goes on (section 5). `step` is the highest rate in parts of what the Workers could do. */
export const backLimitMs = (step: number, overloadMs: number): number => 2 * overloadMs * Math.max(0, 2 * step - 1) / (1 - step / 2);
