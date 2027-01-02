/**
 * The phases of the trial with silent instances, each of which names what begins and ends in it (`INTAKE-7-CURES.md`), and its control: the same Workers
 * as busy, with healthy instances more instead of silent ones. Reads no clock.
 */
import type { Asked, Halves } from "./silent-rows.ts";
import { silentWord } from "./silent-rows.ts";
import type { Sample } from "./throughput-parts.ts";
import { spread } from "./throughput-statistics.ts";

export interface Span { readonly fromMs: number; readonly toMs: number }
/** From the first silent Message on, in seconds. The release itself lies where the histories put it. */
export const planned = { silence: [150, 390], after: [780, 980] } as const;
export const spanOf = (beganMs: number, [fromS, toS]: readonly [number, number]): Span => ({ fromMs: beganMs + fromS * 1_000, toMs: beganMs + toS * 1_000 });

/** From the first refusal to the last one of a Message that was sent before it; `null` if nobody was refused. */
export function releaseOf(asked: readonly Asked[]): Span | null {
  const ends = asked.flatMap(({ fromMs, toMs, kind }) => toMs !== null && kind === "refused" ? [{ fromMs, toMs }] : []);
  if (ends.length === 0) return null;
  const first = Math.min(...ends.map(({ toMs }) => toMs));
  return { fromMs: first, toMs: Math.max(...ends.filter(({ fromMs }) => fromMs <= first).map(({ toMs }) => toMs)) };
}
/** What a phase holds that its name does not say. */
export function foreignTo(silence: Span, release: Span | null, after: Span, asked: readonly Asked[]): readonly string[] {
  const ended = asked.filter(({ toMs }) => toMs !== null && toMs >= silence.fromMs && toMs < silence.toMs).length;
  return [...(ended > 0 ? [`${String(ended)} silent Messages ended in the time of silence alone`] : []),
    ...(release === null ? ["nobody was released"] : [...(release.fromMs < silence.toMs ? ["the release began in the time of silence alone"] : []), ...(release.toMs > after.fromMs ? ["the release went on into the time after it"] : [])])];
}

/** The processors that the Workers used together, between the readings that lie nearest. */
export function usedIn(samples: readonly Sample[], { fromMs, toMs }: Span): { readonly processors: number; readonly machinePercent: number } | null {
  const nearest = (ms: number): Sample | undefined => samples.reduce<Sample | undefined>((best, one) => best === undefined || Math.abs(one.atMs - ms) < Math.abs(best.atMs - ms) ? one : best, undefined);
  const [from, to] = [nearest(fromMs), nearest(toMs)];
  if (from === undefined || to === undefined || to.atMs <= from.atMs) return null;
  const cpuS = (sample: Sample): number => [...sample.used].filter(([name]) => name.startsWith("worker-")).reduce((sum, [, { cpuS: its }]) => sum + its, 0);
  return { processors: Math.round((cpuS(to) - cpuS(from)) / (to.atMs - from.atMs) * 1e6) / 1e3, machinePercent: Math.round((to.machine.busy - from.machine.busy) / (to.machine.all - from.machine.all) * 1_000) / 10 };
}
/** Healthy instances a minute beside the usual ones, so that the Workers use `target`; `read` is what they used with `rate`, and `base` with none. */
export const nextRate = (rate: number, read: number, { base, usual }: { readonly base: number; readonly usual: number }, target: number): number => {
  const each = Math.max(base / usual / 3, rate > 0 && read > base ? (read - base) / rate : base / usual);
  return Math.round(Math.min(6 * usual, Math.max(6, (target - base) / each)));
};

export interface Phase { readonly timesMs: readonly number[]; readonly finishedAMinute: number; readonly lost: number; readonly use: { readonly processors: number; readonly machinePercent: number } | null }
/** The limits of `INTAKE-6-FULL.md` for one phase against the calm one, and whether as many healthy ones at the same use are as slow. */
export function phaseWord(calm: Phase, phase: Phase, control: Phase | null, more: Pick<Halves, "foundNobody" | "silentAnswered" | "partLostTasks">) {
  const [was, now] = [spread(calm.timesMs), spread(phase.timesMs)];
  const { word, why } = silentWord({ messages: [was.n, now.n], p95Ms: [was.p95Ms, now.p95Ms], finishedAMinute: [calm.finishedAMinute, phase.finishedAMinute], lost: phase.lost, machinePercent: phase.use?.machinePercent ?? 100, ...more }, null);
  if (control === null || control.use === null || phase.use === null) return { word, why, against: "no control" };
  const its = spread(control.timesMs).p95Ms;
  const apart = control.use.processors / phase.use.processors - 1;
  const against = Math.abs(apart) > 0.1 ? `the control was ${String(Math.round(apart * 100))} % away from the same use` : its === null || now.p95Ms === null ? "no times"
    : now.p95Ms > its * 1.2 && now.p95Ms > its + 500 ? "SILENCE COSTS MORE THAN THE SAME LOAD" : "NO WORSE THAN THE SAME LOAD";
  return { word, why, against };
}
