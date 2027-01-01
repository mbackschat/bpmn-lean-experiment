/** What the book of a load says of one window of time, and whether the rate held. Nothing here reads a clock. */
import type { Book, Step } from "./throughput-load.ts";

const round = (value: number): number => Math.round(value * 10) / 10;

export function spread(valuesMs: readonly number[]) {
  const sorted = [...valuesMs].sort((left, right) => left - right);
  const at = (share: number): number | null => sorted.length === 0 ? null : Math.round(sorted[Math.max(0, Math.ceil(share * sorted.length) - 1)]!);
  return { n: sorted.length, medianMs: at(0.5), p95Ms: at(0.95), maxMs: at(1) };
}

const steps: readonly Step[] = ["start", "message by key", "message by variable", "completion", "seen"];

/**
 * The window from `fromMs` to `toMs`. The rate held if
 *   1. at least 95 % as many instances finished as were due to start;
 *   2. the instances under way are at the end not more than after the first third, but for a tenth of a minute's starts; and
 *   3. no median time from an input to its answer is in the last third more than half as long again as in the first, but for
 *      half a second, where each third has five of them. Times count where the answer came, since a late input
 *      has had no time yet to wait long; the calls still without an answer stand beside them (`waiting`).
 */
export function windowOf(book: Book, fromMs: number, toMs: number) {
  const minutes = (toMs - fromMs) / 60_000;
  const within = (ms: number | null, from = fromMs, to = toMs): boolean => ms !== null && ms >= from && ms < to;
  const planned = book.journeys.filter(({ plannedMs }) => within(plannedMs)).length;
  const finished = book.journeys.filter(({ finishedMs }) => within(finishedMs));
  const underWay = (ms: number): number => book.journeys.filter(({ plannedMs, finishedMs, lostMs }) =>
    plannedMs <= ms && (finishedMs === null || finishedMs > ms) && (lostMs === null || lostMs > ms)).length;
  const third = (toMs - fromMs) / 3;
  const [afterThird, atEnd] = [underWay(fromMs + third), underWay(toMs)];
  const times = (step: Step, from: number, to: number): number[] =>
    book.answers.filter((answer) => answer.step === step && within(answer.fromMs + answer.tookMs, from, to)).map(({ tookMs }) => tookMs);
  const waiting = Object.fromEntries(steps.map((step) => {
    const ages = [...book.open.values()].filter((open) => open.step === step && open.fromMs < toMs).map(({ fromMs: sent }) => toMs - sent);
    return [step, { n: ages.length, oldestMs: Math.round(Math.max(0, ...ages)) }] as const;
  }));
  const grows = steps.flatMap((step) => {
    const [{ n: few, medianMs: early }, { n: many, medianMs: late }] = [spread(times(step, fromMs, fromMs + third)), spread(times(step, toMs - third, toMs))];
    return Math.min(few, many) >= 5 && early !== null && late !== null && late > early * 1.5 + 500 ? [`${step} from ${String(early)} to ${String(late)} ms`] : [];
  });
  const perMinute = planned / minutes;
  const why = [
    ...(planned === 0 ? ["nothing was started"] : []),
    ...(finished.length < 0.95 * planned ? [`finished ${String(finished.length)} of ${String(planned)}`] : []),
    ...(atEnd - afterThird > Math.max(3, perMinute / 10) ? [`under way from ${String(afterThird)} to ${String(atEnd)}`] : []),
    ...grows,
  ];
  const troubles: Record<string, number> = {};
  for (const { atMs, what } of book.troubles) if (within(atMs)) troubles[what] = (troubles[what] ?? 0) + 1;
  return {
    minutes: round(minutes), startsPerMinute: round(perMinute), finishedPerMinute: round(finished.length / minutes),
    underWay: { begin: underWay(fromMs), afterThird, end: atEnd }, held: why.length === 0, whyNot: why,
    times: Object.fromEntries([...steps.map((step) => [step, spread(times(step, fromMs, toMs))] as const),
      ["whole", spread(finished.map(({ plannedMs, finishedMs }) => finishedMs! - plannedMs))]] as const),
    waiting, lost: book.journeys.filter(({ lostMs }) => within(lostMs)).length, troubles,
  };
}
export type Window = ReturnType<typeof windowOf>;
