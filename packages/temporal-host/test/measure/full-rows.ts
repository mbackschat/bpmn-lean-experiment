/** The limits of `INTAKE-6-FULL.md` as code, set before anything ran. Nothing here reads a clock or asks a server. */
import type { WorkflowHandle } from "@temporalio/client";

import { changesOf, type Gap, type Run } from "./task-rows.ts";
import { spread } from "./throughput-statistics.ts";

type Event = NonNullable<Awaited<ReturnType<WorkflowHandle["fetchHistory"]>>["events"]>[number];
const msOf = ({ eventTime }: Event): number => Number(eventTime?.seconds ?? 0) * 1_000 + (eventTime?.nanos ?? 0) / 1e6;
const read = (data: Uint8Array | null | undefined): unknown => data == null ? null : JSON.parse(new TextDecoder().decode(data)) as unknown;

export type Answer = "NOT REFUTED" | "REFUTED" | "SAYS NOTHING";
export interface Word { readonly word: Answer; readonly why: readonly string[] }
/** What makes a job say nothing goes before what refutes, and both are told. */
const wordOf = (nothing: readonly string[], why: readonly string[]): Word =>
  nothing.length > 0 ? { word: "SAYS NOTHING", why: [...nothing, ...why] } : { word: why.length > 0 ? "REFUTED" : "NOT REFUTED", why };
const over = (value: number | null, limit: number, what: string): readonly string[] => value === null || value > limit ? [`${what}: ${String(value)}, limit ${String(limit)}`] : [];

/** When a sender first gave each of its entries to Temporal, what it took back, and how often Temporal gave a Signal of its up. */
export interface Sent { readonly putMs: ReadonlyMap<number, number>; readonly back: ReadonlySet<string>; readonly instances: ReadonlySet<string>; readonly givenUp: number }
export function sentOf(events: readonly Event[]): Sent {
  const putMs = new Map<number, number>();
  const [back, instances] = [new Set<string>(), new Set<string>()];
  let givenUp = 0;
  for (const event of events) {
    if (event.signalExternalWorkflowExecutionFailedEventAttributes != null) givenUp += 1;
    const message = read(event.signalExternalWorkflowExecutionInitiatedEventAttributes?.input?.payloads?.[0]?.data) as
      { readonly puts?: readonly { readonly id: number; readonly entry: { readonly instance: string } }[]; readonly removals?: readonly { readonly instance: string }[] } | null;
    for (const { id, entry } of message?.puts ?? []) { if (!putMs.has(id)) putMs.set(id, msOf(event)); instances.add(entry.instance); }
    for (const { instance } of message?.removals ?? []) back.add(instance);
  }
  return { putMs, back, instances, givenUp };
}
/** When each number first reached this listener. */
export function heardOf(events: readonly Event[]): ReadonlyMap<number, number> {
  const heard = new Map<number, number>();
  for (const event of events) for (const id of (read(event.workflowExecutionSignaledEventAttributes?.input?.payloads?.[0]?.data) as readonly number[] | null) ?? []) if (!heard.has(id)) heard.set(id, msOf(event));
  return heard;
}

/** One phase of the busy part: what happened between two moments. */
export interface PartPhase {
  readonly longestMs: number; readonly lostTasks: number; readonly attemptsWithoutEvents: number; readonly changes: number; readonly refusedChanges: number; readonly mostEvents: number;
  readonly entries: number; readonly wordP95Ms: number | null; readonly wordMaxMs: number | null; readonly wordMedianMs: number | null;
}
export function partPhase(runs: readonly Run[], gaps: readonly Gap[], runEvents: number, putMs: ReadonlyMap<number, number>, heard: ReadonlyMap<number, number>, fromMs: number, toMs: number): PartPhase {
  const its = gaps.filter((gap) => gap.fromMs + gap.ms > fromMs && gap.fromMs < toMs);
  const changes = changesOf(runs, gaps, runEvents).filter(({ run }) => { const next = runs[run + 1]; return next !== undefined && next.beganMs >= fromMs && next.beganMs < toMs; });
  const words = [...putMs].flatMap(([id, sentMs]) => { const atMs = heard.get(id); return atMs === undefined || sentMs < fromMs || sentMs >= toMs ? [] : [Math.max(0, atMs - sentMs)]; });
  const { n, medianMs, p95Ms, maxMs } = spread(words);
  return { longestMs: Math.round(Math.max(0, ...its.map(({ ms }) => ms))), lostTasks: its.reduce((sum, { late }) => sum + late, 0), attemptsWithoutEvents: its.reduce((sum, { hidden }) => sum + hidden, 0),
    changes: changes.length, refusedChanges: changes.filter(({ refused }) => refused > 0).length, mostEvents: Math.max(0, ...changes.map(({ events }) => events)), entries: n, wordMedianMs: medianMs, wordP95Ms: p95Ms, wordMaxMs: maxMs };
}

/** The Worker of the parts while it was filled: each of the last two readings before the measured time, the measured time itself, and how full the machine was then. */
export interface Filled { readonly before: readonly number[]; readonly during: number; readonly processors: number; readonly machinePercent: number; /** The last readings of the filling, where no two in a row were in the window. */ readonly last?: readonly number[] }
export const fullLimits = { from: 80, to: 90, duringTo: 92, machine: 75, changes: 20, entries: 0.9 } as const;
/** Whether the Worker really was full and had a whole processor for itself: at three quarters of four processors one is always free for it. */
export function whyNotFull({ before, during, processors, machinePercent, last = [] }: Filled): readonly string[] {
  return [
    ...(before.length === 0 ? [`before the measurement the Worker was never at ${String(fullLimits.from)} to ${String(fullLimits.to)} % twice in a row; last it was at ${last.join(", ")} %`]
      : before.length < 2 || before.some((percent) => !(percent >= fullLimits.from && percent <= fullLimits.to)) ? [`before the measurement the Worker was at ${before.map(String).join(" and ")} %`] : []),
    ...(!(during >= fullLimits.from && during <= fullLimits.duringTo) ? [`in the measured time it was at ${String(during)} %`] : []),
    ...(processors !== 1 ? [`it may use ${String(processors)} processors`] : []),
    ...(!(machinePercent <= fullLimits.machine) ? [`the machine was ${String(machinePercent)} % full`] : []),
  ];
}
/** The pieces of ballast a second, at most: enough even where one costs 15 ms of a processor and not its 40. */
const mostPieces = 60;
const aim = (fullLimits.from + fullLimits.to) / 2;
/** Steers the filling by what it gains: each reading tells what a piece costs, and the next rate follows from that, by half more or a third less at most. */
export async function fillUntil(worker: { readonly read: () => Promise<number>; readonly set: (perSecond: number) => void }, base: number, isOver: (readings: number) => boolean): Promise<{ readonly proof: readonly number[]; readonly read: readonly number[]; readonly rate: number }> {
  let rate = Math.max(1, (aim - base) / 5);
  worker.set(rate);
  const read: number[] = [];
  let isSame = false;
  while (!isOver(read.length)) {
    const percent = await worker.read();
    read.push(percent);
    if (percent >= fullLimits.from && percent <= fullLimits.to) {
      if (isSame) return { proof: read.slice(-2), read, rate };
      isSame = true;
      continue;
    }
    isSame = false;
    const costs = Math.max(1, (percent - base) / rate);
    rate = Math.min(mostPieces, Math.max(rate / 1.5, Math.min(rate * 1.5, (aim - base) / costs)));
    worker.set(rate);
  }
  return { proof: [], read, rate };
}
/** The next rate while it is measured: a tenth of the one that was proven, and never further from that than a quarter. */
export function heldRate(proven: number, rate: number, percent: number): number {
  if (percent >= aim - 3 && percent <= aim + 3) return rate;
  return Math.min(1.25 * proven, Math.max(0.75 * proven, rate + (percent > aim ? -0.1 : 0.1) * proven));
}
export interface Kept { readonly wordless: number; readonly holds: number | null; readonly shouldHold: number }
/** The part, by the table of the probe. */
export function fullWord(phase: PartPhase, expected: number, filled: Filled, { wordless, holds, shouldHold }: Kept): Word {
  const word = wordOf([...whyNotFull(filled), ...(phase.changes < fullLimits.changes ? [`only ${String(phase.changes)} changes of Run`] : []), ...(phase.entries < fullLimits.entries * expected ? [`only ${String(phase.entries)} of ${String(expected)} entries`] : [])], [
    ...over(phase.longestMs, 5_000, "ms without a completed Task"), ...over(phase.lostTasks, 0, "lost Tasks"), ...over(phase.wordP95Ms, 2_000, "ms for 95 % of the words"), ...over(phase.wordMaxMs, 5_000, "ms for one word"),
    ...over(phase.mostEvents, 700, "Events of a Run"), ...over(wordless, 0, "entries without a word"), ...(holds !== shouldHold ? [`it holds ${String(holds)} entries instead of ${String(shouldHold)}`] : [])]);
  return word.word === "NOT REFUTED" && phase.refusedChanges === 0 ? { ...word, why: ["but never tried: no end of a Run was refused"] } : word;
}
/** One part that takes all entries, removals and looks of a busy name; `looks` are those that Messages bring. */
export function nameWord(phase: PartPhase, expected: number, { wordless, holds, shouldHold }: Kept, looks: { readonly n: number; readonly p95Ms: number | null; readonly unanswered: number }, machinePercent: number): Word {
  return wordOf([...(!(machinePercent <= fullLimits.machine) ? [`the machine was ${String(machinePercent)} % full`] : []), ...(phase.entries < fullLimits.entries * expected ? [`only ${String(phase.entries)} of ${String(expected)} entries`] : []), ...(looks.n + looks.unanswered < fullLimits.entries * expected ? [`only ${String(looks.n + looks.unanswered)} looks`] : [])], [
    ...over(phase.longestMs, 5_000, "ms without a completed Task"), ...over(phase.lostTasks, 0, "lost Tasks"), ...over(phase.wordP95Ms, 2_000, "ms for 95 % of the words"), ...over(phase.wordMaxMs, 5_000, "ms for one word"),
    ...over(looks.p95Ms, 1_000, "ms for 95 % of the looks"), ...over(looks.unanswered, 0, "looks without an answer in 5 s"), ...over(phase.mostEvents, 700, "Events of a Run"), ...over(wordless, 0, "entries without a word"), ...(holds !== shouldHold ? [`it holds ${String(holds)} entries instead of ${String(shouldHold)}`] : [])]);
}
export interface Told { readonly n: number; readonly p95Ms: number | null; readonly lost: number; readonly foundNobody: number; readonly finishedAMinute: number }
/** The Messages of the ordinary instances whose commands and parts the full Worker serves. */
export const messagesWord = (told: Told, perMinute: number, minutes: number, filled: Filled): Word =>
  wordOf([...whyNotFull(filled), ...(told.n < 0.9 * perMinute * minutes ? [`only ${String(told.n)} Messages`] : [])],
    [...over(told.p95Ms, 5_000, "ms for 95 % of the Messages"), ...over(told.lost, 0, "instances lost"), ...over(told.foundNobody, 0, "Messages that found nobody"), ...(told.finishedAMinute < 0.9 * perMinute ? [`${String(told.finishedAMinute)} finished a minute`] : [])]);

/** What a trial sent, each under its own name, so that a second Message waits for its own first one. By its place in a list it waited for another, once one more was sent between them (2 January 2027). */
export class Sendings {
  readonly #of = new Map<string, Promise<void>>();
  send(id: string, accept: () => Promise<void>): void { if (this.#of.has(id)) throw new Error(`${id} was sent already`); this.#of.set(id, accept()); }
  behind(first: string, id: string, accept: () => Promise<void>): void {
    const before = this.#of.get(first);
    if (before === undefined) throw new Error(`${first} was never sent`);
    this.send(id, () => before.then(accept));
  }
  async all(): Promise<void> { await Promise.all(this.#of.values()); }
}

/** One Message of V1 or V2, as its command ended, `null` while it is open. */
export interface Ended { readonly id: string; readonly kind: string | null; readonly code: string | null; readonly silent: string | null }
const count = (ended: readonly Ended[], of: (each: Ended) => boolean): number => ended.filter(of).length;
export interface Stop { readonly toTake: readonly Ended[]; /** A second Message with the same key, for which nobody waits any more. */ readonly behind: readonly Ended[]; readonly instancesEnded: number; readonly control: Ended; readonly controlS: number | null; /** In which the control may be refused: the limit in force, and the limit with the longest pause and a minute's tolerance. */ readonly controlFromTo: readonly [number, number]; readonly stoodS: number; readonly leastStoodS: number }
/** V1: nothing refused or lost, and a clock that runs: an instance that really is silent must be refused in time. */
export function stopWord({ toTake, behind, instancesEnded, control, controlS, controlFromTo: [from, to], stoodS, leastStoodS }: Stop): Word {
  const isRun = control.code === "no-answer" && control.silent !== null && controlS !== null && controlS >= from && controlS <= to;
  const refused = count([...toTake, ...behind], ({ kind }) => kind === "refused");
  const open = count([...toTake, ...behind], ({ kind }) => kind === null);
  return wordOf([...(toTake.length < 50 ? [`only ${String(toTake.length)} Messages`] : []), ...(stoodS < leastStoodS ? [`it stood for ${String(stoodS)} s only`] : []),
    ...(isRun ? [] : [`the clock did not run as it should: the Message to the silent instance ended as ${String(control.kind)} ${String(control.code)} after ${String(controlS)} counted s`])],
    [...over(refused, 0, "Messages refused"), ...over(open, 0, "Messages without an answer"), ...over(toTake.length - count(toTake, ({ kind }) => kind === "committed") - count(toTake, ({ kind }) => kind === "refused" || kind === null), 0, "Messages with another answer"),
      ...over(count(behind, ({ kind }) => kind !== "noMatch" && kind !== "refused" && kind !== null), 0, "second Messages with a key that did something"), ...over(toTake.length - instancesEnded, 0, "instances that did not go on")]);
}
/** Pairs of Messages with one key, the second sent once the first was accepted: how many took their turns so, and how many the other way round. */
export interface Pairs { readonly pairs: number; readonly inOrder: number; readonly turned: number }
/** Those who came into the line of their key as they were accepted, against those left to their own step, which must be turned round at least once. */
export const orderWord = (inLine: Pairs, left: Pairs): Word =>
  wordOf([...(Math.min(inLine.pairs, left.pairs) < 100 ? ["fewer than 100 pairs"] : []), ...(left.turned === 0 ? ["of those left to their own step none was turned round"] : [])],
    [...over(inLine.turned, 0, "pairs turned round"), ...over(inLine.pairs - inLine.inOrder - inLine.turned, 0, "pairs with another end")]);
export interface Killed { readonly held: number; /** Seconds from the death to each part's first answer, `null` for one that gave none. */ readonly answeredS: readonly (number | null)[]; readonly messages: readonly Ended[]; readonly lostTasks: number; readonly entriesMissing: number }
/** V2: the parts that the dead Worker held. */
export function killedWord({ held, answeredS, messages, lostTasks, entriesMissing }: Killed): Word {
  return wordOf([...(held < 250 ? [`it held ${String(held)} parts only`] : []), ...(messages.length < 100 ? [`only ${String(messages.length)} Messages`] : [])],
    [...over(count(messages, ({ kind }) => kind !== "noMatch"), 0, "Messages refused or without an answer"), ...over(answeredS.filter((s) => s === null || s > 150).length, 0, "parts unanswered after 150 s"),
      ...over(lostTasks, 0, "Tasks lost by a Worker that lives"), ...over(entriesMissing, 0, "entries missing")]);
}

/** The most of `timesMs` that lie in any `spanMs`. */
export function mostWithin(timesMs: readonly number[], spanMs: number): number {
  const sorted = [...timesMs].sort((left, right) => left - right);
  let most = 0;
  for (let [at, first] = [0, 0]; at < sorted.length; at += 1) { while (sorted[first]! <= sorted[at]! - spanMs) first += 1; most = Math.max(most, at - first + 1); }
  return most;
}
/** The searches that were put off from `fromMs` to `toMs`: for a name of the healthy ones or another, and whether nobody was asked, nobody answered or an instance was silent. */
export function putOffIn(log: string, healthy: string, { fromMs, toMs }: { readonly fromMs: number; readonly toMs: number }): Readonly<Record<string, number>> {
  const counts: Record<string, number> = {};
  for (const [, name, why, atMs] of log.matchAll(/INTAKE (\S+) put off, (silent|unasked|asked), (\d+)/gu)) {
    if (Number(atMs) < fromMs || Number(atMs) >= toMs) continue;
    const what = `${name === healthy ? "healthy" : "others"}, ${why!}`;
    counts[what] = (counts[what] ?? 0) + 1;
  }
  return counts;
}
/** The questions that a silent instance left unanswered, by the lines of our own Workers: who asked, and when. */
export function unansweredOf(log: string): readonly { readonly instance: string; readonly byRoom: boolean; readonly atMs: number }[] {
  return [...log.matchAll(/INTAKE (\S+) did not answer (its room|a command), (\d+)/gu)].map(([, instance, who, atMs]) => ({ instance: instance!, byRoom: who === "its room", atMs: Number(atMs) }));
}
