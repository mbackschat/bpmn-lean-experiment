/** What the book of a restart tells, once its arrangement is over. Reads no clock and asks nobody. */
import type { WorkflowHandle } from "@temporalio/client";

import { End, type Run } from "./task-rows.ts";

export const Kind = { Start: "start", Message: "message" } as const;
export type Kind = (typeof Kind)[keyof typeof Kind];

/** One thing that a customer's program asked for, under one identifier however often it was sent. */
export interface Asked {
  readonly kind: Kind;
  /** The instance that it starts or reaches. */
  readonly instance: string;
  readonly sentMs: number;
  /** When it was answered as it should be. */
  answeredMs: number | null;
  /** Answers that say no for good; the sender went on all the same. */
  readonly refusals: string[];
  /** Attempts that failed or were not taken for the moment, by kind. */
  readonly failures: Map<string, number>;
  last: string | null;
}

/** What the server holds of an instance, read after all traffic ended. */
export const Held = { Waits: "waits", Ended: "ended", Absent: "absent", Other: "other" } as const;
export type Held = (typeof Held)[keyof typeof Held];

/** The word for a Message that found no instance. Here each goes to one that waits, so it is wrong, and the engine gives the same one to each repeat. */
export const nobody = "noMatch";

/**
 * What was answered and is not so: a start whose instance is not there or ended without its Message, and a Message whose instance still
 * waits; also a Message that found nobody, though its instance waited. One that was sent and not answered may have acted or not, so its instance proves nothing.
 */
export function lost(book: readonly Asked[], held: ReadonlyMap<string, Held>): readonly string[] {
  const messages = new Map(book.filter(({ kind }) => kind === Kind.Message).map((asked) => [asked.instance, asked]));
  return book.flatMap((asked) => {
    if (asked.refusals.includes(nobody)) return [`the Message for ${asked.instance} found nobody`];
    if (asked.answeredMs === null) return [];
    const now = held.get(asked.instance) ?? Held.Absent;
    if (asked.kind === Kind.Message) return now === Held.Ended ? [] : [`the Message for ${asked.instance} was answered, and it ${now}`];
    const message = messages.get(asked.instance);
    const isRight = now === Held.Waits && message?.answeredMs == null || now === Held.Ended && message !== undefined;
    return isRight ? [] : [`the start of ${asked.instance} was answered, and it ${now}`];
  });
}

const seconds = (ms: number): number => Math.round(ms / 100) / 10;
export interface Times { readonly stopMs: number; readonly stoppedMs: number; readonly readyMs: number }

/** What one kind of sender noticed. Only an answer after the old Worker was gone is one of the new Worker. */
export function noticed(book: readonly Asked[], kind: Kind, { stopMs, stoppedMs, readyMs }: Times) {
  const its = book.filter((asked) => asked.kind === kind);
  const answers = its.flatMap(({ answeredMs }) => answeredMs !== null && answeredMs > stoppedMs ? [answeredMs] : []);
  const first = answers.length === 0 ? null : Math.min(...answers);
  const waited = its.filter(({ sentMs, answeredMs }) => answeredMs === null || answeredMs > stopMs).map(({ sentMs, answeredMs }) => answeredMs === null ? null : answeredMs - sentMs);
  const whole = waited.filter((ms) => ms !== null);
  return { sent: its.length, stopToFirstS: first === null ? null : seconds(first - stopMs), readyToFirstS: first === null ? null : seconds(first - readyMs),
    longestWaitS: whole.length === 0 ? null : seconds(Math.max(...whole)), neverAnswered: its.filter(({ answeredMs }) => answeredMs === null).length };
}

/** The bar that was set before (`RESTART-1.md`). */
export const barS = 30;
export function word(first: readonly (number | null)[], isLost: readonly string[], hasBar: boolean): string {
  const why = [...first.some((each) => each === null) ? ["no answer at all"] : first.some((each) => each! > barS) ? [`the first answer came more than ${String(barS)} s after ready`] : [], ...isLost.length > 0 ? [`${String(isLost.length)} lost`] : []];
  return `${why.length === 0 ? "MET" : `MISSED: ${why.join("; ")}`}${hasBar ? "" : " (only for comparison, no bar was set for this share)"}`;
}

export const sums = (book: readonly Asked[], of: (asked: Asked) => Iterable<readonly [string, number]>): Readonly<Record<string, number>> => {
  const told = new Map<string, number>();
  for (const asked of book) for (const [what, count] of of(asked)) told.set(`${asked.kind}: ${what}`, (told.get(`${asked.kind}: ${what}`) ?? 0) + count);
  return Object.fromEntries([...told].sort(([, left], [, right]) => right - left));
};

/**
 * Every Workflow Task that ended after `stopMs` or has not ended, in seconds from there. Of a row of lost attempts Temporal writes the first
 * alone, so `attempt` tells of the others. One that is open as the history is read stands there with its time so far.
 */
export function tasksSince(runs: readonly Run[], stopMs: number, readMs: number): readonly { readonly run: number; readonly event: number; readonly attempt: number; readonly fromS: number | null; readonly toS: number; readonly end: End; readonly by: string }[] {
  return runs.flatMap(({ tasks }, run) => tasks.filter(({ endMs }) => endMs === null || endMs > stopMs).map(({ event, attempt, startedMs, endMs, end, identity }) =>
    ({ run: run + 1, event, attempt, fromS: startedMs === null ? null : seconds(startedMs - stopMs), toS: seconds((endMs ?? readMs) - stopMs), end, by: identity })));
}

type Event = NonNullable<Awaited<ReturnType<WorkflowHandle["fetchHistory"]>>["events"]>[number];

/**
 * What the server's own history of one Run of an instance says of the Message that it took: the word that the engine gave, which is stored with
 * the Update's answer, or `null` where no delivery was ever completed; and the Activities that the Run still waits for.
 */
export function storedDelivery(events: readonly Event[]): { readonly word: string | null; readonly atEvent: number | null; readonly waitsFor: readonly string[] } {
  const under = new Map<string, string>();
  let [word, atEvent] = [null as string | null, null as number | null];
  for (const event of events) {
    const { activityTaskScheduledEventAttributes: scheduled, workflowExecutionUpdateCompletedEventAttributes: answered } = event;
    if (scheduled != null) under.set(String(event.eventId), scheduled.activityType?.name ?? "");
    const ended = event.activityTaskCompletedEventAttributes ?? event.activityTaskFailedEventAttributes ?? event.activityTaskTimedOutEventAttributes ?? event.activityTaskCanceledEventAttributes;
    if (ended != null) under.delete(String(ended.scheduledEventId));
    if (answered?.meta?.updateId?.startsWith("delivery-sha256:") === true) {
      const [told] = answered.outcome?.success?.payloads ?? [];
      const answer = told?.data == null ? null : JSON.parse(new TextDecoder().decode(told.data)) as { readonly outcome?: { readonly kind?: string } } | null;
      [word, atEvent] = [answer?.outcome?.kind ?? "unreadable", Number(event.eventId)];
    }
  }
  return { word, atEvent, waitsFor: [...under.values()] };
}

/** One instance whose Message was answered as committed: what the history says, and whether it ended in the time that it was given. */
export interface Delivered { readonly instance: string; readonly word: string | null; readonly waitsFor: readonly string[]; readonly ended: boolean }
/** Only an answer whose delivery is not in the history is a loss; one that is there and has not ended is slow or stuck, which its Activity tells. */
export function deliveredWord(all: readonly Delivered[]): string {
  const [gone, open] = [all.filter(({ word }) => word !== "committed"), all.filter(({ word, ended }) => word === "committed" && !ended)];
  return all.length === 0 ? "NO MESSAGE WAS ANSWERED" : gone.length > 0 ? `LOST: ${String(gone.length)} of ${String(all.length)} answered Messages are not in the history`
    : open.length > 0 ? `STORED, every one of ${String(all.length)}, but ${String(open.length)} did not end` : `STORED, every one of ${String(all.length)}, and every one ended`;
}
