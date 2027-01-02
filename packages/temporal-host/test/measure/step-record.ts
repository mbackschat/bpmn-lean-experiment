/**
 * PROBE, never merged: what became of the steps of Workflows in a course, minute by minute. Three sources: the Worker's own lines (`src/step-minutes.ts`), the SDK's
 * counts of its places, and afterwards the histories, which alone say how the server ended a step.
 */
import type { Client } from "@temporalio/client";

/** The part of a history's Event that is read here. */
export interface StepEvent {
  readonly eventTime?: { readonly seconds?: unknown; readonly nanos?: number | null } | null;
  readonly workflowExecutionStartedEventAttributes?: { readonly workflowId?: string | null } | null;
  readonly workflowTaskStartedEventAttributes?: object | null;
  readonly workflowTaskCompletedEventAttributes?: { readonly identity?: string | null } | null;
  readonly workflowTaskScheduledEventAttributes?: { readonly attempt?: number | null } | null;
  readonly workflowExecutionSignaledEventAttributes?: object | null;
  readonly workflowTaskFailedEventAttributes?: { readonly cause?: number | null } | null;
  readonly workflowTaskTimedOutEventAttributes?: { readonly timeoutType?: number | null } | null;
  readonly workflowExecutionContinuedAsNewEventAttributes?: object | null;
}
const atMsOf = ({ eventTime }: StepEvent): number => Number(eventTime?.seconds ?? 0) * 1_000 + (eventTime?.nanos ?? 0) / 1e6;
/** `WorkflowTaskFailedCause` and `TimeoutType` of the server's interface. */
const endings: Readonly<Record<string, string>> = { "failed 1": "something came", "failed 14": "step failed", "timed out 1": "too late", "timed out 2": "not taken" };

export type Counted = Readonly<Record<string, number>>;
/** How the steps of `histories` ended in each minute after `fromMs`; what began only to be repeated stands in no history. */
export function endingsOf(histories: readonly (readonly StepEvent[])[], fromMs: number): readonly Counted[] {
  const minutes: Record<string, number>[] = [];
  for (const history of histories) {
    for (const event of history) {
      const { workflowTaskFailedEventAttributes: failed, workflowTaskTimedOutEventAttributes: late } = event;
      const raw = failed != null ? `failed ${String(failed.cause ?? 0)}` : late != null ? `timed out ${String(late.timeoutType ?? 0)}` : null;
      const what = raw !== null ? endings[raw] ?? raw : event.workflowTaskCompletedEventAttributes != null ? "done" : event.workflowExecutionContinuedAsNewEventAttributes != null ? "began anew" : null;
      const at = Math.floor((atMsOf(event) - fromMs) / 60_000);
      if (what === null || at < 0) continue;
      const minute = minutes[at] ??= {};
      minute[what] = (minute[what] ?? 0) + 1;
    }
  }
  return Array.from(minutes, (minute) => minute ?? {});
}

/** The Workflows that had a step after `fromMs` which the server refused because something had come for the Run. */
export const refusedIn = (histories: readonly (readonly StepEvent[])[], fromMs: number): readonly string[] =>
  [...new Set(histories.filter((history) => history.some((event) => event.workflowTaskFailedEventAttributes?.cause === 1 && atMsOf(event) >= fromMs)).map(([first]) => first?.workflowExecutionStartedEventAttributes?.workflowId ?? "?"))];

/** One line of a Worker. */
interface Told { readonly worker: string; readonly atMs: number; readonly turnsAtOnce: number; readonly line: number; readonly kinds: Readonly<Record<string, Readonly<Record<string, number | Counted>>>> }
const tops = new Set(["longestMs", "oldestMs"]);
/** The lines of one Worker as minutes after `fromMs`: sums, and the largest of what is a maximum. A line counts for the minute in which its span ended. */
export function minutesOf(log: string, fromMs: number): Readonly<Record<string, readonly Told[]>> {
  const workers: Record<string, Told[]> = {};
  for (const text of log.split("\n")) {
    if (!text.startsWith("STEPS ")) continue;
    const one = JSON.parse(text.slice(6)) as Told;
    const at = Math.floor((one.atMs - 1 - fromMs) / 60_000);
    if (at < 0) continue;
    const minutes = workers[one.worker] ??= [];
    const before = minutes[at];
    const kinds: Record<string, Record<string, number | Counted>> = { ...before?.kinds } as never;
    for (const [type, its] of Object.entries(one.kinds)) {
      const kind = { ...kinds[type] };
      for (const [field, value] of Object.entries(its)) {
        const old = kind[field];
        if (typeof value === "number") kind[field] = typeof old !== "number" ? value : tops.has(field) ? Math.max(old, value) : old + value;
        else { const sum: Record<string, number> = { ...typeof old === "object" ? old : {} }; for (const [name, count] of Object.entries(value)) sum[name] = (sum[name] ?? 0) + count; kind[field] = sum; }
      }
      kinds[type] = kind;
    }
    minutes[at] = { worker: one.worker, atMs: one.atMs, turnsAtOnce: Math.max(before?.turnsAtOnce ?? 0, one.turnsAtOnce), line: Math.max(before?.line ?? 0, one.line), kinds };
  }
  return workers;
}

/** The places for steps that each queue's Worker has in use, by the SDK's own count. */
export function placesIn(metrics: string): Counted {
  const used: Record<string, number> = {};
  for (const line of metrics.split("\n")) {
    if (!/^temporal_worker_task_slots_used\{/u.test(line) || !line.includes('worker_type="WorkflowWorker"')) continue;
    const queue = /task_queue="([^"]*)"/u.exec(line)?.[1] ?? "?";
    used[queue] = Math.max(used[queue] ?? 0, Number(line.slice(line.lastIndexOf(" ") + 1)));
  }
  return used;
}
/** Reads the places every three seconds. */
export class PlacesRead {
  readonly #read: { readonly atMs: number; readonly used: Counted }[] = [];
  #isOver = false;
  readonly #ended: Promise<void>;
  constructor(port: number) { this.#ended = this.#run(port); }
  async #run(port: number): Promise<void> {
    while (!this.#isOver) {
      const text = await fetch(`http://127.0.0.1:${String(port)}/metrics`, { signal: AbortSignal.timeout(2_500) }).then((answer) => answer.text(), () => "");
      if (text !== "") this.#read.push({ atMs: Date.now(), used: placesIn(text) });
      await new Promise((resolve) => { setTimeout(resolve, 3_000); });
    }
  }
  /** The mean and the most of each queue in each minute after `fromMs`. */
  minutes(fromMs: number): readonly Readonly<Record<string, { readonly mean: number; readonly most: number; readonly readings: number }>>[] {
    const minutes: Record<string, number[]>[] = [];
    for (const { atMs, used } of this.#read) {
      const at = Math.floor((atMs - fromMs) / 60_000);
      if (at < 0) continue;
      const minute = minutes[at] ??= {};
      for (const [queue, count] of Object.entries(used)) (minute[queue] ??= []).push(count);
    }
    return Array.from(minutes, (minute) => Object.fromEntries(Object.entries(minute ?? {}).map(([queue, all]) => [queue, { mean: Math.round(all.reduce((sum, one) => sum + one, 0) / all.length), most: Math.max(...all), readings: all.length }])));
  }
  async end(): Promise<void> { this.#isOver = true; await this.#ended; }
}

/** The histories of at most `most` Runs of Workflows whose identifier begins with `prefix`, spread over all of them. */
export async function historiesOf(client: Client, prefix: string, most: number): Promise<readonly (readonly StepEvent[])[]> {
  const runs: { readonly workflowId: string; readonly runId: string }[] = [];
  for await (const { workflowId, runId } of client.workflow.list({ query: `WorkflowId STARTS_WITH "${prefix}"` })) runs.push({ workflowId, runId });
  const every = Math.max(1, Math.ceil(runs.length / most));
  const chosen = runs.filter((_, at) => at % every === 0);
  return await historiesOfRuns(client, chosen);
}
/** The histories of these Runs, or of the last Run of a Workflow. */
export async function historiesOfRuns(client: Client, chosen: readonly { readonly workflowId: string; readonly runId?: string }[]): Promise<readonly (readonly StepEvent[])[]> {
  const histories: (readonly StepEvent[])[] = [];
  for (let at = 0; at < chosen.length; at += 8) histories.push(...await Promise.all(chosen.slice(at, at + 8).map(async ({ workflowId, runId }) => ((await client.workflow.getHandle(workflowId, runId).fetchHistory()).events ?? []) as unknown as readonly StepEvent[])));
  return histories;
}
