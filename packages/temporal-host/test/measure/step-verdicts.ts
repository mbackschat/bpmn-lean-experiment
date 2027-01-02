/** PROBE, never merged: what the limits of `INTAKE-13-COLLAPSE.md` make of a trial's own lines. Reads no clock and no server, so a saved log gives the same words. */
import { wasFull } from "./costs-rows.ts";
import type { Counted, StepEvent } from "./step-record.ts";

/** What a course says of itself; `steps` are sums over the minutes after the return. */
export interface Course {
  readonly fullBefore: number; readonly fullAfter: number; readonly machinePercent: number;
  readonly finished: { readonly aMinute: number; readonly sharePercent: number; readonly isEnough: boolean };
  readonly partsWithARefusedStep: number;
  readonly steps: Steps;
}
/** What the rivals of the supposition would show. */
export interface Steps { readonly longestLine: number; readonly tooLate: number; readonly rebuilt: number; readonly cacheFull: number; readonly turns: number; readonly asked: number }

/** Why a course says nothing of a Worker above its capacity. */
export const whyNothing = ({ fullBefore, fullAfter, machinePercent }: Course): readonly string[] =>
  [...wasFull(fullBefore, fullAfter) ? [] : ["the Worker was not full before the stop"], ...machinePercent > 85 ? [`the machine was ${String(machinePercent)} % busy`] : []];
export const wordOf = (course: Course): "SAYS NOTHING" | "IT STILL FINISHES" | "IT COLLAPSES" => whyNothing(course).length > 0 ? "SAYS NOTHING" : course.finished.isEnough ? "IT STILL FINISHES" : "IT COLLAPSES";

/** The sums that the rivals are read from: the Worker's own lines, and "too late" from the histories of parts and commands. */
export function stepsOf(workers: Readonly<Record<string, readonly { readonly line: number; readonly kinds: Readonly<Record<string, Readonly<Record<string, number | Counted>>>> }[]>>, histories: readonly (readonly Counted[])[]): Steps {
  const steps = { longestLine: 0, tooLate: 0, rebuilt: 0, cacheFull: 0, turns: 0, asked: 0 };
  // A minute without a line is a hole in the list.
  for (const [queue, { line, kinds }] of Object.entries(workers).flatMap(([name, minutes]) => minutes.filter((minute) => minute !== undefined).map((minute) => [name, minute] as const))) {
    if (!queue.includes("intake")) steps.longestLine = Math.max(steps.longestLine, line);
    for (const kind of Object.values(kinds)) {
      for (const field of ["rebuilt", "turns", "asked"] as const) steps[field] += Number(kind[field] ?? 0);
      steps.cacheFull += (kind["dropped"] as Counted | undefined)?.["cache full"] ?? 0;
    }
  }
  for (const minute of histories.flat()) steps.tooLate += minute["too late"] ?? 0;
  return steps;
}

/** The rivals that a course speaks for. */
export const rivalsOf = ({ longestLine, tooLate, rebuilt, cacheFull, turns, asked }: Steps): readonly string[] => [
  ...longestLine >= 50 ? ["instances that wait for their rebuild fill the places"] : [],
  ...tooLate >= 20 && rebuilt * 10 < tooLate ? ["a step's time runs out although nothing is rebuilt"] : [],
  ...cacheFull >= 20 ? ["the cache is too small"] : [],
  ...asked * 2 > turns ? ["questions take the places"] : [],
];

/** The words of the two courses of one job, in the order in which they ran. */
const judges: Readonly<Record<string, (first: Course, second: Course) => string>> = {
  "C 1": (first, second) => {
    if (wordOf(first) !== "IT COLLAPSES") return "NOT DECIDED, the course of trial T did not collapse again";
    if (first.partsWithARefusedStep < 5) return "REFUTED, fewer than 5 parts had a refused step";
    if (second.finished.sharePercent < 44) return "REFUTED, without new Runs it ends no more than 44 % of what it could";
    if (!second.finished.isEnough) return "PART OF THE REASON ONLY";
    return first.partsWithARefusedStep >= 10 ? "HOLDS" : "NOT DECIDED, 5 to 9 parts had a refused step";
  },
  "C 2": (first, second) => !first.finished.isEnough ? "FEW PLACES DO NOT HELP ENOUGH" : second.finished.isEnough ? "NOT DECIDED, a hundred places did not collapse" : "FEW PLACES HELP",
  "C 3": (first, second) => first.finished.isEnough ? "THE SMALL SHARE MAKES THE COLLAPSE" : second.finished.isEnough ? "THE SHARE IS NOT THE REASON" : "NOT DECIDED, it collapses without new Runs as well",
  "C 4": (few, many) => few.finished.aMinute < 0.9 * many.finished.aMinute ? "FEW PLACES HARM WITH TWO WORKERS" : !few.finished.isEnough ? "FEW PLACES DO NOT HELP ENOUGH WITH TWO WORKERS"
    : many.finished.isEnough ? "NOT DECIDED, a hundred places did not collapse" : "FEW PLACES HELP WITH TWO WORKERS",
};
/** What a job says by the lines `RESULT C <n>, <course>: {…}` of its log; the first two lines of a job count. */
export function verdictOf(job: string, log: string): string {
  const courses = log.split("\n").flatMap((line) => { const [, of, told] = /RESULT (C \d), [^{]*: (\{.*\})\s*$/u.exec(line) ?? []; return of === job ? [JSON.parse(told!) as Course] : []; });
  const [first, second] = courses;
  const judge = judges[job];
  if (judge === undefined) throw new Error(`no such job: ${job}`);
  if (first === undefined || second === undefined) return `NOT MEASURED, ${String(courses.length)} of 2 courses`;
  const why = [first, second].flatMap((course, at) => whyNothing(course).map((reason) => `course ${String(at + 1)}: ${reason}`));
  return why.length > 0 ? `SAYS NOTHING, ${why.join("; ")}` : judge(first, second);
}

/** How many steps after `fromMs` were done by another Worker than the step before them in the same Run, and how many were done at all. */
export function movedIn(histories: readonly (readonly StepEvent[])[], fromMs: number): { readonly done: number; readonly moved: number } {
  const sum = { done: 0, moved: 0 };
  for (const history of histories) {
    let last: string | undefined;
    for (const { workflowTaskCompletedEventAttributes: completed, eventTime } of history) {
      if (completed == null) continue;
      const by = completed.identity ?? "?";
      if (Number(eventTime?.seconds ?? 0) * 1_000 >= fromMs) { sum.done += 1; if (last !== undefined && last !== by) sum.moved += 1; }
      last = by;
    }
  }
  return sum;
}

// --- Today's shard after a restart ---------------------------------------------------------------------------------------------------------------------

/** What of a history tells how a Workflow came back: `upMs` from the Signal to the first step that is done behind it, `stepMs` from the server's handing that step over to its end. */
export interface Return { readonly isUp: boolean; readonly tooLate: number; readonly attempt: number; readonly upMs: number | null; readonly stepMs: number | null }
/** Reads the history behind its last Signal. Later attempts of a step that failed stand in no history; `attemptNow` is the server's own count of them while none is done. */
export function returnOf(history: readonly StepEvent[], attemptNow: number): Return {
  const ms = ({ eventTime }: StepEvent): number => Number(eventTime?.seconds ?? 0) * 1_000 + (eventTime?.nanos ?? 0) / 1e6;
  const from = history.findLastIndex((event) => event.workflowExecutionSignaledEventAttributes != null);
  if (from < 0) throw new Error("no Signal in the history");
  const behind = history.slice(from + 1);
  const done = behind.findIndex((event) => event.workflowTaskCompletedEventAttributes != null);
  const until = done < 0 ? behind : behind.slice(0, done);
  const written = until.filter((event) => event.workflowTaskTimedOutEventAttributes?.timeoutType === 1).length;
  const attempt = done < 0 ? attemptNow : until.findLast((event) => event.workflowTaskScheduledEventAttributes != null)?.workflowTaskScheduledEventAttributes?.attempt ?? 1;
  const started = until.findLast((event) => event.workflowTaskStartedEventAttributes != null);
  return { isUp: done >= 0, tooLate: Math.max(written, attempt - 1), attempt, upMs: done < 0 ? null : Math.round(ms(behind[done]!) - ms(history[from]!)), stepMs: done < 0 || started === undefined ? null : Math.round(ms(behind[done]!) - ms(started)) };
}
/** One try of `shard-return.ts`. */
export interface Try extends Return { readonly events: number; readonly share: number }
/** Whether a shard just before it begins anew comes back with an eighth of a processor within the ten seconds of a step. */
export function shardWord(tries: readonly Try[]): string {
  const long = tries.filter(({ events, share }) => events >= 3_800 && share <= 0.125);
  if (long.length < 3) return `NOT MEASURED, ${String(long.length)} of 3 tries`;
  const quick = long.filter(({ isUp, tooLate }) => isUp && tooLate === 0).length;
  if (quick === long.length) return "REFUTED, it was up within its first step each time";
  return long.every(({ isUp }) => !isUp) ? "HOLDS, it was not up within 100 s in any try" : `IN PART, ${String(quick)} of ${String(long.length)} within the first step, ${String(long.filter(({ isUp }) => isUp).length)} within 100 s`;
}
