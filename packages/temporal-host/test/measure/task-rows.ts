/** What the Event History of a chain of Runs tells of its Workflow Tasks: which were refused or late, and how long nothing was completed. Reads no clock. */
import type { WorkflowHandle } from "@temporalio/client";

type Event = NonNullable<Awaited<ReturnType<WorkflowHandle["fetchHistory"]>>["events"]>[number];

/** How a Workflow Task ended. `NotFetched`: the Worker that held the Run did not take it, so it went to the others. */
export const End = { Completed: "completed", Late: "late", NotFetched: "not fetched", Refused: "refused", Failed: "failed", Open: "open" } as const;
export type End = (typeof End)[keyof typeof End];

export interface Task {
  /** The number of the Event that it began with. */
  readonly event: number;
  readonly attempt: number;
  readonly startedMs: number | null;
  readonly endMs: number | null;
  readonly end: End;
  /** Whether Temporal suggested a new Run to it. */
  readonly isSuggested: boolean;
  readonly identity: string;
  /** What the Worker said as it failed the Task. */
  readonly why: string;
}
/** `carried`: the words that a part left to its next Run (rule 3, second wording), `null` while it has none. */
export interface Run { readonly runId: string; readonly events: number; readonly taskS: number; readonly beganMs: number; /** The kind of the first Event that kept each refused Task from being completed. */ readonly refusedBy: readonly string[]; readonly tasks: readonly Task[]; readonly carried: { readonly receivers: number; readonly words: number } | null }

/** `temporal.api.enums.v1`: WORKFLOW_TASK_FAILED_CAUSE_UNHANDLED_COMMAND and TIMEOUT_TYPE_SCHEDULE_TO_START. */
const [unhandledCommand, scheduleToStart] = [1, 2];
const msOf = ({ eventTime }: Event): number => Number(eventTime?.seconds ?? 0) * 1_000 + (eventTime?.nanos ?? 0) / 1e6;

function carriedOf(event: Event | undefined): Run["carried"] {
  const ended = event?.workflowExecutionContinuedAsNewEventAttributes;
  if (ended == null) return null;
  const data = ended.input?.payloads?.[0]?.data;
  const words = data == null ? [] : (JSON.parse(new TextDecoder().decode(data)) as { readonly owed?: { readonly words: readonly (readonly [string, readonly number[]])[] } }).owed?.words ?? [];
  return { receivers: words.length, words: words.reduce((sum, [, ids]) => sum + ids.length, 0) };
}

export function runOf(runId: string, events: readonly Event[]): Run {
  const tasks: Task[] = [];
  let [open, isRefused] = [null as Task | null, false];
  const refusedBy: string[] = [];
  const ends = (end: End, event: Event, why = ""): void => {
    if (open !== null) tasks.push({ ...open, end, endMs: msOf(event), why });
    open = null;
  };
  for (const event of events) {
    const { workflowTaskScheduledEventAttributes: scheduled, workflowTaskStartedEventAttributes: started, workflowTaskFailedEventAttributes: failed, workflowTaskTimedOutEventAttributes: late } = event;
    if (scheduled != null) open = { event: Number(event.eventId ?? 0), attempt: scheduled.attempt ?? 1, startedMs: null, endMs: null, end: End.Open, isSuggested: false, identity: "", why: "" };
    else if (started != null && open !== null) open = { ...open as Task, startedMs: msOf(event), isSuggested: started.suggestContinueAsNew === true, identity: started.identity ?? "" };
    else if (event.workflowTaskCompletedEventAttributes != null) ends(End.Completed, event);
    else if (late != null) ends(late.timeoutType === scheduleToStart ? End.NotFetched : End.Late, event);
    else if (failed != null) ends(failed.cause === unhandledCommand ? End.Refused : End.Failed, event, failed.failure?.message ?? "");
    // The server kept it back while the Task was under way, so it stands directly behind the refusal.
    if (isRefused) refusedBy.push(Object.keys(event).find((key) => key.endsWith("EventAttributes") && event[key as keyof Event] != null)?.replace("EventAttributes", "") ?? "nothing");
    isRefused = failed?.cause === unhandledCommand;
  }
  if (open !== null) tasks.push(open);
  const [first] = events;
  return { runId, events: Number(events.at(-1)?.eventId ?? 0), taskS: Number(first?.workflowExecutionStartedEventAttributes?.workflowTaskTimeout?.seconds ?? 0), beganMs: first === undefined ? 0 : msOf(first), refusedBy, tasks, carried: carriedOf(events.at(-1)) };
}

/** The time from one completed Task to the next one, in the same Run or the one behind it, and what came to nothing between them. */
export interface Gap {
  readonly run: number;
  /** The Events that the Run had as the first Task between them began. */
  readonly event: number;
  readonly fromMs: number;
  readonly ms: number;
  readonly crosses: boolean;
  readonly refused: number;
  readonly late: number;
  readonly notFetched: number;
  readonly failed: number;
  /**
   * Attempts of which Temporal wrote no Event, refused or late: of a row it writes the first alone, and the one that succeeds bears its number.
   * A Task of the Worker that held the Run begins no row, and a Signal that came during a Task begins a new one
   * (`workflow_task_state_machine.go`, Server 1.31.2): those Events are all there.
   */
  readonly hidden: number;
  /** That no Task was completed by the time the history was read: `ms` is the time so far. */
  readonly isOpen: boolean;
}

/** When the history was read, and the attempt of the Workflow Task that the server has under way or waiting then, `0` without one. */
export interface Read { readonly atMs: number; readonly attempt: number }

export function gapsOf(runs: readonly Run[], read: Read): readonly Gap[] {
  const gaps: Gap[] = [];
  let from: { readonly run: number; readonly ms: number } | null = null;
  let between: Task[] = [];
  const count = (end: End): number => between.filter((each) => each.end === end).length;
  const came = () => ({ refused: count(End.Refused), late: count(End.Late), notFetched: count(End.NotFetched), failed: count(End.Failed) });
  for (const [run, { tasks }] of runs.entries()) {
    for (const task of tasks) {
      if (task.end !== End.Completed || task.endMs === null) { between.push(task); continue; }
      if (from !== null) gaps.push({ run: from.run, event: (between[0] ?? task).event, fromMs: from.ms, ms: Math.round(task.endMs - from.ms), crosses: from.run !== run,
        ...came(), hidden: Math.max(0, task.attempt - 2), isOpen: false });
      [from, between] = [{ run, ms: task.endMs }, []];
    }
  }
  // A Task is due, and none was completed since. Left out, the longest standstill of all would read as none.
  const [next, last] = [between[0], runs.length - 1];
  if (next !== undefined) {
    const { run, ms } = from ?? { run: 0, ms: runs[0]!.beganMs };
    gaps.push({ run, event: next.event, fromMs: ms, ms: Math.round(read.atMs - ms), crosses: run !== last, ...came(), hidden: Math.max(0, read.attempt - 2), isOpen: true });
  }
  return gaps;
}

/** The Tasks between the two completed ones, and the one that ended it: the first six and the last three, in seconds from their start to their end. */
export function tasksIn(runs: readonly Run[], { fromMs, ms }: Gap) {
  const rows = runs.flatMap(({ tasks }, run) => tasks.filter(({ startedMs, endMs }) => (endMs ?? Infinity) > fromMs && (startedMs ?? 0) <= fromMs + ms)
    .map(({ event, attempt, startedMs, endMs, end, why }) => ({ run: run + 1, event, attempt, end, seconds: startedMs === null || endMs === null ? null : Math.round((endMs - startedMs) / 100) / 10, why: why.slice(0, 200) })));
  return rows.length <= 9 ? rows : [...rows.slice(0, 6), ...rows.slice(-3)];
}

export const standstillMs = 10_000;

/** One change of Run: everything from the Task to which the end of the Run was due up to the first completed Task of the next Run. */
export interface Change { readonly run: number; readonly events: number; readonly standstillMs: number; readonly refused: number; readonly lost: number; readonly hidden: number; readonly inARow: number }

const dueOf = ({ tasks }: Run, runEvents: number | null): number | undefined => tasks.find((task) => task.isSuggested || (runEvents !== null && task.event >= runEvents))?.event;

/**
 * `runEvents` is the number of Events at which the part ends its Run by itself, `null` where it waits for Temporal. The last Run is among
 * them once its end was due and nothing was completed for `standstillMs` up to the reading.
 */
export function changesOf(runs: readonly Run[], gaps: readonly Gap[], runEvents: number | null): readonly Change[] {
  const last = runs.length - 1;
  const stands = gaps.some(({ run, event, ms, isOpen }) => isOpen && run === last && ms >= standstillMs && event >= (dueOf(runs[last]!, runEvents) ?? Infinity));
  return (stands ? runs : runs.slice(0, -1)).map((each, run) => {
    const { events } = each;
    const due = dueOf(each, runEvents) ?? events;
    const its = gaps.filter((gap) => gap.run === run && (gap.crosses || gap.event >= due));
    const sum = (of: (gap: Gap) => number): number => its.reduce((all, gap) => all + of(gap), 0);
    return { run, events, standstillMs: Math.max(0, ...its.map(({ ms }) => ms)), refused: sum(({ refused }) => refused), lost: sum(({ late }) => late), hidden: sum(({ hidden }) => hidden),
      inARow: Math.max(0, ...its.map(({ refused, late, hidden, failed }) => refused + late + hidden + failed)) };
  });
}

/** The long ones that no change of Run explains. */
export const elsewhere = (gaps: readonly Gap[], changes: readonly Change[], runs: readonly Run[], runEvents: number | null, leastMs: number): readonly Gap[] => gaps.filter((gap) => {
  if (gap.ms < leastMs) return false;
  if (gap.crosses) return false;
  const its = runs[gap.run];
  const due = its === undefined ? undefined : dueOf(its, runEvents);
  return changes[gap.run] === undefined || due === undefined || gap.event < due;
});

export interface Word { readonly word: string; readonly why: string }

/** The cause of the fault, on the arm as it was (run 53223749669). */
export function hypothesisWord(changes: readonly Change[]): Word {
  const long = changes.filter(({ standstillMs: ms }) => ms >= standstillMs);
  const refused = changes.filter((change) => change.refused > 0);
  const unlike = long.filter((change) => change.refused === 0 || change.lost + change.hidden === 0);
  if (changes.length < 6) return { word: "SAYS NOTHING", why: `${String(changes.length)} changes` };
  if (long.length > 0 && unlike.length * 2 >= long.length) return { word: "REFUTED", why: `${String(unlike.length)} of ${String(long.length)} standstills came without a refused completion or without a lost Task` };
  if (long.length === 0) return refused.length >= 3 ? { word: "REFUTED", why: `${String(refused.length)} refused changes and no standstill` } : { word: "SAYS NOTHING", why: `${String(refused.length)} refused changes and no standstill` };
  return { word: "NOT REFUTED", why: `${String(long.length)} standstills, ${String(unlike.length)} of them unlike it` };
}

/** The cure on its arm. `wordless` are entries that never got their word. */
export function cureWord(changes: readonly Change[], wordless: number): Word {
  const why = [...changes.filter(({ standstillMs: ms }) => ms >= standstillMs).map(({ run }) => `change ${String(run + 1)} stood still`),
    ...changes.filter(({ lost }) => lost > 0).map(({ run }) => `change ${String(run + 1)} lost a Task`),
    ...changes.filter(({ events }) => events > 2_000).map(({ run, events }) => `Run ${String(run + 1)} had ${String(events)} Events`), ...(wordless > 0 ? [`${String(wordless)} entries without a word`] : [])];
  if (why.length > 0) return { word: "REFUTED", why: why.slice(0, 6).join("; ") };
  if (changes.length < 20) return { word: "SAYS NOTHING", why: `${String(changes.length)} changes` };
  return changes.some(({ refused }) => refused > 0) ? { word: "NOT REFUTED", why: "" } : { word: "NOT REFUTED", why: "but never tried: no change was refused" };
}

/** What the arm that carries its words showed beside its changes; `null` where the part did not answer, or where nobody can say how many entries it should hold. */
export interface Carried { readonly wordless: number; readonly carried: number; readonly holds: number | null; readonly shouldHold: number | null }

/** The arm that carries its words (`INTAKE-4-CARRIES.md`, A). */
export function carryWord(changes: readonly Change[], { wordless, carried, holds, shouldHold }: Carried): Word {
  const { word, why } = cureWord(changes, wordless);
  const wrong = [...(word === "REFUTED" ? [why] : []), ...(holds === null ? ["the part does not say what it holds"] : shouldHold !== null && holds !== shouldHold ? [`it holds ${String(holds)} entries instead of ${String(shouldHold)}`] : [])];
  if (wrong.length > 0) return { word: "REFUTED", why: wrong.join("; ") };
  if (word === "SAYS NOTHING") return { word, why };
  return { word: "NOT REFUTED", why: carried === 0 ? "but never tried: no Run ended while it owed a word" : "" };
}

/** What a short Run may cost (`INTAKE-5-SHORT.md`, A), in ms: the longest time without a completed Task, and the wait for a word. */
export const shortLimits = { standstillMs: 5_000, wordP95Ms: 2_000, wordMaxMs: 5_000 } as const;
/** The arm with the third part of rule 3. `longestMs` is the longest time between two completed Tasks anywhere in the measured time. */
export function shortWord(changes: readonly Change[], carried: Carried, { longestMs, p95Ms, maxMs, mostEvents }: { readonly longestMs: number; readonly p95Ms: number | null; readonly maxMs: number | null; readonly mostEvents: number }): Word {
  const { word, why } = carryWord(changes, carried);
  const wrong = [...(word === "REFUTED" ? [why] : []), ...(longestMs > shortLimits.standstillMs ? [`nothing was completed for ${String(longestMs)} ms`] : []),
    ...(p95Ms === null || p95Ms > shortLimits.wordP95Ms ? [`95 % of the words took up to ${String(p95Ms)} ms`] : []), ...(maxMs === null || maxMs > shortLimits.wordMaxMs ? [`one word took ${String(maxMs)} ms`] : []),
    ...(Math.max(0, ...changes.map(({ events }) => events)) > mostEvents ? [`a Run had more than ${String(mostEvents)} Events`] : [])];
  if (wrong.length > 0) return { word: "REFUTED", why: wrong.join("; ") };
  // It lets its words arrive, so one that carries none has still been tried.
  return word === "NOT REFUTED" ? { word, why: changes.every(({ refused }) => refused === 0) ? "but never tried: no change was refused" : "" } : { word, why };
}
