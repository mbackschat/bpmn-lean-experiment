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
}
export interface Run { readonly runId: string; readonly events: number; readonly taskS: number; readonly beganMs: number; readonly tasks: readonly Task[] }

/** `temporal.api.enums.v1`: WORKFLOW_TASK_FAILED_CAUSE_UNHANDLED_COMMAND and TIMEOUT_TYPE_SCHEDULE_TO_START. */
const [unhandledCommand, scheduleToStart] = [1, 2];
const msOf = ({ eventTime }: Event): number => Number(eventTime?.seconds ?? 0) * 1_000 + (eventTime?.nanos ?? 0) / 1e6;

export function runOf(runId: string, events: readonly Event[]): Run {
  const tasks: Task[] = [];
  let open: Task | null = null;
  const ends = (end: End, event: Event): void => {
    if (open !== null) tasks.push({ ...open, end, endMs: msOf(event) });
    open = null;
  };
  for (const event of events) {
    const { workflowTaskScheduledEventAttributes: scheduled, workflowTaskStartedEventAttributes: started, workflowTaskFailedEventAttributes: failed, workflowTaskTimedOutEventAttributes: late } = event;
    if (scheduled != null) open = { event: Number(event.eventId ?? 0), attempt: scheduled.attempt ?? 1, startedMs: null, endMs: null, end: End.Open, isSuggested: false, identity: "" };
    else if (started != null && open !== null) open = { ...open as Task, startedMs: msOf(event), isSuggested: started.suggestContinueAsNew === true, identity: started.identity ?? "" };
    else if (event.workflowTaskCompletedEventAttributes != null) ends(End.Completed, event);
    else if (late != null) ends(late.timeoutType === scheduleToStart ? End.NotFetched : End.Late, event);
    else if (failed != null) ends(failed.cause === unhandledCommand ? End.Refused : End.Failed, event);
  }
  if (open !== null) tasks.push(open);
  const [first] = events;
  return { runId, events: Number(events.at(-1)?.eventId ?? 0), taskS: Number(first?.workflowExecutionStartedEventAttributes?.workflowTaskTimeout?.seconds ?? 0), beganMs: first === undefined ? 0 : msOf(first), tasks };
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
}

export function gapsOf(runs: readonly Run[]): readonly Gap[] {
  const gaps: Gap[] = [];
  let from: { readonly run: number; readonly ms: number } | null = null;
  let between: Task[] = [];
  for (const [run, { tasks }] of runs.entries()) {
    for (const task of tasks) {
      if (task.end !== End.Completed || task.endMs === null) { between.push(task); continue; }
      const count = (end: End): number => between.filter((each) => each.end === end).length;
      if (from !== null) gaps.push({ run: from.run, event: (between[0] ?? task).event, fromMs: from.ms, ms: Math.round(task.endMs - from.ms), crosses: from.run !== run,
        refused: count(End.Refused), late: count(End.Late), notFetched: count(End.NotFetched), failed: count(End.Failed), hidden: Math.max(0, task.attempt - 2) });
      [from, between] = [{ run, ms: task.endMs }, []];
    }
  }
  return gaps;
}

/** One change of Run: everything from the Task to which the end of the Run was due up to the first completed Task of the next Run. */
export interface Change { readonly run: number; readonly events: number; readonly standstillMs: number; readonly refused: number; readonly lost: number; readonly hidden: number; readonly inARow: number }

/** `runEvents` is the number of Events at which the part ends its Run by itself, `null` where it waits for Temporal. */
export function changesOf(runs: readonly Run[], gaps: readonly Gap[], runEvents: number | null): readonly Change[] {
  return runs.slice(0, -1).map(({ tasks, events }, run) => {
    const due = tasks.find((task) => task.isSuggested || (runEvents !== null && task.event >= runEvents))?.event ?? events;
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
  const due = runs[gap.run]?.tasks.find((task) => task.isSuggested || (runEvents !== null && task.event >= runEvents))?.event;
  return changes[gap.run] === undefined || due === undefined || gap.event < due;
});

export const standstillMs = 10_000;
export interface Word { readonly word: string; readonly why: string }

/** The hypothesis on the arm as it was (`INTAKE-3-CAUSES.md`, A). */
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
