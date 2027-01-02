/**
 * Human work: the open User Task waits of a process, one task's detail with selected process variables, and task
 * completion as the kernel's `completeUserTask` command on the task's occurrence.
 */
import { requireWireString, snapshotValue, type EngineBinding, type EngineOccurrenceId, type EngineValue, type JsonValue } from "./common.js";
import { engineMissingValueCodes } from "./completion-refusal.js";
import type { EngineHost } from "./host.js";
import { missingEntries } from "./missing-entries.js";
import {
  ObservedKind,
  observeProcess,
  requireOccurrence,
  sameOccurrence,
  submitCommand,
  type EngineCommandResult,
  type Observed,
} from "./process-observation.js";
import { EngineObservationIntegrityError, engineBindings, type EngineUserTaskWait } from "./open-waits.js";
import { parseEngineProcessLocator, type EngineProcessLocator } from "./process-locator.js";

export enum EngineOpenWorkStatus {
  Open = "open",
  Closed = "closed",
  Unknown = "unknown",
  Unavailable = "unavailable",
  Unreadable = "unreadable",
}

export type EngineOpenWorkResult =
  | Readonly<{ status: EngineOpenWorkStatus.Open; openUserTasks: readonly EngineUserTaskWait[] }>
  | Readonly<{ status: EngineOpenWorkStatus.Unreadable; cause: EngineObservationIntegrityError }>
  | Readonly<{ status: EngineOpenWorkStatus.Closed | EngineOpenWorkStatus.Unknown | EngineOpenWorkStatus.Unavailable }>;

export enum EngineWorkDetailStatus {
  Found = "found",
  NotFound = "notFound",
  Closed = "closed",
  Unknown = "unknown",
  Unavailable = "unavailable",
  Unreadable = "unreadable",
}

export type EngineWorkDetail = Readonly<{ task: EngineUserTaskWait; inputVariables: readonly EngineBinding[] }>;

export type EngineWorkDetailResult =
  | Readonly<{ status: EngineWorkDetailStatus.Found; detail: EngineWorkDetail }>
  | Readonly<{ status: EngineWorkDetailStatus.Unreadable; cause: EngineObservationIntegrityError }>
  | Readonly<{
      status: EngineWorkDetailStatus.NotFound | EngineWorkDetailStatus.Closed | EngineWorkDetailStatus.Unknown |
        EngineWorkDetailStatus.Unavailable;
    }>;

/** `hostingProcessInstanceId` is the instance the locator was minted for; a chain hosting another one is unknown. */
export type EngineOpenWorkRequest = Readonly<{
  host: EngineHost;
  locator: EngineProcessLocator;
  hostingProcessInstanceId: string;
}>;

export type EngineWorkDetailRequest = EngineOpenWorkRequest & Readonly<{
  taskId: EngineOccurrenceId;
  inputVariableNames: readonly string[];
}>;

/**
 * What a completion gives a name: a value, or `kept` for the value which the task shows under that name (`readWorkDetail`)
 * at the moment the completion is applied, and null where it shows none then. The engine reads it in the completion's own
 * step, so it undoes no write that came after the caller's last reading.
 */
export type EngineCompletionValue = EngineValue | Readonly<{ kind: "kept" }>;

/**
 * `values` are in ascending order of their names, each once, as the kernel reads every list of values (`malformed-stimulus`
 * otherwise). `readWorkDetail` answers in the order of the names asked, so who sends its answer back asks in that order.
 */
export type EngineWorkCompletion = Readonly<{
  commandId: string;
  taskId: EngineOccurrenceId;
  values: readonly Readonly<{ name: string; value: EngineCompletionValue }>[];
}>;

export type EngineCompleteWorkRequest = EngineOpenWorkRequest & Readonly<{ completion: EngineWorkCompletion }>;

export async function observeOpenWork(request: EngineOpenWorkRequest): Promise<EngineOpenWorkResult> {
  return openWork(await observeProcess(request.host, parseEngineProcessLocator(request.locator), request.hostingProcessInstanceId));
}

export function openWork(observed: Observed): EngineOpenWorkResult {
  switch (observed.kind) {
    case ObservedKind.Running:
      return { status: EngineOpenWorkStatus.Open, openUserTasks: observed.waits.userTasks };
    case ObservedKind.Closed:
      return { status: EngineOpenWorkStatus.Closed };
    case ObservedKind.Unknown:
      return { status: EngineOpenWorkStatus.Unknown };
    case ObservedKind.Unavailable:
      return { status: EngineOpenWorkStatus.Unavailable };
    case ObservedKind.Unreadable:
      return { status: EngineOpenWorkStatus.Unreadable, cause: observed.cause };
  }
}

/**
 * The task's detail and, in the requested order, the values of those requested names that completing the task with that
 * name replaces. Under a profile that sets what is submitted (CIB-EXT-0005) it is of each name the variable nearest to the
 * task, from the task's own input parameters over the repetitions and Sub-Processes around it to its process instance's top
 * level, never one of a calling process. Under BPMN's OutputSet the name is a Data Output's, and the value that of the one
 * item it is copied to; a name that is no Data Output, or that several associations copy, has none. Task and values are of
 * one state.
 */
export async function readWorkDetail(request: EngineWorkDetailRequest): Promise<EngineWorkDetailResult> {
  const taskId = requireOccurrence(request.taskId, "taskId");
  const names = request.inputVariableNames.map((name) => requireWireString(name, "inputVariableNames"));
  const observed = await observeProcess(request.host, parseEngineProcessLocator(request.locator), request.hostingProcessInstanceId,
    names.length === 0 ? null : { task: taskId, names });
  switch (observed.kind) {
    case ObservedKind.Running: {
      const task = observed.waits.userTasks.find((wait) => sameOccurrence(wait.id, taskId));
      if (task === undefined) return { status: EngineWorkDetailStatus.NotFound };
      try {
        const inputVariables = names.length === 0 ? [] : engineBindings(observed.values, "values");
        return { status: EngineWorkDetailStatus.Found, detail: { task, inputVariables } };
      } catch (error) {
        if (!(error instanceof EngineObservationIntegrityError)) throw error;
        return { status: EngineWorkDetailStatus.Unreadable, cause: error };
      }
    }
    case ObservedKind.Closed:
      return { status: EngineWorkDetailStatus.Closed };
    case ObservedKind.Unknown:
      return { status: EngineWorkDetailStatus.Unknown };
    case ObservedKind.Unavailable:
      return { status: EngineWorkDetailStatus.Unavailable };
    case ObservedKind.Unreadable:
      return { status: EngineWorkDetailStatus.Unreadable, cause: observed.cause };
  }
}

/** The answer to a completion, with the values that the task's outputs need and that nothing gave where it was refused for some (`missingEntries`). */
export type EngineCompletionResult =
  | Exclude<EngineCommandResult, { kind: "semantic" }>
  | (Extract<EngineCommandResult, { kind: "semantic" }> & Readonly<{ missing?: readonly string[] }>);

/** Completes the task with the submitted values; the kernel judges the command against the current state (`submitCommand`). */
export async function completeWork(request: EngineCompleteWorkRequest, sendBeforeEpochMs: number): Promise<EngineCompletionResult> {
  const taskId = requireOccurrence(request.completion.taskId, "taskId");
  const values = request.completion.values.map((binding) => ({
    name: requireWireString(binding.name, "values.name"),
    value: snapshotValue(binding.value, "values.value"),
  }));
  const { host, hostingProcessInstanceId } = request;
  const locator = parseEngineProcessLocator(request.locator);
  const result = await submitCommand(host, locator, hostingProcessInstanceId, {
    kind: "command",
    commandId: requireWireString(request.completion.commandId, "commandId"),
    occurrence: taskId,
    action: { kind: "completeUserTask", values: values as unknown as JsonValue },
  }, sendBeforeEpochMs);
  if (result.kind !== "semantic" || result.code === null || !engineMissingValueCodes.includes(result.code)) return result;
  const missing = await missingEntries(host, locator, hostingProcessInstanceId, taskId, values.map(({ name }) => name));
  return missing.length === 0 ? result : { ...result, missing };
}
