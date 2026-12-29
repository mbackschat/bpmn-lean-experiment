/**
 * Human work: the open User Task waits of a process, one task's detail with selected process variables, and task
 * completion as the kernel's `completeUserTask` command on the task's occurrence.
 */
import { requireWireString, snapshotValue, type EngineBinding, type EngineOccurrenceId, type JsonValue } from "./common.js";
import type { EngineHost } from "./host.js";
import {
  ObservedKind,
  observeProcess,
  requireOccurrence,
  sameOccurrence,
  submitCommand,
  type EngineCommandResult,
} from "./process-observation.js";
import { EngineObservationIntegrityError, engineVariables, type EngineUserTaskWait } from "./open-waits.js";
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

export type EngineWorkCompletion = Readonly<{
  commandId: string;
  taskId: EngineOccurrenceId;
  values: readonly EngineBinding[];
}>;

export type EngineCompleteWorkRequest = EngineOpenWorkRequest & Readonly<{ completion: EngineWorkCompletion }>;

export async function observeOpenWork(request: EngineOpenWorkRequest): Promise<EngineOpenWorkResult> {
  const observed = await observeProcess(request.host, parseEngineProcessLocator(request.locator), request.hostingProcessInstanceId);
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
 * The task's detail and, in the requested order, those requested variables that the task's own process instance has at its
 * top level: for a task of a called process the called instance, whose variables are not its caller's. A nearer variable
 * of the same name, which completion then writes, is not shown.
 */
export async function readWorkDetail(request: EngineWorkDetailRequest): Promise<EngineWorkDetailResult> {
  const taskId = requireOccurrence(request.taskId, "taskId");
  const names = request.inputVariableNames.map((name) => requireWireString(name, "inputVariableNames"));
  const observed = await observeProcess(request.host, parseEngineProcessLocator(request.locator), request.hostingProcessInstanceId);
  switch (observed.kind) {
    case ObservedKind.Running: {
      const task = observed.waits.userTasks.find((wait) => sameOccurrence(wait.id, taskId));
      if (task === undefined) return { status: EngineWorkDetailStatus.NotFound };
      try {
        const variables = engineVariables(observed.state, task.definition === null ? null : task.id.processInstanceId);
        const inputVariables = names.flatMap((name) => variables.filter((binding) => binding.name === name));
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

/** Completes the task with the submitted values; the kernel judges the command against the current state (`submitCommand`). */
export function completeWork(request: EngineCompleteWorkRequest, sendBeforeEpochMs: number): Promise<EngineCommandResult> {
  const taskId = requireOccurrence(request.completion.taskId, "taskId");
  const values = request.completion.values.map((binding) => ({
    name: requireWireString(binding.name, "values.name"),
    value: snapshotValue(binding.value, "values.value"),
  }));
  return submitCommand(request.host, parseEngineProcessLocator(request.locator), request.hostingProcessInstanceId, {
    kind: "command",
    commandId: requireWireString(request.completion.commandId, "commandId"),
    occurrence: taskId,
    action: { kind: "completeUserTask", values: values as unknown as JsonValue },
  }, sendBeforeEpochMs);
}
