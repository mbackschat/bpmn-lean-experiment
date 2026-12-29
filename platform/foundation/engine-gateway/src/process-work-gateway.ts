/**
 * Product 2's representation-free gateway for current human work: the engine's open User Task waits as Work tasks,
 * one task's detail with selected process variables, and completion.
 */
import {
  completeWork,
  engineInstanceDataTooLargeCodes,
  engineProcessLocatorForCanonicalProcess,
  engineTaskNotOpenCode,
  engineTooManyTimersCode,
  engineValueTooLargeCodes,
  observeOpenWork,
  parseEngineProcessLocator,
  readWorkDetail,
  serializeEngineProcessLocator,
  EngineOpenWorkStatus,
  EngineWorkDetailStatus,
  type EngineBinding,
  type EngineHost,
  type EngineObservationIntegrityError,
  type EngineOccurrenceId,
  type EngineUserTaskWait,
} from "@bpmn-lean/engine-api";
import { CompletionRefusalReason } from "@bpmn-lean/platform-contracts";
import type { PublicWorkTask, UnsupportedTask, VariableBinding as PlatformVariableBinding } from "@bpmn-lean/platform-contracts";

import { unsupportedEntry, unsupportedTaskReason } from "./entry-facts.js";
import { engineBindings, occurrenceId } from "./gateway-context.js";
import { processCommandResult, type ProcessCommandResult } from "./process-command-result.js";

export const ProcessWorkObservationStatus = EngineOpenWorkStatus;
export const ProcessWorkDetailStatus = EngineWorkDetailStatus;

/** One open User Task as the Work contract presents it. */
export type ProcessWorkTask = PublicWorkTask["task"];

export type ProcessWorkObservationResult =
  | Readonly<{
      status: EngineOpenWorkStatus.Open;
      openUserTasks: readonly ProcessWorkTask[];
      unsupportedTasks: readonly UnsupportedTask[];
    }>
  | Readonly<{ status: EngineOpenWorkStatus.Unreadable; cause: EngineObservationIntegrityError }>
  | Readonly<{ status: EngineOpenWorkStatus.Closed | EngineOpenWorkStatus.Unknown | EngineOpenWorkStatus.Unavailable }>;

export type ProcessWorkDetailResult =
  | Readonly<{
      status: EngineWorkDetailStatus.Found;
      detail: Readonly<{ task: ProcessWorkTask; inputVariables: readonly EngineBinding[] }>;
    }>
  | Readonly<{ status: EngineWorkDetailStatus.Unreadable; cause: EngineObservationIntegrityError }>
  | Readonly<{
      status: EngineWorkDetailStatus.NotFound | EngineWorkDetailStatus.Closed | EngineWorkDetailStatus.Unknown |
        EngineWorkDetailStatus.Unavailable;
    }>;

/** Private stored form of a Product 1 locator. It carries no public host identity. */
export type SerializedProcessWorkLocator = string;

export type ProcessWorkObservationRequest = Readonly<{
  locator: SerializedProcessWorkLocator;
  hostingProcessInstanceId: string;
}>;

export type ProcessWorkDetailRequest = ProcessWorkObservationRequest & Readonly<{
  taskId: EngineOccurrenceId;
  inputVariableNames: readonly string[];
}>;

/**
 * The value arms Product 2 Work forms carry. The engine's Decimal, List and Map arms stay out until a Product 2 form
 * journey selects them, so they cannot reach the engine through Work.
 */
export type ProcessWorkCompletionValue = PlatformVariableBinding["value"];

export type ProcessWorkCompletionRequest = ProcessWorkObservationRequest & Readonly<{
  stimulus: Readonly<{
    kind: "completeUserTaskInstance";
    commandId: string;
    taskId: EngineOccurrenceId;
    submittedValues: ReadonlyArray<Readonly<{ name: string; value: ProcessWorkCompletionValue }>>;
  }>;
}>;

/** The engine's verdict on a completion, its refusal code told as the contract's reason, or `null` where none fits it. */
export type ProcessWorkCompletionResult =
  | Exclude<ProcessCommandResult, { kind: "semantic" }>
  | (Omit<Extract<ProcessCommandResult, { kind: "semantic" }>, "code"> & Readonly<{ reason: CompletionRefusalReason | null }>);

/**
 * The Work task of one open User Task wait, or the notice of one whose assignment or form Work cannot present
 * (`entry-facts.ts`).
 */
export function processWorkTask(wait: EngineUserTaskWait): ProcessWorkTask | UnsupportedTask {
  const { detail } = wait;
  const reason = unsupportedTaskReason(detail);
  if (reason !== null) return unsupportedEntry(wait.id, reason);
  const [group] = detail.candidateGroups;
  const [field] = detail.formFields;
  const id = occurrenceId(wait.id);
  if (group === undefined) return { id, name: detail.name, state: "active" };
  const assignment = { candidates: [{ kind: "group", id: group }] } as const;
  if (field === undefined) return { id, name: detail.name, state: "active", metadata: { assignment } };
  return {
    id,
    name: detail.name,
    state: "active",
    metadata: { assignment, form: { fields: [{ key: field.key, type: field.type as "string" | "boolean" }] } },
  };
}

export class BpmnProcessWorkGateway {
  readonly #host: EngineHost;

  constructor(host: EngineHost) {
    this.#host = host;
  }

  canonicalLocator(processInstanceId: string): SerializedProcessWorkLocator {
    return serializeEngineProcessLocator(engineProcessLocatorForCanonicalProcess(this.#host.population.population, processInstanceId));
  }

  async observeOpenWork(request: ProcessWorkObservationRequest): Promise<ProcessWorkObservationResult> {
    const result = await observeOpenWork({
      host: this.#host,
      locator: parseEngineProcessLocator(request.locator),
      hostingProcessInstanceId: request.hostingProcessInstanceId,
    });
    if (result.status !== EngineOpenWorkStatus.Open) return result;
    const openUserTasks: ProcessWorkTask[] = [];
    const unsupportedTasks: UnsupportedTask[] = [];
    for (const wait of result.openUserTasks) {
      const task = processWorkTask(wait);
      if ("reason" in task) unsupportedTasks.push(task);
      else openUserTasks.push(task);
    }
    return { status: result.status, openUserTasks, unsupportedTasks };
  }

  async readWorkDetail(request: ProcessWorkDetailRequest): Promise<ProcessWorkDetailResult> {
    const result = await readWorkDetail({
      host: this.#host,
      locator: parseEngineProcessLocator(request.locator),
      hostingProcessInstanceId: request.hostingProcessInstanceId,
      taskId: request.taskId,
      inputVariableNames: request.inputVariableNames,
    });
    if (result.status !== EngineWorkDetailStatus.Found) return result;
    const task = processWorkTask(result.detail.task);
    // An update since the list was read can give the task a fact Work cannot present: Work then holds no such task.
    if ("reason" in task) return { status: EngineWorkDetailStatus.NotFound };
    return { status: result.status, detail: { task, inputVariables: result.detail.inputVariables } };
  }

  /** From `sendBeforeEpochMs` on nothing is sent any more; `Infinity` for a caller that never gives up (`submitCommand`). */
  async completeWork(request: ProcessWorkCompletionRequest, sendBeforeEpochMs: number): Promise<ProcessWorkCompletionResult> {
    const result = processCommandResult(await completeWork({
      host: this.#host,
      locator: parseEngineProcessLocator(request.locator),
      hostingProcessInstanceId: request.hostingProcessInstanceId,
      completion: {
        commandId: request.stimulus.commandId,
        taskId: request.stimulus.taskId,
        values: engineBindings(request.stimulus.submittedValues),
      },
    }, sendBeforeEpochMs));
    return result.kind === "semantic"
      ? { kind: result.kind, commandId: result.commandId, outcome: result.outcome, reason: refusalReason(result.code) }
      : result;
  }
}

function refusalReason(code: string | null): CompletionRefusalReason | null {
  if (code === null) return null;
  if (code === engineTaskNotOpenCode) return CompletionRefusalReason.TaskNotOpen;
  if (engineValueTooLargeCodes.includes(code)) return CompletionRefusalReason.ValueTooLarge;
  if (engineInstanceDataTooLargeCodes.includes(code)) return CompletionRefusalReason.InstanceTooLarge;
  return code === engineTooManyTimersCode ? CompletionRefusalReason.TooManyTimers : null;
}
