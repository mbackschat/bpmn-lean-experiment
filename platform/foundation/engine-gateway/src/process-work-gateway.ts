/**
 * Product 2's representation-free gateway for current human work: the engine's open User Task waits as Work tasks,
 * one task's detail with selected process variables, and completion.
 */
import {
  completeWork,
  engineComputedValueCodes,
  engineProcessLocatorForCanonicalProcess,
  engineEntriesExpectedCode,
  engineTaskNotOpenCode,
  engineTooManyStepsCodes,
  engineTooManyTimersCode,
  engineTooMuchDataCodes,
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
  type EngineOpenWorkResult,
  type EngineUserTaskWait,
} from "@bpmn-lean/engine-api";
import { CompletionRefusalReason } from "@bpmn-lean/platform-contracts";
import type { PublicWorkTask, UnsupportedTask, VariableBinding as PlatformVariableBinding } from "@bpmn-lean/platform-contracts";

import { unsupportedEntry, unsupportedTaskReason } from "./entry-facts.js";
import { engineBindings, occurrenceId } from "./gateway-context.js";
import { processCommandResult, type ProcessCommandOutcome, type ProcessCommandResult } from "./process-command-result.js";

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
 * What a Work completion gives a name: the engine's `kept` for a value it reads itself as it completes the task, or one of
 * the value arms Product 2 Work forms carry. The engine's Decimal, List and Map arms stay out until a Product 2 form
 * journey selects them, so they cannot reach the engine through Work.
 */
export type ProcessWorkCompletionValue = PlatformVariableBinding["value"] | Readonly<{ kind: "kept" }>;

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

/** What an operator looks for when a person reports a refused completion. It holds no submitted value. */
export type RefusedCompletion = Readonly<{
  actionId: string;
  hostingProcessInstanceId: string;
  taskProcessInstanceId: string;
  elementId: string;
  activation: number;
  outcome: Exclude<ProcessCommandOutcome, "committed">;
  /** The engine's refusal code, without a text that follows it (`codeWord`); `null` where it gave none. */
  code: string | null;
  reason: CompletionRefusalReason | null;
}>;

/** How many refused actions are remembered as told: one whose earlier answer was lost is sent, and refused, again and again. */
const toldRefusals = 1_000;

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
  const called = calledProcessOf(wait);
  if (group === undefined) return { id, name: detail.name, state: "active", ...called };
  const assignment = { candidates: [{ kind: "group", id: group }] } as const;
  if (field === undefined) return { id, name: detail.name, state: "active", metadata: { assignment }, ...called };
  return {
    id,
    name: detail.name,
    state: "active",
    ...called,
    metadata: { assignment, form: { fields: [{ key: field.key, type: field.type as "string" | "boolean" }] } },
  };
}

export function processOpenWork(result: EngineOpenWorkResult): ProcessWorkObservationResult {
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

/** The called process that another file brought. One of the caller's own file has neither a version nor a file of its own. */
function calledProcessOf({ definition }: EngineUserTaskWait): Pick<ProcessWorkTask, "calledProcess"> {
  if (definition === null || definition.version === null || definition.sourceSha256 === null) return {};
  return { calledProcess: { processId: definition.key, version: definition.version, sourceSha256: definition.sourceSha256 } };
}

export class BpmnProcessWorkGateway {
  readonly #host: EngineHost;
  readonly #reportRefused: (refused: RefusedCompletion) => void;
  readonly #told = new Set<string>();

  /** `reportRefused` is told each refused completion once, since neither its answer nor the audit holds the engine's code. */
  constructor(host: EngineHost, reportRefused: (refused: RefusedCompletion) => void = () => undefined) {
    this.#host = host;
    this.#reportRefused = reportRefused;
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
    return processOpenWork(result);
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
        values: request.stimulus.submittedValues.map(({ name, value }) =>
          value.kind === "kept" ? { name, value } : engineBindings([{ name, value }])[0]!),
      },
    }, sendBeforeEpochMs));
    if (result.kind !== "semantic") return result;
    const { kind, commandId, outcome, code } = result;
    const reason = refusalReason(code);
    if (outcome !== "committed") this.#tell(request, outcome, code, reason);
    return { kind, commandId, outcome, reason };
  }

  #tell({ hostingProcessInstanceId, stimulus: { commandId: actionId, taskId } }: ProcessWorkCompletionRequest,
    outcome: RefusedCompletion["outcome"], code: string | null, reason: CompletionRefusalReason | null): void {
    if (this.#told.has(actionId)) return;
    const [oldest] = this.#told;
    if (this.#told.size >= toldRefusals && oldest !== undefined) this.#told.delete(oldest);
    this.#told.add(actionId);
    try {
      this.#reportRefused({
        actionId, hostingProcessInstanceId, taskProcessInstanceId: taskId.processInstanceId, elementId: taskId.elementId,
        activation: taskId.activation, outcome, code: code === null ? null : codeWord(code), reason,
      });
    } catch {
      // The answer must not depend on whether its report succeeds.
    }
  }
}

/** The word a code begins with, since what follows it, as in `malformed-stimulus: …`, can quote a submitted value. */
function codeWord(code: string): string {
  const word = /^[\w.-]{0,100}/u.exec(code)?.[0] ?? "";
  return word === code ? code : `${word}…`;
}

function refusalReason(code: string | null): CompletionRefusalReason | null {
  if (code === null) return null;
  if (code === engineTaskNotOpenCode) return CompletionRefusalReason.TaskNotOpen;
  if (code === engineEntriesExpectedCode) return CompletionRefusalReason.EntriesExpected;
  if (engineValueTooLargeCodes.includes(code)) return CompletionRefusalReason.ValueTooLarge;
  if (engineComputedValueCodes.includes(code)) return CompletionRefusalReason.ResultNotStorable;
  if (engineTooMuchDataCodes.includes(code)) return CompletionRefusalReason.TooMuchData;
  if (engineTooManyStepsCodes.includes(code)) return CompletionRefusalReason.TooManySteps;
  return code === engineTooManyTimersCode ? CompletionRefusalReason.TooManyTimers : null;
}
