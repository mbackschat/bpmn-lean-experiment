import {
  structuredTaskFormSchemaVersion,
  type PublicEmptyCompletion,
  type PublicFormField,
  type PublicFormValue,
  type PublicTaskDetail,
  type PublicWorkTask,
  type PublicWorkTaskId,
} from "@bpmn-lean/platform-contracts";

import { formValueVersion, publicFormValueOf } from "./engine-form-value.js";
import type { EngineInputVariable } from "./engine-form-value.js";
import { catalogIdentityFor } from "./human-task-catalog-reader.js";
import {
  readStructuredCurrentFieldValues,
} from "./structured-form-computation.js";
import {
  type ActorVisibleSystemWorkTask,
  type ExactCurrentActorVisibleWorkTask,
  type WorkExactTaskDetailReader,
  type WorkStructuredTaskReader,
  type WorkVisibleTaskReader,
  unreadableTasks,
  WorkSnapshotUnavailableError,
  WorkTaskNotKnownError,
} from "./work-service.js";

export type WorkDetailGatewayPort = Readonly<{
  readWorkDetail(request: Readonly<{
    locator: string;
    hostingProcessInstanceId: string;
    taskId: PublicWorkTaskId;
    inputVariableNames: readonly string[];
  }>): Promise<
    | Readonly<{
        status: "found";
        detail: Readonly<{
          task: PublicWorkTask["task"];
          inputVariables: readonly EngineInputVariable[];
        }>;
      }>
    | Readonly<{ status: "unreadable"; cause: unknown }>
    | Readonly<{ status: "notFound" | "closed" | "unknown" | "unavailable" }>
  >;
}>;

type WorkTaskDetailServiceOptions = Readonly<{
  work: (WorkVisibleTaskReader & WorkStructuredTaskReader) | WorkExactTaskDetailReader;
  gateway: WorkDetailGatewayPort;
  /** What completing this task, which has no form, means beyond its end (`emptyCompletion`); without it nobody can tell. */
  emptyCompletion?: (task: ActorVisibleSystemWorkTask) => Promise<PublicEmptyCompletion | undefined>;
}>;

export type ActorVisibleWorkTaskDetail = ActorVisibleSystemWorkTask & Readonly<{
  detail: PublicTaskDetail;
}>;

/** Projects one freshly visible engine task and its exact declared input value. */
export class WorkTaskDetailService {
  readonly #options: WorkTaskDetailServiceOptions;

  constructor(options: WorkTaskDetailServiceOptions) {
    this.#options = options;
  }

  async getTaskDetail(taskId: PublicWorkTaskId): Promise<PublicTaskDetail | null> {
    const visible = await this.findVisibleTaskDetail(taskId);
    return visible?.detail ?? null;
  }

  async findVisibleTaskDetail(
    taskId: PublicWorkTaskId,
  ): Promise<ActorVisibleWorkTaskDetail | null> {
    let current: ActorVisibleSystemWorkTask;
    let inputVariables: readonly unknown[];
    if (isExactTaskDetailReader(this.#options.work)) {
      const exact = await this.#options.work.findVisibleTaskDetail(
        structuredClone(taskId),
      );
      if (exact === null) return null;
      current = withoutInputVariables(exact);
      inputVariables = exact.inputVariables;
    } else {
      const listed = await this.#options.work.findVisibleTask(structuredClone(taskId));
      if (listed === null) return null;
      const visible = await withItsForm(listed, this.#options.work);
      const result = await this.#readDetail(visible, inputVariableNamesFor(visible));
      if (result === null) return null;
      current = visible;
      inputVariables = result.inputVariables;
    }

    const structuredTask = current.structuredTask;
    if (structuredTask !== null) {
      const fields = readable(() => readStructuredCurrentFieldValues(structuredTask.taskDefinition, inputVariables));
      return {
        ...current,
        detail: {
          workTask: current.publicTask,
          form: {
            schemaVersion: structuredTaskFormSchemaVersion,
            catalogIdentity: structuredTask.catalogIdentity,
            taskDefinition: structuredTask.taskDefinition,
            fields,
            valueVersions: fields.map(({ key, currentValue }, index) =>
              formValueVersion(currentValue, valueNamed(inputVariables, key), structuredTask.taskDefinition.form.fields[index]?.defaultValue)),
          },
        },
      };
    }
    const metadata = current.task.metadata;
    if (metadata === undefined || !("form" in metadata)) {
      if (inputVariables.length !== 0) {
        throw new WorkSnapshotUnavailableError(new TypeError("a task without a form has input variables"));
      }
      const { emptyCompletion: meaningOf } = this.#options;
      const emptyCompletion = meaningOf === undefined ? { kind: "notKnown" } as const : await meaningOf(current);
      return {
        ...current,
        detail: { workTask: current.publicTask, form: null, ...(emptyCompletion === undefined ? {} : { emptyCompletion }) },
      };
    }
    const field = projectField(metadata.form.fields[0], inputVariables);
    return {
      ...current,
      detail: {
        workTask: current.publicTask,
        form: { fields: [field], valueVersions: [formValueVersion(field.currentValue, valueNamed(inputVariables, field.key))] },
      },
    };
  }

  async #readDetail(
    current: ActorVisibleSystemWorkTask,
    inputVariableNames: readonly string[],
  ): Promise<Readonly<{ inputVariables: readonly unknown[] }> | null> {
    const result = await this.#options.gateway.readWorkDetail({
      locator: current.registration.locator,
      hostingProcessInstanceId: current.registration.instance.processInstanceId,
      taskId: current.task.id,
      inputVariableNames,
    });
    switch (result.status) {
      case "notFound":
      case "closed":
        return null;
      case "unknown":
      case "unavailable":
        throw new WorkTaskNotKnownError();
      case "unreadable":
        throw unreadableTasks(current.registration, result.cause);
      case "found":
        if (!sameTask(result.detail.task, current.task)) {
          throw new WorkTaskNotKnownError();
        }
        return { inputVariables: result.detail.inputVariables };
    }
  }
}

/** A listed task without a form may be one whose catalog could not be read for the list (`readListedHumanTaskDefinition`). */
async function withItsForm(listed: ActorVisibleSystemWorkTask, work: WorkStructuredTaskReader): Promise<ActorVisibleSystemWorkTask> {
  const { registration: { instance }, task: { id }, publicTask } = listed;
  if (listed.structuredTask !== null || id.processInstanceId !== instance.processInstanceId) return listed;
  const structuredTask = await work.readStructuredTask(catalogIdentityFor(instance), id.elementId);
  return structuredTask === null ? listed : {
    ...listed,
    structuredTask,
    publicTask: { ...publicTask, catalogPresentation: { worklistPriority: structuredTask.taskDefinition.worklistPriority } },
  };
}

function isExactTaskDetailReader(
  reader: (WorkVisibleTaskReader & WorkStructuredTaskReader) | WorkExactTaskDetailReader,
): reader is WorkExactTaskDetailReader {
  return "findVisibleTaskDetail" in reader;
}

function inputVariableNamesFor(current: ActorVisibleSystemWorkTask): readonly string[] {
  if (current.structuredTask !== null) {
    return current.structuredTask.taskDefinition.form.fields
      .map(({ key }) => key)
      .toSorted(compareStrings);
  }
  const metadata = current.task.metadata;
  return metadata !== undefined && "form" in metadata
    ? [metadata.form.fields[0].key]
    : [];
}

function withoutInputVariables(
  exact: ExactCurrentActorVisibleWorkTask,
): ActorVisibleSystemWorkTask {
  const { inputVariables: _inputVariables, ...current } = exact;
  return current;
}

function projectField(
  declared: Readonly<{ key: string; type: "string" | "boolean" }>,
  variables: readonly unknown[],
): PublicFormField {
  if (variables.length > 1) {
    throw new WorkSnapshotUnavailableError(new TypeError("a form field has several input variables"));
  }
  const value = variables[0] === undefined
    ? { kind: "absent" } as const
    : decodeVariable(variables[0], declared.key);
  switch (declared.type) {
    case "string": {
      const exact = { key: declared.key, type: declared.type } as const;
      switch (value.kind) {
        case "absent":
        case "null":
        case "string":
          return { ...exact, currentValue: value, compatibility: "compatible" };
        case "boolean":
        case "integer":
        case "stringList":
        case "unsupported":
          return { ...exact, currentValue: value, compatibility: "incompatible" };
      }
    }
    case "boolean": {
      const exact = { key: declared.key, type: declared.type } as const;
      switch (value.kind) {
        case "absent":
        case "null":
        case "boolean":
          return { ...exact, currentValue: value, compatibility: "compatible" };
        case "string":
        case "integer":
        case "stringList":
        case "unsupported":
          return { ...exact, currentValue: value, compatibility: "incompatible" };
      }
    }
  }
}

function valueNamed(variables: readonly unknown[], name: string): unknown {
  const variable = variables.find((candidate) => isExactRecord(candidate, ["name", "value"]) && candidate.name === name);
  return isExactRecord(variable, ["name", "value"]) ? variable.value : undefined;
}

function decodeVariable(value: unknown, expectedName: string): PublicFormValue {
  return readable(() => {
    if (!isExactRecord(value, ["name", "value"]) || value.name !== expectedName) {
      throw new TypeError("the input variable is not the form field's");
    }
    return publicFormValueOf(value.value);
  });
}

/** The value `read` finds, or the snapshot's unavailability with why it cannot be read. */
function readable<T>(read: () => T): T {
  try {
    return read();
  } catch (error: unknown) {
    throw new WorkSnapshotUnavailableError(error);
  }
}

function isExactRecord(
  value: unknown,
  keys: readonly string[],
): value is Record<string, unknown> {
  return isRecord(value) && hasExactKeys(value, keys);
}

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function hasExactKeys(
  value: Record<string, unknown>,
  expected: readonly string[],
): boolean {
  const keys = Object.keys(value).sort();
  return keys.length === expected.length &&
    [...expected].sort().every((key, index) => keys[index] === key);
}

function sameTask(
  left: PublicWorkTask["task"],
  right: PublicWorkTask["task"],
): boolean {
  return JSON.stringify(left) === JSON.stringify(right);
}

function compareStrings(left: string, right: string): number {
  const leftScalars = [...left];
  const rightScalars = [...right];
  for (let index = 0; index < Math.min(leftScalars.length, rightScalars.length); index += 1) {
    const difference = Number(leftScalars[index]?.codePointAt(0)) -
      Number(rightScalars[index]?.codePointAt(0));
    if (difference !== 0) return difference;
  }
  return leftScalars.length - rightScalars.length;
}
