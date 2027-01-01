import {
  DiagnosedFailure,
  FailureDiagnosis,
  UndecodableValueError,
  decodePublicProcessInstanceIdentity,
  decodePublicFormValue,
  decodeValueVersions,
  decodePublicWorkTaskId,
  decodeWorkAuditEvent,
  decodeWorkClaimResult,
  decodeWorkCompletionResult,
  decodeWorkReleaseResult,
  engineValueMaximumBytes,
  parseStrictJson,
  workCompletionCanonicalJsonByteLength,
  workCompletionPatchByteLimit,
} from "@bpmn-lean/platform-contracts";
import type {
  PublicProcessInstanceIdentity,
  WorkAuditEvent,
  WorkCompletionResult,
} from "@bpmn-lean/platform-contracts";
import {
  WorkRepositoryIntegrityError,
  WorkRepositoryStoredValueError,
} from "./work-contracts.js";
import type {
  ConfirmedProcessWorkPublication,
  StoredWorkClaimReleaseAction,
  StoredWorkCompletionAction,
  WorkCompletionBinding,
  WorkCompletionOutcomeInput,
  WorkKeptValue,
  WorkProcessObservation,
  WorkSubmittedField,
  WorkTaskReference,
} from "./work-contracts.js";

const observations = new Set<WorkProcessObservation>([
  "active",
  "closed",
  "indeterminate",
]);
const completionStates = new Set([
  "reserved",
  "submitting",
  "committed",
  "rejected",
  "indeterminate",
]);

export function snapshotPublication(
  publication: ConfirmedProcessWorkPublication,
): ConfirmedProcessWorkPublication {
  requireExactKeys(publication, "confirmed Work publication", ["instance", "locator"]);
  return {
    instance: decodePublicProcessInstanceIdentity(publication.instance),
    locator: requireString(publication.locator, "locator"),
  };
}

/** What `decode` makes of a stored value. Only a value that cannot be read is told as one: a mistake in a decoder stays the failure it is. */
export function storedWorkValue<Value>(decode: () => Value): Value {
  try {
    return decode();
  } catch (error: unknown) {
    throw isUndecodable(error) ? new WorkRepositoryStoredValueError(error) : error;
  }
}

/** Whether `error` tells of damage in what is stored, and of no mistake in the program. */
export function isStoredWorkDamage(error: unknown): boolean {
  return isUndecodable(error) || error instanceof WorkRepositoryStoredValueError || error instanceof WorkRepositoryIntegrityError;
}

/** What the log tells of an instance that a list goes on without: that its tasks are damaged where that is known, and otherwise a mistake in the program. */
export function leftOutTasks(processInstanceId: string, cause: unknown): DiagnosedFailure {
  return new DiagnosedFailure(isStoredWorkDamage(cause) ? FailureDiagnosis.OpenTasksUnreadable : FailureDiagnosis.RecordNotUnderstood, { processInstanceId, cause });
}

/** `parseStrictJson` tells a text that is no JSON as a SyntaxError. */
function isUndecodable(error: unknown): boolean {
  return error instanceof UndecodableValueError || error instanceof SyntaxError;
}

export function decodeStoredPublicInstance(value: unknown): PublicProcessInstanceIdentity {
  return storedWorkValue(() => decodeCanonicalStoredJson(value, "public_instance_json", decodePublicProcessInstanceIdentity));
}

export function snapshotTaskReference(task: WorkTaskReference): WorkTaskReference {
  requireExactKeys(task, "Work task reference", ["hostingProcessInstanceId", "taskId"]);
  return {
    hostingProcessInstanceId: requireString(
      task.hostingProcessInstanceId,
      "hostingProcessInstanceId",
    ),
    taskId: decodePublicWorkTaskId(task.taskId, "Work task reference.taskId"),
  };
}

export function snapshotCompletionBinding(
  binding: WorkCompletionBinding,
): WorkCompletionBinding {
  requireRecord(binding, "Work completion binding");
  const common = snapshotCompletionBindingBase(binding);
  if ("submittedField" in binding) {
    requireExactKeys(binding, "Work completion binding", [
      "actionId",
      "actorId",
      "claimGeneration",
      "submittedField",
      "task",
    ]);
    return { ...common, submittedField: binding.submittedField === null ? null : snapshotSubmittedField(binding.submittedField) };
  }
  requireExactKeys(binding, "Work completion binding", [
    "actionId",
    "actorId",
    "claimGeneration",
    "structuredCompletion",
    "task",
  ]);
  return {
    ...common,
    structuredCompletion: snapshotStructuredCompletion(binding.structuredCompletion),
  };
}

function snapshotCompletionBindingBase(binding: WorkCompletionBinding) {
  return {
    actionId: requireString(binding.actionId, "completion actionId"),
    actorId: requireString(binding.actorId, "completion actorId"),
    task: snapshotTaskReference(binding.task),
    claimGeneration: requireNonnegativeSafeInteger(
      binding.claimGeneration,
      "completion claimGeneration",
    ),
  };
}

function snapshotStructuredCompletion(
  completion: Extract<WorkCompletionBinding, { structuredCompletion: unknown }>["structuredCompletion"],
): Extract<WorkCompletionBinding, { structuredCompletion: unknown }>["structuredCompletion"] {
  requireRecord(completion, "structured completion");
  requireExactKeys(completion, "structured completion", [
    "catalogIdentity",
    "resolutionActionId",
    ...(completion.shownVersions === undefined ? [] : ["shownVersions"]),
    "submittedKeys",
    "submittedValues",
  ]);
  const identity = completion.catalogIdentity;
  requireExactKeys(identity, "structured completion catalog identity", [
    "processId",
    "semanticProfile",
    "sourceSha256",
    "version",
  ]);
  const sourceSha256 = requireString(identity.sourceSha256, "catalog sourceSha256");
  if (!/^[0-9a-f]{64}$/u.test(sourceSha256)) {
    throw new UndecodableValueError("catalog sourceSha256 must be lowercase SHA-256");
  }
  if (!Array.isArray(completion.submittedValues) || completion.submittedValues.length === 0) {
    throw new UndecodableValueError("structured completion patch must be nonempty");
  }
  const submittedValues = completion.submittedValues.map((binding, index) => {
    requireExactKeys(binding, `structured completion binding ${index}`, ["key", "value"]);
    if (isKeptValue(binding.value)) {
      requireExactKeys(binding.value, `structured completion binding ${index}.value`, ["kind"]);
      return { key: requireString(binding.key, "structured completion key"), value: { kind: "kept" } satisfies WorkKeptValue };
    }
    const value = decodePublicFormValue(binding.value, `structured completion binding ${index}.value`);
    if (value.kind === "absent" || value.kind === "unsupported") {
      throw new UndecodableValueError("structured completion patch must contain submitted values");
    }
    const exact = { key: requireString(binding.key, "structured completion key"), value };
    if (workCompletionCanonicalJsonByteLength(value) > engineValueMaximumBytes ||
        workCompletionCanonicalJsonByteLength(exact) > 20_480) {
      throw new UndecodableValueError("structured completion binding exceeds its canonical ceiling");
    }
    return exact;
  });
  requireCanonicalOrder(submittedValues.map(({ key }) => key), "structured completion patch");
  if (workCompletionCanonicalJsonByteLength(submittedValues) > workCompletionPatchByteLimit) {
    throw new UndecodableValueError("structured completion patch exceeds its canonical ceiling");
  }
  return {
    catalogIdentity: {
      processId: requireString(identity.processId, "catalog processId"),
      version: requirePositiveSafeInteger(identity.version, "catalog version"),
      sourceSha256,
      semanticProfile: requireString(identity.semanticProfile, "catalog semanticProfile"),
    },
    resolutionActionId: requireString(
      completion.resolutionActionId,
      "structured completion resolutionActionId",
    ),
    ...(completion.shownVersions === undefined ? {} : { shownVersions: decodeValueVersions(completion.shownVersions, null, "structured completion shownVersions") }),
    submittedKeys: snapshotSubmittedKeys(completion.submittedKeys, submittedValues),
    submittedValues,
  };
}

function isKeptValue(value: unknown): value is WorkKeptValue {
  return typeof value === "object" && value !== null && "kind" in value && value.kind === "kept";
}

function snapshotSubmittedKeys(value: unknown, submittedValues: readonly Readonly<{ key: string }>[]): string[] {
  if (!Array.isArray(value)) throw new UndecodableValueError("structured completion submitted fields must be a list");
  const keys = value.map((key: unknown) => requireString(key, "structured completion submitted field"));
  requireCanonicalOrder(keys, "structured completion submitted fields");
  if (keys.some((key) => !submittedValues.some((binding) => binding.key === key))) {
    throw new UndecodableValueError("a submitted field of a structured completion has no value in its patch");
  }
  return keys;
}

function requireCanonicalOrder(keys: readonly string[], name: string): void {
  for (let index = 1; index < keys.length; index += 1) {
    if (compareStrings(keys[index - 1]!, keys[index]!) >= 0) {
      throw new UndecodableValueError(`${name} must be canonically ordered and unique`);
    }
  }
}

function snapshotSubmittedField(
  field: WorkSubmittedField,
): WorkSubmittedField {
  requireExactKeys(field, "submitted field", ["declaredType", "key", "value"]);
  const key = requireString(field.key, "submitted field key");
  const { value } = field;
  requireRecord(value, "submitted value");
  if ((value.kind === "null" || value.kind === "kept") && (field.declaredType === "string" || field.declaredType === "boolean")) {
    requireExactKeys(value, "submitted decision", ["kind"]);
    return { key, declaredType: field.declaredType, value: { kind: value.kind } };
  }
  if (field.declaredType === "string") {
    requireExactKeys(field.value, "submitted string value", ["kind", "value"]);
    if (field.value.kind !== "string") {
      throw new UndecodableValueError("submitted string field must carry a string value");
    }
    return {
      key,
      declaredType: "string",
      value: {
        kind: "string",
        value: requireWireString(field.value.value, "submitted string value"),
      },
    };
  }
  if (field.declaredType === "boolean") {
    requireExactKeys(field.value, "submitted Boolean value", ["kind", "value"]);
    if (field.value.kind !== "boolean" || typeof field.value.value !== "boolean") {
      throw new UndecodableValueError("submitted Boolean field must carry a Boolean value");
    }
    return {
      key,
      declaredType: "boolean",
      value: { kind: "boolean", value: field.value.value },
    };
  }
  throw new UndecodableValueError("submitted field declaredType is unsupported");
}

export function snapshotAuditEvent(event: WorkAuditEvent): WorkAuditEvent {
  return decodeWorkAuditEvent(structuredClone(event));
}

export function decodeStoredAuditEvent(value: unknown): WorkAuditEvent {
  return storedWorkValue(() => decodeCanonicalStoredJson(value, "event_json", decodeWorkAuditEvent));
}

export function requireAuditMatches(
  event: WorkAuditEvent,
  expected: Readonly<{
    actorId: string;
    task: WorkTaskReference;
    actionId: string;
    kind: "claim" | "release" | "completion";
    outcome: string;
    heldBy?: string;
  }>,
): void {
  if (
    event.actorId !== expected.actorId ||
    event.hostingProcessInstanceId !== expected.task.hostingProcessInstanceId ||
    !sameJson(event.taskId, expected.task.taskId) ||
    event.action.actionId !== expected.actionId ||
    event.action.kind !== expected.kind ||
    event.action.outcome !== expected.outcome ||
    (event.action.kind === "release" ? event.action.heldBy : undefined) !== expected.heldBy
  ) {
    throw new TypeError("Work audit event does not match its repository transition");
  }
}

export function completionResult(
  binding: WorkCompletionBinding,
  outcome: WorkCompletionOutcomeInput["outcome"],
): WorkCompletionResult {
  switch (outcome.kind) {
    case "committed":
      return {
        state: "committed",
        actionId: binding.actionId,
        taskId: binding.task.taskId,
      };
    case "semanticRejected":
      return {
        state: "rejected",
        actionId: binding.actionId,
        taskId: binding.task.taskId,
        engineResult: { kind: "semantic", outcome: outcome.outcome, ...(outcome.reason === undefined ? {} : { reason: outcome.reason }), ...(outcome.names === undefined ? {} : { names: [...outcome.names] }) },
      };
    case "processClosed":
    case "notTaken":
      return {
        state: "rejected",
        actionId: binding.actionId,
        taskId: binding.task.taskId,
        engineResult: { ...outcome },
      };
    case "indeterminate":
      return {
        state: "indeterminate",
        actionId: binding.actionId,
        taskId: binding.task.taskId,
      };
  }
}

export function decodeStoredCompletionAction(
  bindingJson: unknown,
  stateValue: unknown,
  resultJson: unknown,
): StoredWorkCompletionAction {
  return storedWorkValue(() => {
    const binding = decodeCanonicalStoredJson(
      bindingJson,
      "binding_json",
      (value) => snapshotCompletionBinding(value as WorkCompletionBinding),
    );
    const state = requireCompletionState(stateValue);
    const result = resultJson === null
      ? null
      : decodeCanonicalStoredJson(
        resultJson,
        "result_json",
        decodeWorkCompletionResult,
      );
    if (
      (state === "committed" && result?.state !== "committed") ||
      (state === "rejected" && result?.state !== "rejected") ||
      (state === "indeterminate" && result?.state !== "indeterminate") ||
      ((state === "reserved" || state === "submitting") &&
        result !== null && result.state !== "indeterminate") ||
      (result !== null &&
        (result.actionId !== binding.actionId || !sameJson(result.taskId, binding.task.taskId)))
    ) {
      throw new UndecodableValueError("stored completion result disagrees with its lifecycle state");
    }
    return { binding, state, result };
  });
}

/**
 * Requires the identity columns a stored completion was read with to be those of its binding. The stores select and
 * constrain completions by the columns and submit by the binding, so one of which the two disagree is damaged.
 */
export function requireCompletionColumns(
  binding: WorkCompletionBinding,
  stored: Readonly<Record<
    | "action_id"
    | "actor_id"
    | "hosting_process_instance_id"
    | "task_process_instance_id"
    | "element_id"
    | "activation"
    | "claim_generation",
    unknown
  >>,
): void {
  const { hostingProcessInstanceId, taskId } = binding.task;
  if (
    stored.action_id !== binding.actionId ||
    stored.actor_id !== binding.actorId ||
    stored.hosting_process_instance_id !== hostingProcessInstanceId ||
    stored.task_process_instance_id !== taskId.processInstanceId ||
    stored.element_id !== taskId.elementId ||
    stored.activation !== taskId.activation ||
    stored.claim_generation !== binding.claimGeneration
  ) {
    throw new WorkRepositoryIntegrityError("stored completion binding disagrees with redundant columns");
  }
}

export function decodeStoredClaimReleaseAction(
  actionIdValue: unknown,
  kindValue: unknown,
  actorIdValue: unknown,
  hostingProcessInstanceIdValue: unknown,
  taskProcessInstanceIdValue: unknown,
  elementIdValue: unknown,
  activationValue: unknown,
  generationValue: unknown,
  resultJson: unknown,
): StoredWorkClaimReleaseAction {
  return storedWorkValue(() => {
    const actionId = requireString(actionIdValue, "stored action_id");
    const actorId = requireString(actorIdValue, "stored action actor_id");
    const task = snapshotTaskReference({
      hostingProcessInstanceId: requireString(
        hostingProcessInstanceIdValue,
        "stored action hosting_process_instance_id",
      ),
      taskId: {
        processInstanceId: requireString(
          taskProcessInstanceIdValue,
          "stored action task_process_instance_id",
        ),
        elementId: requireString(elementIdValue, "stored action element_id"),
        activation: requirePositiveSafeInteger(
          activationValue,
          "stored action activation",
        ),
      },
    });
    const generation = requireNonnegativeSafeInteger(
      generationValue,
      "stored action input_generation",
    );
    switch (kindValue) {
      case "claim": {
        const result = decodeCanonicalStoredJson(
          resultJson,
          "stored action result_json",
          decodeWorkClaimResult,
        );
        if (
          !sameJson(result.taskId, task.taskId) ||
          result.claim.actorId !== actorId ||
          result.claim.generation !== generation + 1
        ) {
          throw new UndecodableValueError("stored claim result disagrees with its binding");
        }
        return {
          binding: { actionId, actorId, task, kind: "claim", expectedGeneration: generation },
          result,
        };
      }
      case "release": {
        const result = decodeCanonicalStoredJson(
          resultJson,
          "stored action result_json",
          decodeWorkReleaseResult,
        );
        if (
          !sameJson(result.taskId, task.taskId) ||
          result.claimGeneration !== generation + 1 ||
          result.released !== true
        ) {
          throw new UndecodableValueError("stored release result disagrees with its binding");
        }
        return {
          binding: { actionId, actorId, task, kind: "release", generation, ...(result.heldBy === undefined ? {} : { heldBy: result.heldBy }) },
          result,
        };
      }
      default:
        throw new UndecodableValueError("stored action kind is invalid");
    }
  });
}

export function requireObservation(value: unknown): WorkProcessObservation {
  if (typeof value !== "string" || !observations.has(value as WorkProcessObservation)) {
    throw new UndecodableValueError("Work observation classification is invalid");
  }
  return value as WorkProcessObservation;
}

export function requireString(value: unknown, label: string): string {
  if (typeof value !== "string" || value.length === 0 || !value.isWellFormed()) {
    throw new UndecodableValueError(`${label} must be nonempty well-formed Unicode`);
  }
  return value;
}

export function requireWireString(value: unknown, label: string): string {
  if (typeof value !== "string" || !value.isWellFormed()) {
    throw new UndecodableValueError(`${label} must be well-formed Unicode`);
  }
  return value;
}

export function requireNonnegativeSafeInteger(value: unknown, label: string): number {
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value < 0) {
    throw new UndecodableValueError(`${label} must be a nonnegative safe integer`);
  }
  return value;
}

export function requirePositiveSafeInteger(value: unknown, label: string): number {
  if (typeof value === "bigint") value = Number(value);
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value <= 0) {
    throw new UndecodableValueError(`${label} must be a positive safe integer`);
  }
  return value;
}

export function sameJson(left: unknown, right: unknown): boolean {
  return JSON.stringify(left) === JSON.stringify(right);
}

function decodeCanonicalStoredJson<Value>(
  value: unknown,
  label: string,
  decode: (parsed: unknown) => Value,
): Value {
  const encoded = requireString(value, label);
  const decoded = decode(parseStrictJson(new TextEncoder().encode(encoded)));
  if (JSON.stringify(decoded) !== encoded) {
    throw new UndecodableValueError(`${label} is not exact canonical JSON`);
  }
  return decoded;
}

function requireCompletionState(value: unknown): StoredWorkCompletionAction["state"] {
  if (typeof value !== "string" || !completionStates.has(value)) {
    throw new UndecodableValueError("stored completion state is invalid");
  }
  return value as StoredWorkCompletionAction["state"];
}

function requireRecord(value: unknown, label: string): asserts value is Record<string, unknown> {
  if (value === null || typeof value !== "object" || Array.isArray(value)) {
    throw new UndecodableValueError(`${label} must be an object`);
  }
}

function requireExactKeys(
  value: unknown,
  label: string,
  expected: readonly string[],
): asserts value is Record<string, unknown> {
  requireRecord(value, label);
  const actual = Object.keys(value).sort();
  const sortedExpected = [...expected].sort();
  if (!sameJson(actual, sortedExpected)) {
    throw new UndecodableValueError(`${label} has a nonexact field set`);
  }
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
