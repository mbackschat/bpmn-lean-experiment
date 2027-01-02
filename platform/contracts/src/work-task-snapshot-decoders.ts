import { decodeCalledProcess } from "./called-process.js";
import {
  readOwn,
  requireExactKeys,
  requireNonemptyString,
  requireNonnegativeSafeInteger,
  requireObject,
  requirePositiveSafeInteger,
} from "./decoder-primitives.js";
import { decodePublicAgedReadings } from "./aged-readings.js";
import { decodeListEntry } from "./later-action-mark.js";
import { decodeEntryBusinessKeys } from "./listed-step-texts.js";
import { decodePublicProcessInstanceIdentity } from "./process-instance-identity-decoder.js";
import { decodeListPlace } from "./find-query.js";
import { UndecodableValueError } from "./undecodable-value-error.js";
import { decodePublicUnreadInstances } from "./unread-instances.js";
import { decodePublicUnsupportedTasks } from "./unsupported-entries.js";
import type {
  PublicWorkTask,
  PublicWorkTaskAssignment,
  PublicWorkTaskForm,
  PublicWorkTaskId,
  PublicWorkTaskMetadata,
  WorkTaskSnapshot,
} from "./work-tasks.js";

/** Decodes one exact current actor-visible task and refuses every private host field. */
export function decodePublicWorkTask(
  value: unknown,
  label = "work task",
): PublicWorkTask {
  requireObject(value, label);
  const hasPresentation = Object.hasOwn(value, "catalogPresentation");
  const hasKeys = Object.hasOwn(value, "businessKeys");
  const isLost = Object.hasOwn(value, "lostByRelease");
  requireExactKeys(value, label, [
    ...(hasKeys ? ["businessKeys"] : []),
    ...(hasPresentation ? ["catalogPresentation"] : []),
    "claim",
    "claimGeneration",
    "claimableByCurrentActor",
    "hostingInstance",
    ...(isLost ? ["lostByRelease"] : []),
    "task",
  ]);
  const claimGeneration = requireNonnegativeSafeInteger(
    readOwn(value, "claimGeneration"),
    `${label}.claimGeneration`,
  );
  const task = decodeTask(readOwn(value, "task"), `${label}.task`);
  const hostingInstance = decodePublicProcessInstanceIdentity(
    readOwn(value, "hostingInstance"),
    `${label}.hostingInstance`,
  );
  const claim = decodeClaim(readOwn(value, "claim"), claimGeneration, `${label}.claim`);
  if (isLost && (claim === null || readOwn(value, "lostByRelease") !== true)) {
    throw new UndecodableValueError(`${label}.lostByRelease must be true of a claimed task where it is present`);
  }
  return {
    task,
    hostingInstance,
    claimGeneration,
    claim,
    claimableByCurrentActor: requireBoolean(
      readOwn(value, "claimableByCurrentActor"),
      `${label}.claimableByCurrentActor`,
    ),
    ...(isLost ? { lostByRelease: true } : {}),
    ...(hasKeys
      ? { businessKeys: decodeEntryBusinessKeys(
          readOwn(value, "businessKeys"),
          task.id.processInstanceId !== hostingInstance.processInstanceId,
          `${label}.businessKeys`,
        ) }
      : {}),
    ...(hasPresentation
      ? { catalogPresentation: decodeCatalogPresentation(
          readOwn(value, "catalogPresentation"),
          `${label}.catalogPresentation`,
        ) }
      : {}),
  };
}

/** Decodes the Work snapshot. The order of its tasks is the server's, which alone knows how long each one waits. */
export function decodeWorkTaskSnapshot(value: unknown): WorkTaskSnapshot {
  requireObject(value, "Work task snapshot");
  const hasAged = Object.hasOwn(value, "aged");
  const tellsAsked = Object.hasOwn(value, "everyInstanceAskedSinceEpochMs");
  const isPart = Object.hasOwn(value, "allTasks");
  const hasNext = Object.hasOwn(value, "nextPage");
  const hasUnsupported = Object.hasOwn(value, "unsupportedTasks");
  const hasUnread = Object.hasOwn(value, "unread");
  const lostRecords = Object.hasOwn(value, "lostRecords");
  const notCounted = Object.hasOwn(value, "lostRecordsNotCounted");
  const lacksUnrecorded = Object.hasOwn(value, "unrecordedInstances");
  const lacksKeys = Object.hasOwn(value, "unsearchedBusinessKeys");
  requireExactKeys(value, "Work task snapshot", [
    ...(hasAged ? ["aged"] : []),
    ...(isPart ? ["allTasks"] : []),
    ...(tellsAsked ? ["everyInstanceAskedSinceEpochMs"] : []),
    ...(lostRecords ? ["lostRecords"] : []),
    // Either there is a number or there is none yet.
    ...(notCounted && !lostRecords ? ["lostRecordsNotCounted"] : []),
    // A page that another one follows is not the whole list.
    ...(hasNext && isPart ? ["nextPage"] : []),
    "tasks",
    ...(hasUnread ? ["unread"] : []),
    ...(lacksUnrecorded ? ["unrecordedInstances"] : []),
    ...(lacksKeys ? ["unsearchedBusinessKeys"] : []),
    ...(hasUnsupported ? ["unsupportedTasks"] : []),
  ]);
  for (const [mark, isPresent] of [["lostRecordsNotCounted", notCounted], ["unrecordedInstances", lacksUnrecorded], ["unsearchedBusinessKeys", lacksKeys]] as const) {
    if (isPresent && readOwn(value, mark) !== true) throw new UndecodableValueError(`Work task snapshot.${mark} must be true where it is present`);
  }
  const tasksValue = readOwn(value, "tasks");
  if (!Array.isArray(tasksValue)) {
    throw new UndecodableValueError("Work task snapshot.tasks must be an array");
  }
  const tasks = tasksValue.map((task, index) =>
    decodeListEntry(task, `Work task snapshot.tasks[${index}]`, decodePublicWorkTask)
  );
  const identities = tasks.map(({ hostingInstance, task: { id } }) =>
    JSON.stringify([hostingInstance.processInstanceId, id.processInstanceId, id.elementId, id.activation]));
  if (new Set(identities).size !== tasks.length) throw new UndecodableValueError("Work task snapshot.tasks must hold each task once");
  return {
    tasks,
    ...(isPart ? { allTasks: decodeAllTasks(readOwn(value, "allTasks"), "Work task snapshot.allTasks") } : {}),
    ...(hasNext ? { nextPage: decodeListPlace(readOwn(value, "nextPage")) } : {}),
    ...(lostRecords ? { lostRecords: requirePositiveSafeInteger(readOwn(value, "lostRecords"), "Work task snapshot.lostRecords") } : {}),
    ...(hasAged ? { aged: decodePublicAgedReadings(readOwn(value, "aged"), "Work task snapshot.aged") } : {}),
    ...(tellsAsked
      ? { everyInstanceAskedSinceEpochMs: requireNonnegativeSafeInteger(readOwn(value, "everyInstanceAskedSinceEpochMs"), "Work task snapshot.everyInstanceAskedSinceEpochMs") }
      : {}),
    ...(hasUnsupported
      ? { unsupportedTasks: decodePublicUnsupportedTasks(readOwn(value, "unsupportedTasks"), "Work task snapshot.unsupportedTasks") }
      : {}),
    ...(hasUnread
      ? { unread: decodePublicUnreadInstances(readOwn(value, "unread"), "Work task snapshot.unread") }
      : {}),
    ...(notCounted ? { lostRecordsNotCounted: true } : {}),
    ...(lacksUnrecorded ? { unrecordedInstances: true } : {}),
    ...(lacksKeys ? { unsearchedBusinessKeys: true } : {}),
  };
}

function decodeAllTasks(value: unknown, label: string): NonNullable<WorkTaskSnapshot["allTasks"]> {
  requireObject(value, label);
  const isMore = Object.hasOwn(value, "isMore");
  requireExactKeys(value, label, ["counted", ...(isMore ? ["isMore"] : [])]);
  if (isMore && readOwn(value, "isMore") !== true) throw new UndecodableValueError(`${label}.isMore must be true where it is present`);
  return { counted: requireNonnegativeSafeInteger(readOwn(value, "counted"), `${label}.counted`), ...(isMore ? { isMore: true } : {}) };
}

export function decodePublicWorkTaskId(
  value: unknown,
  label: string,
): PublicWorkTaskId {
  requireObject(value, label);
  requireExactKeys(value, label, ["activation", "elementId", "processInstanceId"]);
  return {
    processInstanceId: requireNonemptyString(
      readOwn(value, "processInstanceId"),
      `${label}.processInstanceId`,
    ),
    elementId: requireNonemptyString(readOwn(value, "elementId"), `${label}.elementId`),
    activation: requirePositiveSafeInteger(readOwn(value, "activation"), `${label}.activation`),
  };
}

function decodeTask(value: unknown, label: string): PublicWorkTask["task"] {
  requireObject(value, label);
  const hasMetadata = Object.hasOwn(value, "metadata");
  const isCalled = Object.hasOwn(value, "calledProcess");
  requireExactKeys(value, label, [...(isCalled ? ["calledProcess"] : []), "id", ...(hasMetadata ? ["metadata"] : []), "name", "state"]);
  if (readOwn(value, "state") !== "active") {
    throw new UndecodableValueError(`${label}.state must be active`);
  }
  const name = readOwn(value, "name");
  return {
    id: decodePublicWorkTaskId(readOwn(value, "id"), `${label}.id`),
    name: name === null ? null : requireWireString(name, `${label}.name`, true),
    state: "active",
    ...(hasMetadata
      ? { metadata: decodeMetadata(readOwn(value, "metadata"), `${label}.metadata`) }
      : {}),
    ...(isCalled ? { calledProcess: decodeCalledProcess(readOwn(value, "calledProcess"), `${label}.calledProcess`) } : {}),
  };
}

function decodeMetadata(value: unknown, label: string): PublicWorkTaskMetadata {
  requireObject(value, label);
  const hasForm = Object.hasOwn(value, "form");
  // Without a form there is a group, so that metadata which say nothing are refused.
  const hasAssignment = !hasForm || Object.hasOwn(value, "assignment");
  requireExactKeys(value, label, [...(hasAssignment ? ["assignment"] : []), ...(hasForm ? ["form"] : [])]);
  if (!hasForm) return decodeAssignment(readOwn(value, "assignment"), `${label}.assignment`);
  const form = decodeForm(readOwn(value, "form"), `${label}.form`);
  return hasAssignment ? { ...decodeAssignment(readOwn(value, "assignment"), `${label}.assignment`), ...form } : form;
}

function decodeAssignment(value: unknown, label: string): PublicWorkTaskAssignment {
  requireObject(value, label);
  requireExactKeys(value, label, ["candidates"]);
  const candidates = readOwn(value, "candidates");
  if (!Array.isArray(candidates) || candidates.length !== 1) {
    throw new UndecodableValueError(`${label}.candidates must contain exactly one group`);
  }
  const candidate = candidates[0];
  requireObject(candidate, `${label}.candidates[0]`);
  requireExactKeys(candidate, `${label}.candidates[0]`, ["id", "kind"]);
  if (readOwn(candidate, "kind") !== "group") {
    throw new UndecodableValueError(`${label}.candidates[0].kind must be group`);
  }
  return { assignment: { candidates: [{ kind: "group", id: requireCandidateGroupId(readOwn(candidate, "id"), `${label}.candidates[0].id`) }] } };
}

function decodeForm(value: unknown, label: string): PublicWorkTaskForm {
  requireObject(value, label);
  requireExactKeys(value, label, ["fields"]);
  const fields = readOwn(value, "fields");
  if (!Array.isArray(fields) || fields.length !== 1) {
    throw new UndecodableValueError(`${label}.fields must contain exactly one field`);
  }
  const field = fields[0];
  requireObject(field, `${label}.fields[0]`);
  requireExactKeys(field, `${label}.fields[0]`, ["key", "type"]);
  return {
    form: { fields: [{
      key: requireMetadataIdentity(readOwn(field, "key"), `${label}.fields[0].key`),
      type: decodeFieldType(readOwn(field, "type"), `${label}.fields[0].type`),
    }] },
  };
}

function decodeCatalogPresentation(
  value: unknown,
  label: string,
): NonNullable<PublicWorkTask["catalogPresentation"]> {
  requireObject(value, label);
  requireExactKeys(value, label, ["worklistPriority"]);
  const worklistPriority = requireNonnegativeSafeInteger(
    readOwn(value, "worklistPriority"),
    `${label}.worklistPriority`,
  );
  if (worklistPriority > 100) {
    throw new UndecodableValueError(`${label}.worklistPriority must be at most 100`);
  }
  return { worklistPriority };
}

function decodeClaim(
  value: unknown,
  claimGeneration: number,
  label: string,
): PublicWorkTask["claim"] {
  if (value === null) return null;
  requireObject(value, label);
  requireExactKeys(value, label, ["actorId", "generation"]);
  const generation = requirePositiveSafeInteger(readOwn(value, "generation"), `${label}.generation`);
  if (generation !== claimGeneration) {
    throw new UndecodableValueError(`${label}.generation must equal claimGeneration`);
  }
  return {
    actorId: requireNonemptyString(readOwn(value, "actorId"), `${label}.actorId`),
    generation,
  };
}

export function decodeFieldType(value: unknown, label: string): "string" | "boolean" {
  switch (value) {
    case "string":
    case "boolean":
      return value;
    default:
      throw new UndecodableValueError(`${label} must be string or boolean`);
  }
}

function requireCandidateGroupId(value: unknown, label: string): string {
  const id = requireMetadataIdentity(value, label);
  if (!isLiteralCandidateGroup(id)) {
    throw new UndecodableValueError(`${label} must be one literal candidate group`);
  }
  return id;
}

/** Whether the Work contract carries `id` as a candidate group; the engine admits more. */
export function isWorkCandidateGroup(id: string): boolean {
  return isWorkMetadataIdentity(id) && isLiteralCandidateGroup(id);
}

/** Whether the Work contract carries `value` as a form field's key; the engine admits more. */
export function isWorkMetadataIdentity(value: string): boolean {
  return value.length > 0 && value.isWellFormed() && !hasBoundarySpace(value);
}

function isLiteralCandidateGroup(id: string): boolean {
  return !id.includes(",") && !id.includes("${") && !id.includes("#{");
}

export function requireMetadataIdentity(value: unknown, label: string): string {
  const decoded = requireWireString(value, label, false);
  if (hasBoundarySpace(decoded)) {
    throw new UndecodableValueError(`${label} must not have boundary space`);
  }
  return decoded;
}

export function requireWireString(
  value: unknown,
  label: string,
  allowEmpty: boolean,
): string {
  if (typeof value !== "string" || (!allowEmpty && value.length === 0)) {
    throw new UndecodableValueError(`${label} must be ${allowEmpty ? "a" : "a nonempty"} string`);
  }
  if (!value.isWellFormed()) {
    throw new UndecodableValueError(`${label} must contain well-formed Unicode`);
  }
  return value;
}

export function requireBoolean(value: unknown, label: string): boolean {
  if (typeof value !== "boolean") throw new UndecodableValueError(`${label} must be a Boolean`);
  return value;
}

function hasBoundarySpace(value: string): boolean {
  const scalars = [...value];
  return isBoundarySpace(scalars[0]) || isBoundarySpace(scalars[scalars.length - 1]);
}

function isBoundarySpace(scalar: string | undefined): boolean {
  const codePoint = scalar?.codePointAt(0);
  return codePoint !== undefined && (
    (codePoint >= 0x0009 && codePoint <= 0x000d) ||
    codePoint === 0x0020 || codePoint === 0x0085 || codePoint === 0x00a0 ||
    codePoint === 0x1680 || (codePoint >= 0x2000 && codePoint <= 0x200a) ||
    codePoint === 0x2028 || codePoint === 0x2029 || codePoint === 0x202f ||
    codePoint === 0x205f || codePoint === 0x3000 || codePoint === 0xfeff
  );
}
