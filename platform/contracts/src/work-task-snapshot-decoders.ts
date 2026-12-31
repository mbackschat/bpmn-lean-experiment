import {
  readOwn,
  requireExactKeys,
  requireNonemptyString,
  requireNonnegativeSafeInteger,
  requireObject,
  requirePositiveSafeInteger,
} from "./decoder-primitives.js";
import { decodePublicAgedReadings } from "./aged-readings.js";
import { decodeInstanceBusinessKey } from "./instance-business-keys.js";
import { decodeListEntry } from "./later-action-mark.js";
import { decodePublicProcessInstanceIdentity } from "./process-instance-decoders.js";
import { decodePublicUnreadInstances } from "./unread-instances.js";
import { decodePublicUnsupportedEntries, decodeUnsupportedTask } from "./unsupported-entries.js";
import type {
  PublicCalledProcess,
  PublicWorkTask,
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
  requireExactKeys(value, label, [
    ...(hasKeys ? ["businessKeys"] : []),
    ...(hasPresentation ? ["catalogPresentation"] : []),
    "claim",
    "claimGeneration",
    "claimableByCurrentActor",
    "hostingInstance",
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
  return {
    task,
    hostingInstance,
    claimGeneration,
    claim: decodeClaim(readOwn(value, "claim"), claimGeneration, `${label}.claim`),
    claimableByCurrentActor: requireBoolean(
      readOwn(value, "claimableByCurrentActor"),
      `${label}.claimableByCurrentActor`,
    ),
    ...(hasKeys
      ? { businessKeys: decodeBusinessKeys(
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

function decodeBusinessKeys(value: unknown, isCalled: boolean, label: string): NonNullable<PublicWorkTask["businessKeys"]> {
  requireObject(value, label);
  const members = (["originalProcess", "thisProcess"] as const).filter((member) => Object.hasOwn(value, member));
  requireExactKeys(value, label, members);
  if (members.length === 0) throw new TypeError(`${label} must name a key`);
  if (!isCalled && members.includes("originalProcess")) throw new TypeError(`${label} names the original process of a task that belongs to it`);
  return Object.fromEntries(members.map((member) => [member, decodeInstanceBusinessKey(readOwn(value, member), `${label}.${member}`)]));
}

/** Decodes the Work snapshot. The order of its tasks is the server's, which alone knows how long each one waits. */
export function decodeWorkTaskSnapshot(value: unknown): WorkTaskSnapshot {
  requireObject(value, "Work task snapshot");
  const hasAged = Object.hasOwn(value, "aged");
  const omits = Object.hasOwn(value, "omittedTasks");
  const hasUnsupported = Object.hasOwn(value, "unsupportedTasks");
  const hasUnread = Object.hasOwn(value, "unread");
  const lostRecords = Object.hasOwn(value, "lostRecords");
  const lacksUnrecorded = Object.hasOwn(value, "unrecordedInstances");
  const lacksKeys = Object.hasOwn(value, "unsearchedBusinessKeys");
  requireExactKeys(value, "Work task snapshot", [
    ...(hasAged ? ["aged"] : []),
    ...(lostRecords ? ["lostRecords"] : []),
    ...(omits ? ["omittedTasks"] : []),
    "tasks",
    ...(hasUnread ? ["unread"] : []),
    ...(lacksUnrecorded ? ["unrecordedInstances"] : []),
    ...(lacksKeys ? ["unsearchedBusinessKeys"] : []),
    ...(hasUnsupported ? ["unsupportedTasks"] : []),
  ]);
  for (const [mark, isPresent] of [["unrecordedInstances", lacksUnrecorded], ["unsearchedBusinessKeys", lacksKeys]] as const) {
    if (isPresent && readOwn(value, mark) !== true) throw new TypeError(`Work task snapshot.${mark} must be true where it is present`);
  }
  const tasksValue = readOwn(value, "tasks");
  if (!Array.isArray(tasksValue)) {
    throw new TypeError("Work task snapshot.tasks must be an array");
  }
  const tasks = tasksValue.map((task, index) =>
    decodeListEntry(task, `Work task snapshot.tasks[${index}]`, decodePublicWorkTask)
  );
  const identities = tasks.map(({ hostingInstance, task: { id } }) =>
    JSON.stringify([hostingInstance.processInstanceId, id.processInstanceId, id.elementId, id.activation]));
  if (new Set(identities).size !== tasks.length) throw new TypeError("Work task snapshot.tasks must hold each task once");
  return {
    tasks,
    ...(omits ? { omittedTasks: requirePositiveSafeInteger(readOwn(value, "omittedTasks"), "Work task snapshot.omittedTasks") } : {}),
    ...(lostRecords ? { lostRecords: requirePositiveSafeInteger(readOwn(value, "lostRecords"), "Work task snapshot.lostRecords") } : {}),
    ...(hasAged ? { aged: decodePublicAgedReadings(readOwn(value, "aged"), "Work task snapshot.aged") } : {}),
    ...(hasUnsupported
      ? { unsupportedTasks: decodePublicUnsupportedEntries(
          readOwn(value, "unsupportedTasks"),
          "Work task snapshot.unsupportedTasks",
          decodeUnsupportedTask,
        ) }
      : {}),
    ...(hasUnread
      ? { unread: decodePublicUnreadInstances(readOwn(value, "unread"), "Work task snapshot.unread") }
      : {}),
    ...(lacksUnrecorded ? { unrecordedInstances: true } : {}),
    ...(lacksKeys ? { unsearchedBusinessKeys: true } : {}),
  };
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
    throw new TypeError(`${label}.state must be active`);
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

function decodeCalledProcess(value: unknown, label: string): PublicCalledProcess {
  requireObject(value, label);
  requireExactKeys(value, label, ["processId", "sourceSha256", "version"]);
  const sourceSha256 = requireWireString(readOwn(value, "sourceSha256"), `${label}.sourceSha256`, false);
  if (!/^[0-9a-f]{64}$/u.test(sourceSha256)) throw new TypeError(`${label}.sourceSha256 must be lowercase SHA-256`);
  return {
    processId: requireNonemptyString(readOwn(value, "processId"), `${label}.processId`),
    version: requirePositiveSafeInteger(readOwn(value, "version"), `${label}.version`),
    sourceSha256,
  };
}

function decodeMetadata(value: unknown, label: string): PublicWorkTaskMetadata {
  requireObject(value, label);
  const hasForm = Object.hasOwn(value, "form");
  requireExactKeys(value, label, hasForm ? ["assignment", "form"] : ["assignment"]);
  const assignment = readOwn(value, "assignment");
  requireObject(assignment, `${label}.assignment`);
  requireExactKeys(assignment, `${label}.assignment`, ["candidates"]);
  const candidates = readOwn(assignment, "candidates");
  if (!Array.isArray(candidates) || candidates.length !== 1) {
    throw new TypeError(`${label}.assignment.candidates must contain exactly one group`);
  }
  const candidate = candidates[0];
  requireObject(candidate, `${label}.assignment.candidates[0]`);
  requireExactKeys(candidate, `${label}.assignment.candidates[0]`, ["id", "kind"]);
  if (readOwn(candidate, "kind") !== "group") {
    throw new TypeError(`${label}.assignment.candidates[0].kind must be group`);
  }
  const exactAssignment = { candidates: [{
    kind: "group" as const,
    id: requireCandidateGroupId(
      readOwn(candidate, "id"),
      `${label}.assignment.candidates[0].id`,
    ),
  }] as const };
  if (!hasForm) return { assignment: exactAssignment };
  const form = readOwn(value, "form");
  requireObject(form, `${label}.form`);
  requireExactKeys(form, `${label}.form`, ["fields"]);
  const fields = readOwn(form, "fields");
  if (!Array.isArray(fields) || fields.length !== 1) {
    throw new TypeError(`${label}.form.fields must contain exactly one field`);
  }
  const field = fields[0];
  requireObject(field, `${label}.form.fields[0]`);
  requireExactKeys(field, `${label}.form.fields[0]`, ["key", "type"]);
  return {
    assignment: exactAssignment,
    form: { fields: [{
      key: requireMetadataIdentity(readOwn(field, "key"), `${label}.form.fields[0].key`),
      type: decodeFieldType(readOwn(field, "type"), `${label}.form.fields[0].type`),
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
    throw new TypeError(`${label}.worklistPriority must be at most 100`);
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
    throw new TypeError(`${label}.generation must equal claimGeneration`);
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
      throw new TypeError(`${label} must be string or boolean`);
  }
}

function requireCandidateGroupId(value: unknown, label: string): string {
  const id = requireMetadataIdentity(value, label);
  if (!isLiteralCandidateGroup(id)) {
    throw new TypeError(`${label} must be one literal candidate group`);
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
    throw new TypeError(`${label} must not have boundary space`);
  }
  return decoded;
}

export function requireWireString(
  value: unknown,
  label: string,
  allowEmpty: boolean,
): string {
  if (typeof value !== "string" || (!allowEmpty && value.length === 0)) {
    throw new TypeError(`${label} must be ${allowEmpty ? "a" : "a nonempty"} string`);
  }
  if (!value.isWellFormed()) {
    throw new TypeError(`${label} must contain well-formed Unicode`);
  }
  return value;
}

export function requireBoolean(value: unknown, label: string): boolean {
  if (typeof value !== "boolean") throw new TypeError(`${label} must be a Boolean`);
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
