import { decodeCalledProcess } from "./called-process.js";
import type { PublicCalledProcess } from "./called-process.js";
import {
  compareStrings,
  readOwn,
  requireExactKeys,
  requireNonemptyString,
  requireObject,
} from "./decoder-primitives.js";
import { decodeListedStep } from "./listed-step-texts.js";
import type { ListedStepTexts } from "./listed-step-texts.js";
import { decodePublicProcessInstanceIdentity } from "./process-instance-identity-decoder.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";
import { decodeScriptFailure } from "./script-failures.js";
import type { ScriptFailure } from "./script-failures.js";
import { UndecodableValueError } from "./undecodable-value-error.js";

/** Why the Work contract cannot present an open User Task the engine admits. */
export const UnsupportedTaskReason = {
  Assignee: "assignee",
  CandidateUsers: "candidateUsers",
  FormFieldKey: "formFieldKey",
  FormFieldType: "formFieldType",
  FormKey: "formKey",
  GroupName: "groupName",
  SeveralFormFields: "severalFormFields",
  SeveralGroups: "severalGroups",
} as const;

export type UnsupportedTaskReason = typeof UnsupportedTaskReason[keyof typeof UnsupportedTaskReason];

/** Why the incident contract cannot present an open incident the engine admits. */
export const UnsupportedIncidentReason = {
  Job: "job",
  OccurrenceRole: "occurrenceRole",
  Timer: "timer",
} as const;

export type UnsupportedIncidentReason =
  typeof UnsupportedIncidentReason[keyof typeof UnsupportedIncidentReason];

/**
 * One open entry of an instance that Product 2 cannot present: the step, in the hosting instance or in one it called,
 * and the fixed reason. It carries no value of the entry, so a notice tells nobody what the entry holds. `calledProcess` is
 * present exactly when the step belongs to a called process of another file.
 */
export type UnsupportedEntry<Reason extends string> = Readonly<{
  processInstanceId: string;
  elementId: string;
  reason: Reason;
  calledProcess?: PublicCalledProcess;
}>;

export type UnsupportedTask = UnsupportedEntry<UnsupportedTaskReason>;
/** `scriptFailure` is present exactly when the step is a Script and the engine told how it failed. */
export type UnsupportedIncident = UnsupportedEntry<UnsupportedIncidentReason> & Readonly<{ scriptFailure?: ScriptFailure }>;

export type PublicUnsupportedEntry<Entry extends UnsupportedEntry<string>> = Readonly<{
  hostingInstance: PublicProcessInstanceIdentity;
  entry: Entry;
}>;

/** `beforeUpdate` is present exactly when another release of the platform stored the notice, whose judgement this one may not share; the instance is due to be read again. */
export type PublicUnsupportedTask = PublicUnsupportedEntry<UnsupportedTask> & Readonly<{ beforeUpdate?: true }>;
export type PublicUnsupportedIncident = PublicUnsupportedEntry<UnsupportedIncident> & ListedStepTexts;

export function decodeUnsupportedTask(value: unknown, label = "unsupported task"): UnsupportedTask {
  return decodeEntry(value, label, UnsupportedTaskReason);
}

export function decodeUnsupportedIncident(value: unknown, label = "unsupported incident"): UnsupportedIncident {
  requireObject(value, label);
  if (!Object.hasOwn(value, "scriptFailure")) return decodeEntry(value, label, UnsupportedIncidentReason);
  const { scriptFailure, ...entry } = value as Readonly<Record<string, unknown>>;
  return { ...decodeEntry(entry, label, UnsupportedIncidentReason), scriptFailure: decodeScriptFailure(scriptFailure, `${label}.scriptFailure`) };
}

/** Decodes the entries of one instance as its engine observation and its stored image carry them, in any order. */
export function decodeUnsupportedEntries<Entry extends UnsupportedEntry<string>>(
  value: unknown,
  label: string,
  decode: (value: unknown, label: string) => Entry,
): readonly Entry[] {
  if (!Array.isArray(value)) throw new UndecodableValueError(`${label} must be an array`);
  return Array.from(value, (entry: unknown, index) => decode(entry, `${label}[${index}]`));
}

/** The notices of a public snapshot in canonical order, `null` where the snapshot carries none. */
export function publicUnsupportedEntries<Listed extends PublicUnsupportedEntry<UnsupportedEntry<string>>>(
  entries: readonly Listed[],
): readonly [Listed, ...Listed[]] | null {
  const [first, ...rest] = entries.toSorted(comparePublicUnsupportedEntries);
  return first === undefined ? null : [first, ...rest];
}

/** Two equal entries are two open occurrences of one step, so the order is canonical but not strict. */
export function comparePublicUnsupportedEntries(
  left: PublicUnsupportedEntry<UnsupportedEntry<string>>,
  right: PublicUnsupportedEntry<UnsupportedEntry<string>>,
): number {
  return compareStrings(left.hostingInstance.processInstanceId, right.hostingInstance.processInstanceId) ||
    compareStrings(left.entry.processInstanceId, right.entry.processInstanceId) ||
    compareStrings(left.entry.elementId, right.entry.elementId) ||
    compareStrings(left.entry.reason, right.entry.reason);
}

/** Decodes the unsupported tasks of a snapshot, which it carries only when it has some. */
export function decodePublicUnsupportedTasks(value: unknown, label: string): readonly [PublicUnsupportedTask, ...PublicUnsupportedTask[]] {
  const decodeListed = publicEntry(decodeUnsupportedTask);
  return decodeCanonical(value, label, (item, itemLabel) => {
    requireObject(item, itemLabel);
    if (!Object.hasOwn(item, "beforeUpdate")) return decodeListed(item, itemLabel);
    const { beforeUpdate, ...listed } = item as Readonly<Record<string, unknown>>;
    if (beforeUpdate !== true) throw new UndecodableValueError(`${itemLabel}.beforeUpdate must be true where it is present`);
    return { ...decodeListed(listed, itemLabel), beforeUpdate };
  });
}

/** Decodes the unsupported incidents of a snapshot, which it carries only when it has some. */
export function decodePublicUnsupportedIncidents(value: unknown, label: string): readonly [PublicUnsupportedIncident, ...PublicUnsupportedIncident[]] {
  return decodeCanonical(value, label, (item, itemLabel) => decodeListedStep(item, itemLabel, publicEntry(decodeUnsupportedIncident),
    ({ hostingInstance, entry }) => entry.processInstanceId !== hostingInstance.processInstanceId));
}

const publicEntry = <Entry extends UnsupportedEntry<string>>(decode: (value: unknown, label: string) => Entry) => (item: unknown, label: string): PublicUnsupportedEntry<Entry> => {
  requireObject(item, label);
  requireExactKeys(item, label, ["entry", "hostingInstance"]);
  return {
    hostingInstance: decodePublicProcessInstanceIdentity(readOwn(item, "hostingInstance"), `${label}.hostingInstance`),
    entry: decode(readOwn(item, "entry"), `${label}.entry`),
  };
};

function decodeCanonical<Listed extends PublicUnsupportedEntry<UnsupportedEntry<string>>>(
  value: unknown,
  label: string,
  decode: (value: unknown, label: string) => Listed,
): readonly [Listed, ...Listed[]] {
  if (!Array.isArray(value)) throw new UndecodableValueError(`${label} must be an array`);
  const [first, ...rest] = value.map((item: unknown, index) => decode(item, `${label}[${index}]`));
  if (first === undefined) throw new UndecodableValueError(`${label} must not be empty`);
  let previous = first;
  for (const current of rest) {
    if (comparePublicUnsupportedEntries(previous, current) > 0) throw new UndecodableValueError(`${label} must use canonical order`);
    previous = current;
  }
  return [first, ...rest];
}

function decodeEntry<Reason extends string>(
  value: unknown,
  label: string,
  reasons: Readonly<Record<string, Reason>>,
): UnsupportedEntry<Reason> {
  requireObject(value, label);
  const isCalled = Object.hasOwn(value, "calledProcess");
  requireExactKeys(value, label, [...(isCalled ? ["calledProcess"] : []), "elementId", "processInstanceId", "reason"]);
  const reason = Object.values(reasons).find((candidate) => candidate === readOwn(value, "reason"));
  if (reason === undefined) throw new UndecodableValueError(`${label}.reason is not a public reason`);
  return {
    processInstanceId: requireNonemptyString(readOwn(value, "processInstanceId"), `${label}.processInstanceId`),
    elementId: requireNonemptyString(readOwn(value, "elementId"), `${label}.elementId`),
    reason,
    ...(isCalled ? { calledProcess: decodeCalledProcess(readOwn(value, "calledProcess"), `${label}.calledProcess`) } : {}),
  };
}
