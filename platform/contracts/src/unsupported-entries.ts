import {
  compareStrings,
  readOwn,
  requireExactKeys,
  requireNonemptyString,
  requireObject,
} from "./decoder-primitives.js";
import { decodePublicProcessInstanceIdentity } from "./process-instance-decoders.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";

/** Why the Work contract cannot present an open User Task the engine admits. */
export const UnsupportedTaskReason = {
  Assignee: "assignee",
  CandidateUsers: "candidateUsers",
  FormFieldKey: "formFieldKey",
  FormFieldType: "formFieldType",
  FormKey: "formKey",
  FormWithoutGroup: "formWithoutGroup",
  GroupName: "groupName",
  SeveralFormFields: "severalFormFields",
  SeveralGroups: "severalGroups",
} as const;

export type UnsupportedTaskReason = typeof UnsupportedTaskReason[keyof typeof UnsupportedTaskReason];

/** Why the incident contract cannot present an open incident the engine admits. */
export const UnsupportedIncidentReason = {
  CalledProcess: "calledProcess",
  EffectArguments: "effectArguments",
  Job: "job",
  OccurrenceRole: "occurrenceRole",
  Timer: "timer",
} as const;

export type UnsupportedIncidentReason =
  typeof UnsupportedIncidentReason[keyof typeof UnsupportedIncidentReason];

/**
 * One open entry of an instance that Product 2 cannot present: the step, in the hosting instance or in one it called,
 * and the fixed reason. It carries no value of the entry, so a notice tells nobody what the entry holds.
 */
export type UnsupportedEntry<Reason extends string> = Readonly<{
  processInstanceId: string;
  elementId: string;
  reason: Reason;
}>;

export type UnsupportedTask = UnsupportedEntry<UnsupportedTaskReason>;
export type UnsupportedIncident = UnsupportedEntry<UnsupportedIncidentReason>;

export type PublicUnsupportedEntry<Reason extends string> = Readonly<{
  hostingInstance: PublicProcessInstanceIdentity;
  entry: UnsupportedEntry<Reason>;
}>;

export type PublicUnsupportedTask = PublicUnsupportedEntry<UnsupportedTaskReason>;
export type PublicUnsupportedIncident = PublicUnsupportedEntry<UnsupportedIncidentReason>;

export function decodeUnsupportedTask(value: unknown, label = "unsupported task"): UnsupportedTask {
  return decodeEntry(value, label, UnsupportedTaskReason);
}

export function decodeUnsupportedIncident(value: unknown, label = "unsupported incident"): UnsupportedIncident {
  return decodeEntry(value, label, UnsupportedIncidentReason);
}

/** Decodes the entries of one instance as its engine observation and its stored image carry them, in any order. */
export function decodeUnsupportedEntries<Reason extends string>(
  value: unknown,
  label: string,
  decode: (value: unknown, label: string) => UnsupportedEntry<Reason>,
): readonly UnsupportedEntry<Reason>[] {
  if (!Array.isArray(value)) throw new TypeError(`${label} must be an array`);
  return Array.from(value, (entry: unknown, index) => decode(entry, `${label}[${index}]`));
}

/** The notices of a public snapshot in canonical order, `null` where the snapshot carries none. */
export function publicUnsupportedEntries<Reason extends string>(
  entries: readonly PublicUnsupportedEntry<Reason>[],
): readonly [PublicUnsupportedEntry<Reason>, ...PublicUnsupportedEntry<Reason>[]] | null {
  const [first, ...rest] = entries.toSorted(comparePublicUnsupportedEntries);
  return first === undefined ? null : [first, ...rest];
}

/** Two equal entries are two open occurrences of one step, so the order is canonical but not strict. */
export function comparePublicUnsupportedEntries(
  left: PublicUnsupportedEntry<string>,
  right: PublicUnsupportedEntry<string>,
): number {
  return compareStrings(left.hostingInstance.processInstanceId, right.hostingInstance.processInstanceId) ||
    compareStrings(left.entry.processInstanceId, right.entry.processInstanceId) ||
    compareStrings(left.entry.elementId, right.entry.elementId) ||
    compareStrings(left.entry.reason, right.entry.reason);
}

/** Decodes a snapshot's notices, which the snapshot carries only when it has some. */
export function decodePublicUnsupportedEntries<Reason extends string>(
  value: unknown,
  label: string,
  decode: (value: unknown, label: string) => UnsupportedEntry<Reason>,
): readonly [PublicUnsupportedEntry<Reason>, ...PublicUnsupportedEntry<Reason>[]] {
  if (!Array.isArray(value)) throw new TypeError(`${label} must be an array`);
  const [first, ...rest] = value.map((item, index) => {
    const itemLabel = `${label}[${index}]`;
    requireObject(item, itemLabel);
    requireExactKeys(item, itemLabel, ["entry", "hostingInstance"]);
    return {
      hostingInstance: decodePublicProcessInstanceIdentity(readOwn(item, "hostingInstance"), `${itemLabel}.hostingInstance`),
      entry: decode(readOwn(item, "entry"), `${itemLabel}.entry`),
    };
  });
  if (first === undefined) throw new TypeError(`${label} must not be empty`);
  let previous = first;
  for (const current of rest) {
    if (comparePublicUnsupportedEntries(previous, current) > 0) throw new TypeError(`${label} must use canonical order`);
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
  requireExactKeys(value, label, ["elementId", "processInstanceId", "reason"]);
  const reason = Object.values(reasons).find((candidate) => candidate === readOwn(value, "reason"));
  if (reason === undefined) throw new TypeError(`${label}.reason is not a public reason`);
  return {
    processInstanceId: requireNonemptyString(readOwn(value, "processInstanceId"), `${label}.processInstanceId`),
    elementId: requireNonemptyString(readOwn(value, "elementId"), `${label}.elementId`),
    reason,
  };
}
