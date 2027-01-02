/**
 * One open task as it is stored for the lists: what the engine told of it, and beside that all by which the database picks a page and a server
 * shows it without decoding anything. Every column but the first three follows from the others, from the registration and from the claim, so the
 * reading of an instance calculates all of them anew and writes the rows that differ in any.
 */
import { hash } from "node:crypto";

import { candidateGroupOf, storedFindText } from "@bpmn-lean/platform-contracts";
import type { PublicWorkTask } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow } from "@bpmn-lean/platform-postgresql-runtime";

import type { StoredEntryKeys } from "./instance-business-keys.js";
import { decodePostgresqlClaim, encodePostgresqlWorkText, numeric } from "./postgresql-work-values.js";
import { searchedTask } from "./task-business-keys.js";
import type { SystemWorkTask } from "./work-service.js";
import { compareWithinInstance, encodeStructuredTask, priorityOf, shownWorkTask } from "./work-task-projection.js";
import { claimInForce } from "./work-transition-values.js";

/** So many tasks of one instance and group stand at its place. The others stand behind those of other instances with the same priority. */
export const standsBackAfter = 20;

/** The form of `shown_json`. Whoever changes what a task tells, or how, raises it: a stored text of another form is then decoded from the task itself. */
export const shownTaskForm = 1;

/** The columns in their order, with their types in PostgreSQL. */
export const openTaskColumns = [
  ["task_process_instance_id", "bytea"], ["element_id", "bytea"], ["activation", "bigint"], ["task_json", "text"], ["structured_task_json", "text"], ["worklist_priority", "integer"],
  ["group_id", "bytea"], ["holder", "bytea"], ["named_person", "bytea"], ["rank", "smallint"], ["stands_back", "boolean"], ["place", "bigint"],
  ["search_text", "text"], ["lacks_keys", "boolean"], ["shown_json", "text"], ["shown_form", "integer"], ["shown_hash", "bytea"],
] as const;

/**
 * The name of a group or a person as the indexes of the open tasks have it, which have no room for a long one: the columns `group_key` and `holder_key`,
 * which PostgreSQL calculates by the same rule from the whole names. Two long names never become one, and the order is that of their first 200 bytes.
 */
export function boundedKey(name: string): Buffer {
  const bytes = Buffer.from(name);
  return bytes.length <= 232 ? bytes : Buffer.concat([bytes.subarray(0, 200), hash("sha256", bytes, "buffer")]);
}

export type OpenTaskRow = Readonly<Record<typeof openTaskColumns[number][0], Uint8Array | string | number | boolean | null>>;

type KnownTask = Pick<SystemWorkTask, "registration" | "task" | "structuredTask">;

/** The rows of all open tasks of one instance. `place` is its number in the order of registration, and each of `tasks` has its keys and its row of the claims. */
export function openTaskRows(
  tasks: readonly (KnownTask & Readonly<{ keys: StoredEntryKeys; claim: PostgresqlRow | undefined }>)[], place: number,
): readonly OpenTaskRow[] {
  const standingBack = new Set<KnownTask>();
  const ofGroup = new Map<string, number>();
  for (const item of tasks.toSorted((left, right) => priorityOf(right) - priorityOf(left) || compareWithinInstance(left, right))) {
    const group = groupIdOf(item);
    const before = ofGroup.get(group) ?? 0;
    if (before >= standsBackAfter) standingBack.add(item);
    ofGroup.set(group, before + 1);
  }
  return tasks.map((item) => {
    const { registration: { instance }, task, structuredTask, keys } = item;
    const group = groupIdOf(item);
    const searched = searchedTask(task, instance);
    const shown = JSON.stringify({ ...shownWorkTask(item), ...(keys.shown === undefined ? {} : { businessKeys: keys.shown }) });
    return {
      task_process_instance_id: encodePostgresqlWorkText(task.id.processInstanceId, "task processInstanceId"), element_id: encodePostgresqlWorkText(task.id.elementId, "task elementId"),
      activation: task.id.activation, task_json: JSON.stringify(task), structured_task_json: encodeStructuredTask(item), worklist_priority: structuredTask?.taskDefinition.worklistPriority ?? null,
      group_id: Buffer.from(group), holder: holderOf(item), named_person: task.namedPerson === undefined ? null : Buffer.from(task.namedPerson),
      rank: 100 - priorityOf(item), stands_back: standingBack.has(item), place,
      search_text: storedFindText([...searched.texts, ...keys.texts]), lacks_keys: !keys.isWhole,
      shown_json: shown, shown_form: shownTaskForm, shown_hash: shownTaskHash({ hostingProcessInstanceId: instance.processInstanceId, taskId: task.id, group, namedPerson: task.namedPerson }, shown),
    };
  });
}

/** Whether a row that was read holds the same in every column. PostgreSQL gives its largest numbers as texts. */
export function isSameOpenTaskRow(stored: PostgresqlRow, row: OpenTaskRow): boolean {
  return openTaskColumns.every(([column]) => {
    const [left, right] = [stored[column], row[column]];
    return left instanceof Uint8Array && right instanceof Uint8Array ? Buffer.compare(left, right) === 0 : numericWhere(right, left) === right;
  });
}

const numericWhere = (wanted: unknown, value: unknown): unknown => typeof wanted === "number" ? numeric(value) : value;

/** What decides who may see a task and which one it is, as the checksum of its text covers it, so that none of it can change without the text. */
export type ShownTaskKey = Readonly<{
  hostingProcessInstanceId: string;
  taskId: PublicWorkTask["task"]["id"];
  /** Empty where the model names none. */
  group: string;
  namedPerson: string | undefined;
}>;

export function shownTaskHash({ hostingProcessInstanceId, taskId, group, namedPerson }: ShownTaskKey, shown: string): Buffer {
  const key = JSON.stringify([hostingProcessInstanceId, taskId.processInstanceId, taskId.elementId, taskId.activation, group, namedPerson ?? null]);
  return hash("sha256", `${key}${shown}`, "buffer");
}

/** What the row of a task gives to a server that shows it, without decoding the task itself. */
export type ShownTask = Readonly<{
  /** All that the task tells to everybody. */
  shown: Omit<PublicWorkTask, "claim" | "claimableByCurrentActor" | "claimGeneration" | "lostByRelease">;
  candidateGroupId: string | null;
  namedPersonId: string | undefined;
}>;

/** Why a stored text is not used. Whoever shows the task then decodes the task itself. */
export const UnusableText = {
  /** Another release wrote it, so nothing is wrong. */
  OtherForm: "otherForm",
  /** The text or what decides who may see it is not as the reading wrote it. */
  Damaged: "damaged",
} as const;
export type UnusableText = typeof UnusableText[keyof typeof UnusableText];

/** What is stored of a task for whoever may see it. Its checksum is asked before anything in it is believed. */
export function readShownTask(row: PostgresqlRow): ShownTask | UnusableText {
  if (row.shown_form !== shownTaskForm) return UnusableText.OtherForm;
  const { shown_json: text, shown_hash: stored } = row;
  if (typeof text !== "string" || !(stored instanceof Uint8Array)) return UnusableText.Damaged;
  const [hostingProcessInstanceId, processInstanceId, elementId, group, namedPerson] =
    [row.process_instance_id, row.task_process_instance_id, row.element_id, row.group_id, row.named_person].map((bytes) => bytes instanceof Uint8Array ? Buffer.from(bytes).toString() : null);
  if (hostingProcessInstanceId == null || processInstanceId == null || elementId == null || group == null) return UnusableText.Damaged;
  const namedPersonId = namedPerson ?? undefined;
  const wanted = shownTaskHash({ hostingProcessInstanceId, taskId: { processInstanceId, elementId, activation: Number(row.activation) }, group, namedPerson: namedPersonId }, text);
  return Buffer.compare(wanted, stored) === 0 ? { shown: JSON.parse(text) as ShownTask["shown"], candidateGroupId: group === "" ? null : group, namedPersonId } : UnusableText.Damaged;
}

/** The group that the model names, or the empty text that stands for none, as no group is called so. */
const groupIdOf = ({ task }: Pick<SystemWorkTask, "task">): string => candidateGroupOf(task) ?? "";

/** Who holds the task by the rule of every list. A claim that cannot be read is left as it is, for whoever shows the task finds it out and tells of it. */
function holderOf({ task, claim }: Pick<SystemWorkTask, "task"> & Readonly<{ claim: PostgresqlRow | undefined }>): Uint8Array | null {
  try {
    const holder = claimInForce(claim === undefined ? { claimGeneration: 0, claim: null } : decodePostgresqlClaim(claim), task.namedPerson).claim?.actorId;
    return holder === undefined ? null : Buffer.from(holder);
  } catch {
    return claim?.actor_id instanceof Uint8Array && claim.actor_id.length > 0 ? claim.actor_id : null;
  }
}
