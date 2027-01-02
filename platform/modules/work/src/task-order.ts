/**
 * The order of the lists of open tasks, and the places in it at which a page ends and the next one begins. The pages that the database picks
 * and those that are cut from a list in memory have the same order and the same places.
 */
import { hash } from "node:crypto";

import { candidateGroupOf, ListPlaceError, parseStrictJson } from "@bpmn-lean/platform-contracts";

import type { SystemWorkTask } from "./work-service.js";

/** So many tasks of one instance and group stand at its place. The others stand behind those of other instances with the same priority. */
export const standsBackAfter = 20;

/** The place of a task among all of its priority. `rank` is lower for what is more urgent, and `place` is the instance's number in the order of registration. */
export type TaskOrder = Readonly<{ rank: number; standsBack: boolean; place: number; processInstanceId: string; elementId: string; activation: number }>;

/** The parts of the lists, each of which has an order of its own. The actor's own tasks come before the free ones. */
export const TaskPart = { Own: "own", Free: "free", Claimed: "claimed" } as const;

/** After which task the next page begins, whether that is still there or not. */
export type TaskPlace =
  | Readonly<{ part: typeof TaskPart.Own | typeof TaskPart.Free; order: TaskOrder }>
  | Readonly<{ part: typeof TaskPart.Claimed; holderKey: Buffer; order: TaskOrder }>;

/** Which tasks a list is of. */
export const WorkTaskList = {
  /** Those that the actor may see, to work on. */
  Inbox: "inbox",
  /** All that anybody has claimed, for whoever may free them. */
  Claimed: "claimed",
} as const;
export type WorkTaskList = typeof WorkTaskList[keyof typeof WorkTaskList];

const nameKeyBytes = { whole: 232, kept: 200 } as const;

/**
 * The name of a group or a person as the indexes of the open tasks have it, which have no room for a long one: the columns `group_key` and `holder_key`,
 * which PostgreSQL calculates by the same rule from the whole names. Two long names never become one, and the order is that of their first 200 bytes.
 */
export function boundedKey(name: string): Buffer {
  const bytes = Buffer.from(name);
  return bytes.length <= nameKeyBytes.whole ? bytes : Buffer.concat([bytes.subarray(0, nameKeyBytes.kept), hash("sha256", bytes, "buffer")]);
}

/** The group that the model names, or the empty text that stands for none, as no group is called so. */
export const groupIdOf = ({ task }: Pick<SystemWorkTask, "task">): string => candidateGroupOf(task) ?? "";

/** The places of all open tasks of one instance, whose number in the order of registration is `place`. */
export function ordersWithinInstance<Item extends Pick<SystemWorkTask, "structuredTask" | "task">>(tasks: readonly Item[], place: number): ReadonlyMap<Item, TaskOrder> {
  const orders = new Map<Item, TaskOrder>();
  const ofGroup = new Map<string, number>();
  for (const item of tasks.toSorted((left, right) => rankOf(left) - rankOf(right) || compareTaskIds(left.task.id, right.task.id))) {
    const group = groupIdOf(item);
    const before = ofGroup.get(group) ?? 0;
    ofGroup.set(group, before + 1);
    const { processInstanceId, elementId, activation } = item.task.id;
    orders.set(item, { rank: rankOf(item), standsBack: before >= standsBackAfter, place, processInstanceId, elementId, activation });
  }
  return orders;
}

/** A task without a form stands in the middle. */
const rankOf = ({ structuredTask }: Pick<SystemWorkTask, "structuredTask">): number => 100 - (structuredTask?.taskDefinition.worklistPriority ?? 50);

export function compareTaskOrders(left: TaskOrder, right: TaskOrder): number {
  return left.rank - right.rank || Number(left.standsBack) - Number(right.standsBack) || left.place - right.place || compareTaskIds(left, right);
}

/** The later of two tasks of one element comes behind the earlier one. */
function compareTaskIds(left: SystemWorkTask["task"]["id"], right: SystemWorkTask["task"]["id"]): number {
  return compareUnicodeScalarStrings(left.processInstanceId, right.processInstanceId) || compareUnicodeScalarStrings(left.elementId, right.elementId) || left.activation - right.activation;
}

const partsInOrder = [TaskPart.Own, TaskPart.Free, TaskPart.Claimed] as const;

export function compareTaskPlaces(left: TaskPlace, right: TaskPlace): number {
  return partsInOrder.indexOf(left.part) - partsInOrder.indexOf(right.part) ||
    (left.part === TaskPart.Claimed && right.part === TaskPart.Claimed ? Buffer.compare(left.holderKey, right.holderKey) : 0) || compareTaskOrders(left.order, right.order);
}

/** In the order of the characters' code points. It copies neither text, since a sort asks it very often. */
function compareUnicodeScalarStrings(left: string, right: string): number {
  const length = Math.min(left.length, right.length);
  for (let index = 0; index < length; index += 1) {
    const [leftUnit, rightUnit] = [left.charCodeAt(index), right.charCodeAt(index)];
    if (leftUnit === rightUnit) continue;
    // Half of a pair stands for a character above every one that takes a single unit.
    return Number(isHalfOfPair(leftUnit)) - Number(isHalfOfPair(rightUnit)) || leftUnit - rightUnit;
  }
  return left.length - right.length;
}

const isHalfOfPair = (unit: number): boolean => unit >= 0xd800 && unit <= 0xdfff;

/** So many bytes of a name fit into the text of a place. Of a longer one the page begins at most some tasks too early, and never leaves one out. */
const nameBytesOfPlace = 1_400;

/** The place as the address of the next page has it. */
export function encodeTaskPlace(place: TaskPlace): string {
  const { rank, standsBack, place: number, processInstanceId, elementId, activation } = place.order;
  return Buffer.from(JSON.stringify([
    place.part, rank, standsBack, number, shortened(processInstanceId), shortened(elementId), activation, ...(place.part === TaskPart.Claimed ? [place.holderKey.toString("base64url")] : []),
  ])).toString("base64url");
}

/** The place that `encodeTaskPlace` wrote for a page of `list`. Anything else is refused with a `ListPlaceError`, since whoever asks may have changed it. */
export function decodeTaskPlace(text: string, list: WorkTaskList): TaskPlace {
  const place = placeIn(text);
  if (place === null || (place.part === TaskPart.Claimed) !== (list === WorkTaskList.Claimed) || encodeTaskPlace(place) !== text) throw new ListPlaceError();
  return place;
}

function placeIn(text: string): TaskPlace | null {
  let parsed: unknown;
  try {
    parsed = parseStrictJson(Buffer.from(text, "base64url"));
  } catch {
    return null;
  }
  if (!Array.isArray(parsed)) return null;
  const [part, rank, standsBack, place, processInstanceId, elementId, activation, holder, ...others] = parsed as readonly unknown[];
  if (!isCount(rank) || rank > 100 || typeof standsBack !== "boolean" || !isCount(place) || !isName(processInstanceId) || !isName(elementId) || !isCount(activation) || others.length > 0) return null;
  const order = { rank, standsBack, place, processInstanceId, elementId, activation };
  switch (part) {
    case TaskPart.Own:
    case TaskPart.Free:
      return { part, order };
    case TaskPart.Claimed: {
      if (typeof holder !== "string") return null;
      const holderKey = Buffer.from(holder, "base64url");
      return holderKey.length === 0 || holderKey.length > nameKeyBytes.whole ? null : { part, holderKey, order };
    }
    default:
      return null;
  }
}

const isCount = (value: unknown): value is number => typeof value === "number" && Number.isSafeInteger(value) && value >= 0;
const isName = (value: unknown): value is string => typeof value === "string" && value.length > 0 && value.isWellFormed();

/** The first characters of `name` that take no more room in JSON than there is. */
function shortened(name: string): string {
  if (Buffer.byteLength(JSON.stringify(name)) - 2 <= nameBytesOfPlace) return name;
  let [kept, bytes] = ["", 0];
  for (const character of name) {
    bytes += Buffer.byteLength(JSON.stringify(character)) - 2;
    if (bytes > nameBytesOfPlace) break;
    kept += character;
  }
  return kept;
}
