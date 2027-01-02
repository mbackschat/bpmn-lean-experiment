import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { readOwn, requireExactKeys, requireNonemptyString, requireObject } from "./decoder-primitives.js";
import { decodeInstanceBusinessKey } from "./instance-business-keys.js";
import type { PublicInstanceBusinessKey } from "./instance-business-keys.js";

/**
 * The business keys that a list shows of an entry: `thisProcess` is that of the instance the entry belongs to, `originalProcess` that of
 * the started one, only where that is another, and `between` those of instances the entry's own was reached through, its caller first.
 */
export type PublicEntryBusinessKeys = DeepReadonly<{
  thisProcess?: PublicInstanceBusinessKey;
  between?: [PublicInstanceBusinessKey, ...PublicInstanceBusinessKey[]];
  originalProcess?: PublicInstanceBusinessKey;
}>;

/**
 * What the list of incidents says of the step of an entry besides what the engine publishes. `stepName` is its name in the file that its
 * process came with, cut after `maximumStepNameLength` characters; it is missing where the step has none or nobody can tell it.
 * `businessKeys` are only in the answer to a search, and only those without which the entry would not match.
 */
export type ListedStepTexts = Readonly<{ stepName?: string; businessKeys?: PublicEntryBusinessKeys }>;

/** How much of a step's name a list shows, in Unicode code points. A search compares the whole name. */
export const maximumStepNameLength = 255;

/** A text as a list shows it, cut after `maximum` Unicode code points, so that many long ones do not make the list as long. */
export function cutText(text: string, maximum: number): string {
  const characters = [...text];
  return characters.length <= maximum ? text : `${characters.slice(0, maximum).join("")}…`;
}

export function decodeEntryBusinessKeys(value: unknown, isCalled: boolean, label: string): PublicEntryBusinessKeys {
  requireObject(value, label);
  const members = (["between", "originalProcess", "thisProcess"] as const).filter((member) => Object.hasOwn(value, member));
  requireExactKeys(value, label, members);
  if (members.length === 0) throw new TypeError(`${label} must name a key`);
  if (!isCalled && members.some((member) => member !== "thisProcess")) throw new TypeError(`${label} names another process of an entry that belongs to the original one`);
  const keyOf = (member: "originalProcess" | "thisProcess") =>
    members.includes(member) ? { [member]: decodeInstanceBusinessKey(readOwn(value, member), `${label}.${member}`) } : {};
  return { ...keyOf("thisProcess"), ...(members.includes("between") ? { between: decodeBetween(readOwn(value, "between"), `${label}.between`) } : {}), ...keyOf("originalProcess") };
}

function decodeBetween(value: unknown, label: string): NonNullable<PublicEntryBusinessKeys["between"]> {
  if (!Array.isArray(value)) throw new TypeError(`${label} must be an array`);
  const [first, ...rest] = Array.from(value, (key: unknown, index) => decodeInstanceBusinessKey(key, `${label}[${index}]`));
  if (first === undefined) throw new TypeError(`${label} must not be empty`);
  return [first, ...rest];
}

/** Decodes an entry of the list of incidents, whose own decoder refuses the texts of the list. */
export function decodeListedStep<Entry extends object>(
  value: unknown,
  label: string,
  decode: (value: unknown, label: string) => Entry,
  isCalled: (entry: Entry) => boolean,
): Entry & ListedStepTexts {
  requireObject(value, label);
  const { stepName, businessKeys, ...own } = value as Readonly<Record<string, unknown>>;
  const entry = decode(own, label);
  return {
    ...entry,
    ...(Object.hasOwn(value, "stepName") ? { stepName: requireNonemptyString(stepName, `${label}.stepName`) } : {}),
    ...(Object.hasOwn(value, "businessKeys") ? { businessKeys: decodeEntryBusinessKeys(businessKeys, isCalled(entry), `${label}.businessKeys`) } : {}),
  };
}
