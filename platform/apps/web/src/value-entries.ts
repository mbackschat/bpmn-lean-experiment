import { InvalidSendMessageRequestError, VariableValueKind, sendMessageRequestByteLimit } from "@bpmn-lean/platform-contracts";
import type { VariableBinding, VariableValue } from "@bpmn-lean/platform-contracts";

import { compareScalarNames } from "./definition-start-input.ts";

/** What a value in the form can be. A list of texts can only be sent by a program. */
export const entryKinds = { string: "Text", integer: "Whole number", boolean: "Yes or no", null: "No value" } as const;
export type EntryKind = keyof typeof entryKinds;

/** One value as it was entered: `value` is the text of the field, and `yes` or `no` for that choice. */
export type ValueEntry = Readonly<{ id: number; name: string; kind: EntryKind; value: string }>;

/** `request` as the platform takes it, `decode` being how it reads one. What it would refuse is told as a `TypeError` with a sentence for the person. */
export function takenRequest<Request>(request: Request, noun: string, decode: (request: unknown) => Request): Request {
  try {
    decode(request);
  } catch (cause: unknown) {
    throw cause instanceof InvalidSendMessageRequestError ? new TypeError(cause.message, { cause }) : cause;
  }
  if (new TextEncoder().encode(JSON.stringify(request)).byteLength > sendMessageRequestByteLimit) {
    throw new TypeError(`The entries are too long altogether: a ${noun} takes ${String(sendMessageRequestByteLimit / 1_024)} KiB. Shorten the longest of them.`);
  }
  return request;
}

/** In the order that a request has them, so that the same entries are the same request in whatever order they were entered. */
export function bindingsOf(entries: readonly ValueEntry[], what: "must have" | "gets"): readonly VariableBinding[] {
  const list = `the values that the receiver ${what}`;
  if (entries.some(({ name }) => name === "")) throw new TypeError(`Give each of ${list} a name, or remove it.`);
  const twice = entries.find(({ name }, index) => entries.findIndex((other) => other.name === name) !== index);
  if (twice !== undefined) throw new TypeError(`Two of ${list} have the name ${twice.name}. Remove one of them.`);
  return entries.map(({ name, kind, value }) => ({ name, value: valueOf(name, kind, value) })).toSorted((one, other) => compareScalarNames(one.name, other.name));
}

function valueOf(name: string, kind: EntryKind, value: string): VariableValue {
  switch (kind) {
    case "string": return { kind: VariableValueKind.String, value };
    case "null": return { kind: VariableValueKind.Null };
    case "boolean":
      if (value !== "yes" && value !== "no") throw new TypeError(`Choose yes or no for ${name}.`);
      return { kind: VariableValueKind.Boolean, value: value === "yes" };
    case "integer": {
      const number = Number(value.trim());
      if (!/^-?\d+$/u.test(value.trim()) || !Number.isSafeInteger(number)) throw new TypeError(`${name} must be a whole number between -9007199254740991 and 9007199254740991, in digits alone.`);
      return { kind: VariableValueKind.Integer, value: number === 0 ? 0 : number };
    }
  }
}
