import { InvalidSendMessageRequestError, VariableValueKind, decodeSendMessageRequest, sendMessageRequestByteLimit } from "@bpmn-lean/platform-contracts";
import type { MessageReceivers, SendMessageRequest, VariableBinding, VariableValue } from "@bpmn-lean/platform-contracts";

import { compareScalarNames, startedBusinessKey } from "./definition-start-input.ts";

/** What a value in the form can be. A list of texts can only be sent by a program. */
export const entryKinds = { string: "Text", integer: "Whole number", boolean: "Yes or no", null: "No value" } as const;
export type EntryKind = keyof typeof entryKinds;

/** One value as it was entered: `value` is the text of the field, and `yes` or `no` for that choice. */
export type ValueEntry = Readonly<{ id: number; name: string; kind: EntryKind; value: string }>;

export type MessageEntries = Readonly<{
  name: string;
  receivers: MessageReceivers | null;
  businessKey: string;
  processInstanceId: string;
  match: readonly ValueEntry[];
  variables: readonly ValueEntry[];
}>;

export const noEntries: MessageEntries = { name: "", receivers: null, businessKey: "", processInstanceId: "", match: [], variables: [] };

/** The entries as the Message that is sent. What an entry lacks is told as a `TypeError` with a sentence for the person. What the chosen receivers do not take is left out, as the form says. */
export function messageOf({ name, receivers, businessKey, processInstanceId, match, variables }: MessageEntries): SendMessageRequest {
  if (name === "") throw new TypeError("Enter the name of the Message as the process model has it.");
  if (receivers === null) throw new TypeError("Choose who may receive the Message.");
  const request = {
    name, receivers, ...startedBusinessKey(businessKey),
    ...receivers === "waiting" && processInstanceId.trim() !== "" ? { processInstanceId: processInstanceId.trim() } : {},
    ...receivers !== "start" && match.length > 0 ? { match: bindingsOf(match, "must have") } : {},
    ...variables.length > 0 ? { variables: bindingsOf(variables, "gets") } : {},
  };
  try {
    decodeSendMessageRequest(request);
  } catch (cause: unknown) {
    throw cause instanceof InvalidSendMessageRequestError ? new TypeError(cause.message, { cause }) : cause;
  }
  if (new TextEncoder().encode(JSON.stringify(request)).byteLength > sendMessageRequestByteLimit) {
    throw new TypeError(`The entries are too long altogether: a Message takes ${String(sendMessageRequestByteLimit / 1_024)} KiB. Shorten the longest of them.`);
  }
  return request;
}

/** In the order that a request has them, so that the same entries are the same Message in whatever order they were entered. */
function bindingsOf(entries: readonly ValueEntry[], what: "must have" | "gets"): readonly VariableBinding[] {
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
