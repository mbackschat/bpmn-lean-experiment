import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { readOwn, requireExactKeys, requireNonemptyString, requireObject } from "./decoder-primitives.js";
import { utf8ByteLength } from "./engine-value-bounds.js";

/** What a business calls an instance, with the process that instance runs. Several instances may have the same key. */
export type PublicInstanceBusinessKey = DeepReadonly<{ processId: string; businessKey: string }>;

/**
 * The bytes of the longest key an instance has (`Kernel.Bounds.keyBytes`), which a Call Activity can compute. A start takes fewer,
 * `maximumBusinessKeyLength` characters, which are never more bytes than these.
 */
export const maximumBusinessKeyBytes = 1_024;

export function decodeInstanceBusinessKey(value: unknown, label: string): PublicInstanceBusinessKey {
  requireObject(value, label);
  requireExactKeys(value, label, ["businessKey", "processId"]);
  return {
    processId: requireNonemptyString(readOwn(value, "processId"), `${label}.processId`),
    businessKey: requireNonemptyString(readOwn(value, "businessKey"), `${label}.businessKey`),
  };
}

/** A key to search by, exactly as it is given. The message is for the person who typed it. */
export function decodeSearchedBusinessKey(value: unknown): string {
  if (typeof value !== "string" || !value.isWellFormed() || value.length === 0 || utf8ByteLength(value) > maximumBusinessKeyBytes) {
    throw new TypeError(`A business key has 1 to ${maximumBusinessKeyBytes} bytes in UTF-8, so no process instance has this one.`);
  }
  return value;
}
