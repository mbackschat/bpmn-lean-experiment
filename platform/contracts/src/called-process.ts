import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { readOwn, requireExactKeys, requireNonemptyString, requireObject, requirePositiveSafeInteger } from "./decoder-primitives.js";
import { UndecodableValueError } from "./undecodable-value-error.js";

/**
 * The process that a step of a called instance belongs to where another file brought it: the engine's number of its version, which can
 * differ from that of the upload, and the checksum of the file, by which the platform finds the upload.
 */
export type PublicCalledProcess = DeepReadonly<{ processId: string; version: number; sourceSha256: string }>;

export function decodeCalledProcess(value: unknown, label: string): PublicCalledProcess {
  requireObject(value, label);
  requireExactKeys(value, label, ["processId", "sourceSha256", "version"]);
  const sourceSha256 = requireNonemptyString(readOwn(value, "sourceSha256"), `${label}.sourceSha256`);
  if (!/^[0-9a-f]{64}$/u.test(sourceSha256)) throw new UndecodableValueError(`${label}.sourceSha256 must be lowercase SHA-256`);
  return {
    processId: requireNonemptyString(readOwn(value, "processId"), `${label}.processId`),
    version: requirePositiveSafeInteger(readOwn(value, "version"), `${label}.version`),
    sourceSha256,
  };
}
