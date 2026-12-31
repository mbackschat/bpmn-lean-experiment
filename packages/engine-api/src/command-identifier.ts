/**
 * The length of a command's identifier, judged where the engine API takes a command and before anything is sent. The
 * identifiers the engine forms itself, such as a start's of its instance's identity, are not judged.
 */
import { Buffer } from "node:buffer";

import { CapacityBound, capacityCode, chainCapacity } from "@bpmn-lean/temporal-host/host";

import type { EngineFailure } from "./common.js";

/** The refusal of a command whose identifier takes more than 1,024 bytes in UTF-8, the most an instance's identity takes too. */
export const engineCommandIdentifierTooLongCode = capacityCode(CapacityBound.CommandIdentifier);

/** Why no command is taken under `commandId`, `null` where one may be. */
export function commandIdentifierRefusal(commandId: string): EngineFailure | null {
  const bytes = Buffer.byteLength(commandId);
  return bytes <= chainCapacity.commandIdentifierBytes ? null : {
    code: engineCommandIdentifierTooLongCode,
    evidence: `The command identifier takes ${String(bytes)} bytes in UTF-8, and a command is taken under one of at most ${String(chainCapacity.commandIdentifierBytes)}.`,
  };
}
