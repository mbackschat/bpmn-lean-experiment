import { ProcessStop, ProcessStopReason } from "@bpmn-lean/platform-contracts";
import type { PublicCommittedExecution } from "@bpmn-lean/platform-contracts";

/** What the interface calls each reason an instance stopped for without a BPMN end. */
export const processStopLabels: Readonly<Record<ProcessStop, string>> = {
  [ProcessStop.StoppedByEngine]: "Stopped by the engine",
  [ProcessStop.EndedOutsideEngine]: "Ended outside the engine",
  [ProcessStop.StoppedUnknown]: "Stopped, reason unknown",
};

/** Whether the platform follows the instance no more though its last status says that it runs: it stopped, or an operator released it. */
export function isLeft({ stopped, released }: PublicCommittedExecution): boolean {
  return stopped !== undefined || released === true;
}

export const releasedLabel = "Unknown to Temporal, released";

/** An instance that goes on no more without a BPMN end shows its last status beside the reason. */
export function currentStatus({ state: { status }, stopped, released }: PublicCommittedExecution): string {
  if (released === true) return `${releasedLabel}, last status ${status}`;
  return stopped === undefined ? status : `${processStopLabels[stopped]}, last status ${status}`;
}

const reasonTexts: Readonly<Record<ProcessStopReason, string>> = {
  [ProcessStopReason.WaitingInstancesFull]: "It came to wait for a Message or a Signal while as many instances waited as the engine takes.",
  [ProcessStopReason.WaitedAddressesFull]: "It came to wait for a Message or a Signal while all waiting instances together waited at as many points as the engine takes.",
  [ProcessStopReason.RecordPartFull]: "It came to wait for a Message or a Signal, and the part of the engine's record that its identity belongs to was full. A new instance is likely to find room.",
  [ProcessStopReason.EarlierEntry]: "An earlier instance of the same identity was ended or reset in Temporal, and what the engine still held of it stood in the way. A new instance has another identity.",
  [ProcessStopReason.IdentityTooLong]: "It came to wait for a Message or a Signal, and its identity is longer than the engine takes note of. A new instance needs a shorter one.",
};

const withoutReason: Readonly<Record<ProcessStop, string>> = {
  [ProcessStop.StoppedByEngine]: "The engine stopped it. The reason is not known.",
  [ProcessStop.EndedOutsideEngine]: "It was ended in Temporal, by a request or by the Temporal server itself.",
  [ProcessStop.StoppedUnknown]: "Nothing tells why it stopped.",
};

/** Why an instance stopped, in a whole sentence. */
export function stopReasonText(stopped: ProcessStop, stopReason: ProcessStopReason | null): string {
  return stopReason === null ? withoutReason[stopped] : reasonTexts[stopReason];
}
