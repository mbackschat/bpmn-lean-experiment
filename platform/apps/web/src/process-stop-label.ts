import { ProcessStop } from "@bpmn-lean/platform-contracts";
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
