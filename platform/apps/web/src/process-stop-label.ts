import { ProcessStop } from "@bpmn-lean/platform-contracts";
import type { CurrentCommittedExecution } from "@bpmn-lean/platform-contracts";

/** What the interface calls each reason an instance stopped for without a BPMN end. */
export const processStopLabels: Readonly<Record<ProcessStop, string>> = {
  [ProcessStop.StoppedByEngine]: "Stopped by the engine",
  [ProcessStop.EndedOutsideEngine]: "Ended outside the engine",
  [ProcessStop.StoppedUnknown]: "Stopped, reason unknown",
};

/** An instance that stopped without a BPMN end shows its last status beside why it goes on no more. */
export function currentStatus({ state: { status }, stopped }: CurrentCommittedExecution): string {
  return stopped === undefined ? status : `${processStopLabels[stopped]}, last status ${status}`;
}
