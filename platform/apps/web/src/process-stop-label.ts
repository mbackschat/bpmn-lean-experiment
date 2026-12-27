import { ProcessStop } from "@bpmn-lean/platform-contracts";

/** What the interface calls each reason an instance stopped for without a BPMN end. */
export const processStopLabels: Readonly<Record<ProcessStop, string>> = {
  [ProcessStop.StoppedByEngine]: "Stopped by the engine",
  [ProcessStop.EndedOutsideEngine]: "Ended outside the engine",
  [ProcessStop.StoppedUnknown]: "Stopped, reason unknown",
};
