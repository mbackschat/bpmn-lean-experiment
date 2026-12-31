import { FlowNodeMetricsResultKind } from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion, FlowNodeMetricsSnapshot } from "@bpmn-lean/platform-contracts";

import { snapshotExactDefinition } from "./exact-definition.ts";
import type { FlowNodeMetricsApi } from "./flow-node-metrics-api.ts";
import { useKeptReading } from "./kept-reading.ts";
import type { KeptReading } from "./kept-reading.ts";

/** The metrics of one exact version, read anew whenever the reader comes to them, since its instances go on meanwhile. */
export function useFlowNodeMetrics(
  api: FlowNodeMetricsApi,
  definition: DeployedDefinitionVersion,
  isActive: boolean,
): KeptReading<FlowNodeMetricsSnapshot> {
  const exact = snapshotExactDefinition(definition);
  return useKeptReading(["flow-node-metrics", exact], async () => {
    const result = await api.get(exact);
    switch (result.kind) {
      case FlowNodeMetricsResultKind.Available:
        return result.snapshot;
      case FlowNodeMetricsResultKind.Unavailable:
        throw new Error("The server has no metrics of this version at the moment.");
    }
  }, isActive);
}
