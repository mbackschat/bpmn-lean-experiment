import { FlowNodeMetricsResultKind, FlowNodeMetricsUnavailableMessage, PublicApiErrorCode } from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion, FlowNodeMetricsSnapshot } from "@bpmn-lean/platform-contracts";

import { cameOld } from "./answer-age.ts";
import type { Aging } from "./answer-age.ts";
import { snapshotExactDefinition } from "./exact-definition.ts";
import { FlowNodeMetricsApiError } from "./flow-node-metrics-api.ts";
import type { FlowNodeMetricsApi } from "./flow-node-metrics-api.ts";
import { useKeptReading } from "./kept-reading.ts";
import type { KeptReading } from "./kept-reading.ts";
import { readAgainAfterMs } from "./read-again.ts";

/** What the server said of why there are no metrics, `null` where it said no more than that. */
export function whyNoMetrics({ failure, isRefused }: Pick<KeptReading<object>, "failure" | "isRefused">): string | null {
  const isTold = isRefused || (failure instanceof FlowNodeMetricsApiError && failure.code === PublicApiErrorCode.FlowNodeMetricsUnavailable);
  return failure === null || !isTold || failure.message === FlowNodeMetricsUnavailableMessage ? null : failure.message;
}

/**
 * The metrics of one exact version, read anew whenever the reader comes to them, since its instances go on meanwhile. What came old says
 * how many instances are old and since when nothing was read from the engine. Neither stays true by itself, so it is read again until it is fresh.
 */
export function useFlowNodeMetrics(
  api: FlowNodeMetricsApi,
  definition: DeployedDefinitionVersion,
  isActive: boolean,
): KeptReading<Aging<FlowNodeMetricsSnapshot>> {
  const exact = snapshotExactDefinition(definition);
  return useKeptReading<Aging<FlowNodeMetricsSnapshot>>(["flow-node-metrics", exact], async () => {
    const result = await api.get(exact);
    switch (result.kind) {
      case FlowNodeMetricsResultKind.Available:
        return result.age === undefined ? result.snapshot : { ...result.snapshot, age: result.age };
      case FlowNodeMetricsResultKind.Unavailable:
        throw new Error("The server has no metrics of this version at the moment.");
    }
  }, isActive, ({ age }) => age !== undefined && cameOld(age) ? readAgainAfterMs.quiet : null);
}
