/**
 * Which population a Temporal server holds, told by its ingress and without a Worker
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)). A wrong address, another Namespace and
 * an emptied server cannot show the ingress's first Run, which stays over every Continue-as-New; a copy of the server's
 * database can.
 */
import { isGrpcServiceError, type Client } from "@temporalio/client";

import { populationIngressWorkflowId } from "./population-address.js";
import { PopulationSightingKind, type PopulationSighting } from "./process-port.js";
import { saysNoNamespace, saysNotFound } from "./status-detail.js";

/** `temporal.api.enums.v1.WorkflowExecutionStatus` of the statuses kept for good: completed, failed, cancelled, terminated and timed out. */
const endedStatuses: ReadonlySet<number> = new Set([2, 3, 4, 5, 7]);

/**
 * What the server says of the population's ingress. It is asked by the service's own call, since the SDK's handle makes one
 * error of every not-found: only the server's typed detail tells an absence, and a proxy that found nothing is no answer.
 * Every other failure is thrown.
 */
export async function populationSighting(client: Client, population: string): Promise<PopulationSighting> {
  const workflowId = populationIngressWorkflowId(population);
  let answer: Awaited<ReturnType<Client["workflowService"]["describeWorkflowExecution"]>>;
  try {
    answer = await client.workflowService.describeWorkflowExecution({ namespace: client.options.namespace, execution: { workflowId } });
  } catch (error) {
    if (isGrpcServiceError(error)) {
      const details = error.metadata.get("grpc-status-details-bin");
      if (saysNotFound(details) || saysNoNamespace(details)) return { kind: PopulationSightingKind.Absent };
    }
    throw error;
  }
  const { status, firstRunId, startTime, historyLength } = answer.workflowExecutionInfo ?? {};
  if (status == null || !firstRunId || startTime?.seconds == null || historyLength == null) {
    throw new TypeError(`the server's description of ${workflowId} lacks what names the population`);
  }
  if (endedStatuses.has(status)) return { kind: PopulationSightingKind.Ended };
  return {
    kind: PopulationSightingKind.Running, firstRunId, historyLength: historyLength.toNumber(),
    runStartedMs: startTime.seconds.toNumber() * 1_000 + Math.floor((startTime.nanos ?? 0) / 1_000_000),
  };
}
