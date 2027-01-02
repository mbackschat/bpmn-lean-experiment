import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { EngineListRefusedError } from "@bpmn-lean/platform-engine-gateway";
import type { BpmnProcessOperationsGateway } from "@bpmn-lean/platform-engine-gateway";
import type { InstanceSearchEngine } from "@bpmn-lean/platform-operate";
import { RequestPace } from "@bpmn-lean/platform-recovery-runtime";
import type { EndedLookOptions, InstanceLookOptions } from "@bpmn-lean/platform-recovery-runtime";

/**
 * How many questions one recovery Worker asks Temporal's list of Workflows in a second. A frontend takes 10 for a Namespace, with 10 at once
 * at most, unless `frontend.namespaceRPS.visibility` says otherwise (Server 1.31.0, `common/dynamicconfig/constants.go`; 100 on the
 * development server). So two Workers at this pace leave room for the servers, each of which asks three at once every ten seconds at most.
 */
export const listRequestsPerSecond = 3;

type Engine = Pick<BpmnProcessOperationsGateway, "runningInstances" | "endedInstances" | "instancesSince" | "instanceStart" | "deployedVersion">;

/** What the looks and the instance search ask of the engine, all at the one pace of this Worker. */
export function pacedListRequests(engine: Engine, pace: Pick<RequestPace, "turn"> = new RequestPace({ perSecond: listRequestsPerSecond })): Readonly<{
  look: Required<Pick<InstanceLookOptions, "listRunning" | "turn" | "isRefusal">>; ended: Omit<EndedLookOptions, "repository">; search: InstanceSearchEngine;
}> {
  const asking = {
    turn: async (beforeEpochMs: number) => await pace.turn(beforeEpochMs),
    isRefusal: (error: unknown) => error instanceof DiagnosedFailure && error.cause instanceof EngineListRefusedError,
  };
  return {
    look: { ...asking, listRunning: async (page, endsEpochMs) => await diagnosed(engine.runningInstances(page, endsEpochMs)) },
    ended: { ...asking, listEnded: async (sinceEpochMs, page, endsEpochMs) => await diagnosed(engine.endedInstances(sinceEpochMs, page, endsEpochMs)) },
    search: {
      instancesSince: async (sinceEpochMs, page, sendBeforeEpochMs, running) => {
        if (!await pace.turn(sendBeforeEpochMs)) throw new Error("no question to Temporal's list is sent any more: this attempt has no time left for its turn");
        return await diagnosed(engine.instancesSince(sinceEpochMs, page, sendBeforeEpochMs, running));
      },
      instanceStart: async (processInstanceId, committed, sendBeforeEpochMs) => await engine.instanceStart(processInstanceId, committed, sendBeforeEpochMs),
      deployedVersion: async (deploymentId, sendBeforeEpochMs) => await engine.deployedVersion(deploymentId, sendBeforeEpochMs),
    },
  };
}

async function diagnosed<Answer>(asked: Promise<Answer>): Promise<Answer> {
  try {
    return await asked;
  } catch (cause: unknown) {
    throw cause instanceof EngineListRefusedError ? new DiagnosedFailure(FailureDiagnosis.InstanceListRefused, { cause }) : cause;
  }
}
