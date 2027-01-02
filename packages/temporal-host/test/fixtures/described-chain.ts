/** What the service's own call tells of a chain, for a test's client that otherwise answers by the SDK's handles alone. */
import { detailOf } from "../temporal-stand-in.ts";

const grpcNotFound = 5;
const notFound = (details: readonly Uint8Array[]): Error => Object.assign(new Error("workflow not found"), { code: grpcNotFound, details: "workflow not found",
  metadata: { get: (key: string) => key === "grpc-status-details-bin" ? details : [] } });

/** The server's word that it holds nothing there. */
export const notHeld = (): Error => notFound([detailOf(grpcNotFound, "NotFoundFailure", new Uint8Array())]);
/** The same status without the server's detail, as a proxy that found nothing gives it. */
export const bareNotFound = (): Error => notFound([]);

/**
 * The parts of a client by which a chain is described: `statusOf` tells the status of its last Run (`WorkflowExecutionStatus`), `null` for
 * a chain the server does not hold, or throws. No Run knows an Update it is asked for there.
 */
export function describes(statusOf: (workflowId: string) => number | null) {
  return {
    options: { namespace: "default" },
    workflowService: {
      pollWorkflowExecutionUpdate: () => Promise.reject(notHeld()),
      describeWorkflowExecution: async ({ execution: { workflowId } }: { readonly execution: { readonly workflowId: string } }) => {
        const status = statusOf(workflowId);
        if (status === null) throw notHeld();
        return { workflowExecutionInfo: { status, execution: { workflowId, runId: "last" }, firstRunId: "first" } };
      },
    },
  };
}
