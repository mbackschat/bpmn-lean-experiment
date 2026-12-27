import type { DefinitionDeploymentScope } from "@bpmn-lean/platform-engine-gateway";
import type {
  DirectProcessInstanceDispatchResult,
  DirectProcessInstanceHost,
  DirectProcessInstanceReservation,
} from "@bpmn-lean/platform-definitions";

/** The deployment a scripted engine answers for every stored version. */
export const testDeployment: DefinitionDeploymentScope = { population: "test-population", deploymentId: 1, deploymentRequestId: "test-registration", programSha256: "0".repeat(64) };

/** A host's `ready` that reads nothing and sends the start with `start`. */
export function readyStart(
  start: (reservation: DirectProcessInstanceReservation) => Promise<DirectProcessInstanceDispatchResult>,
): DirectProcessInstanceHost["ready"] {
  return async (reservation) => ({ status: "ready", start: () => start(reservation) });
}
