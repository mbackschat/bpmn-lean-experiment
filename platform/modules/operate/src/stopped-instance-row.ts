import { decodeProcessStop, decodePublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";
import type { PublicStoppedInstance } from "@bpmn-lean/platform-contracts";

/** A stopped instance as either database keeps it. */
export function storedStoppedInstance(identityJson: unknown, stopped: unknown, stopReason: unknown): PublicStoppedInstance {
  const how = decodeProcessStop(stopped, stopReason ?? undefined, "stored stopped instance");
  return {
    instance: decodePublicProcessInstanceIdentity(JSON.parse(String(identityJson)), "stored stopped instance.instance"),
    stopped: how.stopped, stopReason: how.stopReason ?? null,
  };
}
