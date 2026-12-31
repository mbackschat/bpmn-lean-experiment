import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

import { useKeptReading } from "./kept-reading.ts";
import type { KeptReading } from "./kept-reading.ts";
import type { OperatorAuditApi, OperatorAuditDownload } from "./operator-audit-api.ts";

/** The operator history of one instance, read anew whenever the reader comes to it, since they may have acted meanwhile. */
export function useOperatorHistory(
  api: OperatorAuditApi,
  instance: PublicProcessInstanceIdentity,
  isActive: boolean,
): KeptReading<OperatorAuditDownload> {
  return useKeptReading(["operator-history", instance], async () => await api.get(instance), isActive);
}
