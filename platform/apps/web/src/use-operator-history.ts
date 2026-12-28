import { useEffect, useMemo, useState } from "react";

import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

import { LatestRequest } from "./latest-request.ts";
import type { OperatorAuditApi, OperatorAuditDownload } from "./operator-audit-api.ts";

export const OperatorHistoryLoadKind = {
  Pending: "pending",
  Current: "current",
  Failed: "failed",
} as const;

export type OperatorHistoryLoadState =
  | Readonly<{ kind: typeof OperatorHistoryLoadKind.Pending }>
  | Readonly<{ kind: typeof OperatorHistoryLoadKind.Current; download: OperatorAuditDownload }>
  | Readonly<{ kind: typeof OperatorHistoryLoadKind.Failed; message: string }>;

/** The operator history of one instance, read anew whenever the reader comes to it, since they may have acted meanwhile. */
export function useOperatorHistory(
  api: OperatorAuditApi,
  instance: PublicProcessInstanceIdentity,
  isActive: boolean,
): OperatorHistoryLoadState {
  const [state, setState] = useState<OperatorHistoryLoadState>({ kind: OperatorHistoryLoadKind.Pending });
  const requests = useMemo(() => new LatestRequest(), []);

  useEffect(() => {
    if (!isActive) return;
    const generation = requests.begin();
    setState({ kind: OperatorHistoryLoadKind.Pending });
    void api.get(instance).then((download) => {
      if (requests.isCurrent(generation)) setState({ kind: OperatorHistoryLoadKind.Current, download });
    }, (cause: unknown) => {
      if (requests.isCurrent(generation)) setState({ kind: OperatorHistoryLoadKind.Failed, message: errorMessage(cause) });
    });
    return () => {
      requests.invalidate();
      api.invalidate();
    };
  }, [api, instance, isActive, requests]);

  return state;
}

function errorMessage(error: unknown): string {
  return error instanceof Error ? error.message : "Unknown operator audit failure";
}
