import { useEffect, useMemo, useState } from "react";

import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

import { LatestRequest } from "./latest-request.ts";
import { downloadExecutionPublication } from "./process-execution-api.ts";
import type { ProcessExecutionApi } from "./process-execution-api.ts";

export type ExecutionDownload = Readonly<{
  isPending: boolean;
  start: () => void;
  /** Ends the download under way without a word. */
  drop: () => void;
}>;

/** The download of one instance's execution history, which ends without a word when the reader leaves the page. */
export function useExecutionDownload(
  api: Pick<ProcessExecutionApi, "getExport">,
  instance: PublicProcessInstanceIdentity,
  isActive: boolean,
  onUnavailable: (cause: unknown) => void,
): ExecutionDownload {
  const [isPending, setPending] = useState(false);
  const requests = useMemo(() => new LatestRequest(), []);

  function drop(): void {
    requests.invalidate();
    setPending(false);
  }

  // The panel ends its client's requests when the reader leaves, so a later answer is no failure of the export.
  useEffect(() => drop, [api, instance, isActive, requests]);

  async function start(): Promise<void> {
    const generation = requests.begin();
    setPending(true);
    try {
      const exact = await api.getExport(instance);
      if (requests.isCurrent(generation)) downloadExecutionPublication(exact);
    } catch (cause: unknown) {
      if (requests.isCurrent(generation)) onUnavailable(cause);
    } finally {
      if (requests.isCurrent(generation)) setPending(false);
    }
  }

  return { isPending, start: () => { void start(); }, drop };
}
