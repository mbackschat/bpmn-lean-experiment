import { useEffect, useMemo, useState } from "react";

import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

import { LatestRequest } from "./latest-request.ts";
import { downloadExecutionPublication } from "./process-execution-api.ts";
import type { ProcessExecutionApi } from "./process-execution-api.ts";

export type ExecutionDownload = Readonly<{
  /** The last download brought no file, for whatever reason. */
  hasFailed: boolean;
  isPending: boolean;
  start: () => void;
  /** Ends the download under way without a word. */
  drop: () => void;
}>;

/**
 * The download of one instance's execution history, which ends without a word when the reader leaves the page. Its failure
 * is told here alone: it says nothing of the history that the page has already read, however long or short that is.
 */
export function useExecutionDownload(
  api: Pick<ProcessExecutionApi, "getExport">,
  instance: PublicProcessInstanceIdentity,
  isActive: boolean,
): ExecutionDownload {
  const [isPending, setPending] = useState(false);
  const [hasFailed, setHasFailed] = useState(false);
  const requests = useMemo(() => new LatestRequest(), []);

  function drop(): void {
    requests.invalidate();
    setPending(false);
    setHasFailed(false);
  }

  // The panel ends its client's requests when the reader leaves, so a later answer is no failure of the export.
  useEffect(() => drop, [api, instance, isActive, requests]);

  async function start(): Promise<void> {
    const generation = requests.begin();
    setPending(true);
    setHasFailed(false);
    try {
      const exact = await api.getExport(instance);
      if (requests.isCurrent(generation)) downloadExecutionPublication(exact);
    } catch {
      if (requests.isCurrent(generation)) setHasFailed(true);
    } finally {
      if (requests.isCurrent(generation)) setPending(false);
    }
  }

  return { hasFailed, isPending, start: () => { void start(); }, drop };
}
