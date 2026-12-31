import { useEffect, useMemo, useRef, useState } from "react";

import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

import { LatestRequest } from "./latest-request.ts";
import { downloadExecutionPublication, ProcessExecutionIncompleteDownloadError, ProcessExecutionUnavailableError } from "./process-execution-api.ts";
import type { ProcessExecutionApi } from "./process-execution-api.ts";

export type ExecutionDownload = Readonly<{
  /** The last download brought no file, for whatever reason. */
  hasFailed: boolean;
  /** What is known of the reason, `null` where nothing is: the server's own, or that the file did not arrive whole. */
  why: string | null;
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
  const [failure, setFailure] = useState<Readonly<{ why: string | null }> | null>(null);
  const requests = useMemo(() => new LatestRequest(), []);
  const underWay = useRef<AbortController | null>(null);

  function drop(): void {
    requests.invalidate();
    underWay.current?.abort();
    setPending(false);
    setFailure(null);
  }

  // The panel ends its client's requests when the reader leaves, so a later answer is no failure of the export.
  useEffect(() => drop, [api, instance, isActive, requests]);

  async function start(): Promise<void> {
    const generation = requests.begin();
    const end = underWay.current = new AbortController();
    setPending(true);
    setFailure(null);
    try {
      const exact = await api.getExport(instance, end.signal);
      if (requests.isCurrent(generation)) downloadExecutionPublication(exact);
    } catch (cause: unknown) {
      const isTold = cause instanceof ProcessExecutionUnavailableError || cause instanceof ProcessExecutionIncompleteDownloadError;
      if (requests.isCurrent(generation)) setFailure({ why: isTold ? cause.message : null });
    } finally {
      if (requests.isCurrent(generation)) setPending(false);
    }
  }

  return { hasFailed: failure !== null, why: failure?.why ?? null, isPending, start: () => { void start(); }, drop };
}
