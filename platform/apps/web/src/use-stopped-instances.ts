import { useCallback, useRef, useState } from "react";

import type { PublicStoppedInstances } from "@bpmn-lean/platform-contracts";

import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { usePagePart } from "./page-part.ts";
import type { PartView } from "./page-part.ts";

/** The ones noticed last, with as many older pages of them as the person asked for. */
export type StoppedInstancesView = PartView<PublicStoppedInstances>;

/** How the last request for older ones stands. */
export type OlderStoppedInstances = "idle" | "reading" | "failed";

/**
 * The part of the Incidents page that names the stopped instances. Each reading brings every page that is shown, so none of them
 * grows old. One that fails takes away nothing that the person asked for, and `isAged` tells it from the second in a row on.
 */
export function useStoppedInstances(api: Pick<IncidentOperationsApi, "listStoppedInstances">) {
  const pages = useRef(1);
  const [older, setOlder] = useState<OlderStoppedInstances>("idle");
  const { view, isAged, put, load, loadAgain } = usePagePart(useCallback(async () => await readPages(api, pages.current), [api]), useCallback(() => pages.current > 1, []));
  const loadOlder = useCallback(async (): Promise<void> => {
    setOlder("reading");
    try {
      const answer = await readPages(api, pages.current + 1);
      pages.current += 1;
      put(answer);
      setOlder("idle");
    } catch {
      setOlder("failed");
    }
  }, [api, put]);
  return { view, isAged, older, load, loadAgain, loadOlder };
}

async function readPages(api: Pick<IncidentOperationsApi, "listStoppedInstances">, count: number): Promise<PublicStoppedInstances> {
  let read = await api.listStoppedInstances();
  for (let page = 1; page < count && read.nextCursor !== null; page += 1) {
    const next = await api.listStoppedInstances(read.nextCursor);
    const unnamed = (read.unnamed ?? 0) + (next.unnamed ?? 0);
    read = { ...next, named: [...read.named, ...next.named], ...(unnamed === 0 ? {} : { unnamed }) };
  }
  return read;
}
