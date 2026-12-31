import { useCallback, useRef, useState } from "react";

import type { PublicStoppedInstances } from "@bpmn-lean/platform-contracts";

import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { LatestRequest } from "./latest-request.ts";

/** What is shown: the ones noticed last and as many older ones as were asked for, `"unknown"` where no answer came, `null` before the first one. */
export type StoppedInstancesView = PublicStoppedInstances | "unknown" | null;

/** How the last request for older ones stands. */
export type OlderStoppedInstances = "idle" | "reading" | "failed";

/** Reads the stopped instances beside the incidents: neither reading waits for the other or fails with it. */
export function useStoppedInstances(api: Pick<IncidentOperationsApi, "listStoppedInstances">) {
  const [view, setView] = useState<StoppedInstancesView>(null);
  const [older, setOlder] = useState<OlderStoppedInstances>("idle");
  const requests = useRef(new LatestRequest());
  const read = useCallback(async (keepsWhatIsShown: boolean): Promise<void> => {
    const generation = requests.current.begin();
    let next: PublicStoppedInstances | "unknown";
    try {
      next = await api.listStoppedInstances();
    } catch {
      next = "unknown";
    }
    if (!requests.current.isCurrent(generation)) return;
    setView((shown) => next === "unknown" ? (keepsWhatIsShown && shown !== null ? shown : next) : withOlderShown(next, shown));
  }, [api]);
  const load = useCallback(async () => { await read(false); }, [read]);
  /** A reading nobody asked for: one that fails takes nothing from the page. */
  const readAgain = useCallback(async () => { await read(true); }, [read]);
  const cursor = view === null || view === "unknown" ? null : view.nextCursor;
  const loadOlder = useCallback(async (): Promise<void> => {
    if (cursor === null) return;
    setOlder("reading");
    try {
      const page = await api.listStoppedInstances(cursor);
      // A reading in between may have begun the list anew, and what was asked for is then no part of it.
      setView((shown) => shown === null || shown === "unknown" || shown.nextCursor !== cursor ? shown
        : { ...page, named: [...shown.named, ...page.named.filter((one) => !shown.named.some((other) => sameInstance(one, other)))] });
      setOlder("idle");
    } catch {
      setOlder("failed");
    }
  }, [api, cursor]);
  return { view, older, load, readAgain, loadOlder };
}

/** The new first page with the older ones that stood behind it. Where the two do not meet, others lie between them, and the list begins anew. */
function withOlderShown(next: PublicStoppedInstances, shown: StoppedInstancesView): PublicStoppedInstances {
  if (shown === null || shown === "unknown" || next.nextCursor === null) return next;
  const met = shown.named.findLastIndex((one) => next.named.some((other) => sameInstance(one, other)));
  const older = met < 0 ? [] : shown.named.slice(met + 1);
  return older.length === 0 ? next : { ...next, named: [...next.named, ...older], nextCursor: shown.nextCursor };
}

type Named = PublicStoppedInstances["named"][number];

function sameInstance(one: Named, other: Named): boolean {
  return one.instance.processInstanceId === other.instance.processInstanceId;
}
