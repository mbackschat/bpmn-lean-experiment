import { useEffect } from "react";
import type { RefObject } from "react";

import type { PublicAgedReadings, PublicIncidentSnapshot, PublicUnreadInstances } from "@bpmn-lean/platform-contracts";

import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import type { LatestRequest } from "./latest-request.ts";

/** As often as the inbox reads its tasks. */
export const listReadAgainAfterMs = 5_000;

type Shown = Readonly<{ unread: PublicUnreadInstances | null; aged: PublicAgedReadings | null }>;

type Reading = Readonly<{
  /** The one of the page, so that a reading somebody asks for takes the place of one that runs by itself. */
  requests: RefObject<LatestRequest>;
  show(snapshot: PublicIncidentSnapshot): void;
  /** The page keeps what it shows, and gives it a new value, with which the next wait begins. */
  keep(): void;
  /** An instance that stops takes its entries out of the list: without this they would be gone without a word. */
  readStopped(): Promise<void>;
}>;

/** Reads the list of incidents again by itself while `isDue`, each time a while after `shown` came, and then the stopped instances. */
export function useIncidentsReadAgain(api: Pick<IncidentOperationsApi, "listIncidents">, isDue: boolean, { unread, aged }: Shown, { requests, show, keep, readStopped }: Reading): void {
  useEffect(() => {
    if (!isDue) return;
    const timer = setTimeout(() => {
      const generation = requests.current.begin();
      void api.listIncidents().then((snapshot) => {
        if (!requests.current.isCurrent(generation)) return;
        show(snapshot);
        void readStopped();
      }, () => {
        if (requests.current.isCurrent(generation)) keep();
      });
    }, listReadAgainAfterMs);
    return () => { clearTimeout(timer); };
  }, [aged, api, isDue, keep, readStopped, requests, show, unread]);
}
