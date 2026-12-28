import { useCallback, useRef, useState } from "react";

import { assumedRetentionMs, maximumCountedHistories } from "@bpmn-lean/platform-contracts";
import type { PublicHistoryLosses } from "@bpmn-lean/platform-contracts";

import styles from "./history-losses.module.css";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { LatestRequest } from "./latest-request.ts";

const heading = "Incomplete histories";

/** The last answer, `"unknown"` where it did not come, `null` before the first one. */
export type HistoryLossesView = PublicHistoryLosses | "unknown" | null;

/** Whether the view tells of a loss, so that the page is not empty. */
export function tellsHistoryLoss(view: HistoryLossesView): boolean {
  return view !== null && view !== "unknown" && (view.withGap > 0 || (view.atRisk?.instances ?? 0) > 0);
}

/** Reads the losses beside the incidents: neither reading waits for the other or fails with it. */
export function useHistoryLosses(api: Pick<IncidentOperationsApi, "readHistoryLosses">) {
  const [view, setView] = useState<HistoryLossesView>(null);
  const requests = useRef(new LatestRequest());
  const load = useCallback(async (): Promise<void> => {
    const generation = requests.current.begin();
    let next: HistoryLossesView;
    try {
      next = await api.readHistoryLosses();
    } catch {
      next = "unknown";
    }
    if (requests.current.isCurrent(generation)) setView(next);
  }, [api]);
  return { view, load };
}

/** How many histories lack steps and how many may come to, with what an operator can do while there is time. */
export function HistoryLossesSection({ view }: Readonly<{ view: HistoryLossesView }>) {
  if (view === "unknown") {
    return (
      <section className={styles.losses} data-ui="history-losses" aria-label={heading}>
        <h3>{heading}</h3>
        <p role="status">Whether steps are missing in a history is not known: Product 2 could not read it. Reload the page to ask again.</p>
      </section>
    );
  }
  if (view === null || !tellsHistoryLoss(view)) return null;
  const { withGap, atRisk, retentionMs } = view;
  return (
    <section className={styles.losses} data-ui="history-losses" aria-label={heading}>
      <h3>{heading}</h3>
      {atRisk === null || atRisk.instances === 0 ? null : (
        <>
          <p role="status">
            {instances(atRisk.instances)} may soon lack steps. Product 2 last read the whole history more than {duration((retentionMs ?? assumedRetentionMs) / 2)} ago
            {atRisk.oldestReadAt === null ? "" : <>, of the oldest at <time dateTime={atRisk.oldestReadAt}>{new Date(atRisk.oldestReadAt).toLocaleString()}</time></>}.
            {retentionMs === null
              ? " For how long Temporal keeps steps is not known, so one day is assumed."
              : ` Temporal keeps steps for ${duration(retentionMs)} after the section of the instance that holds them has ended.`}
          </p>
          <p>
            Check that a recovery Worker of Product 2 is running and reaches Temporal and the database, and read its log for histories it gave up.
            It reads the missing steps by itself as long as Temporal still keeps them.
          </p>
        </>
      )}
      {withGap === 0 ? null : (
        <p>
          {instances(withGap)} lack steps that Product 2 can no longer reach. Nothing brings them back. The Execution history of such an instance
          shows which ones are missing. The instances themselves go on, and so do their work and incidents.
        </p>
      )}
      {atRisk === null ? <p>Local mode does not tell in advance which histories may come to lack steps.</p> : null}
    </section>
  );
}

function instances(count: number): string {
  if (count >= maximumCountedHistories) return `${maximumCountedHistories.toLocaleString("en")} Process instances or more`;
  return count === 1 ? "1 Process instance" : `${count.toLocaleString("en")} Process instances`;
}

/** In days where they are whole, in hours otherwise. */
function duration(milliseconds: number): string {
  const hours = Math.round(milliseconds / 3_600_000);
  const [count, unit] = hours >= 24 && hours % 24 === 0 ? [hours / 24, "day"] : [hours, "hour"];
  return `${count} ${unit}${count === 1 ? "" : "s"}`;
}
