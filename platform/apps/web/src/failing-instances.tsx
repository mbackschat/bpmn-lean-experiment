import { useCallback, useRef, useState } from "react";

import type { FailingInstanceReason, PublicFailingInstance, PublicFailingInstances } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant, DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import styles from "./failing-instances.module.css";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { LatestRequest } from "./latest-request.ts";

// Temporal keeps the end of the first attempt alone; a later one may end otherwise.
export const failingReasonText: Readonly<Record<FailingInstanceReason, string>> = {
  failed: "The engine failed at this step at least five times in a row.",
  notFinished: "The engine failed at this step at least five times in a row. The first time, an engine Worker took it and did not finish it in time.",
  otherRelease: "The engine failed at this step at least five times in a row. The first time, its release could not continue what an earlier one began.",
};

const heading = "Steps the engine fails to carry out";

/** The last answer, `"unknown"` where it did not come, `null` before the first one. */
export type FailingInstancesView = PublicFailingInstances | "unknown" | null;

/** Whether the view tells of an instance, so that the page is not empty. */
export function tellsFailingInstance(view: FailingInstancesView): boolean {
  return view !== null && view !== "unknown" && (view.instances.length > 0 || view.unnamed > 0);
}

/** Reads the failing instances beside the incidents: neither reading waits for the other or fails with it. */
export function useFailingInstances(api: Pick<IncidentOperationsApi, "listFailingInstances">) {
  const [view, setView] = useState<FailingInstancesView>(null);
  const requests = useRef(new LatestRequest());
  const load = useCallback(async (): Promise<void> => {
    const generation = requests.current.begin();
    let next: FailingInstancesView;
    try {
      next = await api.listFailingInstances();
    } catch {
      next = "unknown";
    }
    if (requests.current.isCurrent(generation)) setView(next);
  }, [api]);
  return { view, load };
}

/** The instances whose step the engine itself fails to carry out. No operation of the platform reaches one, so none is offered. */
export function FailingInstancesSection({ view, openInstance }: Readonly<{ view: FailingInstancesView; openInstance?: (processInstanceId: string) => void }>) {
  if (view === "unknown") {
    return (
      <section className={styles.failing} data-ui="failing-instances" aria-label={heading}>
        <h3>{heading}</h3>
        <p role="status">Whether there are such steps is not known, nor whether Messages and new starts stand still: the engine could not be asked. Reload the page to ask again.</p>
      </section>
    );
  }
  if (view === null || !tellsFailingInstance(view)) return null;
  const { instances, unnamed, more } = view;
  return (
    <section className={styles.failing} data-ui="failing-instances" aria-label={heading}>
      <h3>{heading}</h3>
      <p>
        These Process instances stand still, and Cancel Process does not reach them. The engine tries each step again by itself,
        at the latest after ten minutes, so an instance goes on once the engine is repaired. The log of the engine Worker tells the cause.
        Which step it is cannot be told, since only the instance knows it. Until then, an instance can only be ended in Temporal.
      </p>
      <p>
        An instance whose start is not confirmed goes on too, so a new start would give a second one. Ending it in Temporal is no way out:
        its start can then stay open for good.
      </p>
      {instances.length === 0 ? null : (
        <DataTable
          aria-label={heading}
          columns={columnsFor(openInstance)}
          responsiveMode={DataTableResponsiveMode.Cards}
          rowId={({ instance }) => instance.processInstanceId}
          rows={instances}
        />
      )}
      {unnamed === 0 ? null : (
        <p role="status">
          {instances.length === 0 ? "" : "And "}{unnamed} {unnamed === 1 ? "Process instance" : "Process instances"} whose Process the platform cannot name,
          such as one whose Message start is not confirmed.
        </p>
      )}
      {more ? <p role="status">There are more than these.</p> : null}
    </section>
  );
}

function columnsFor(openInstance: ((processInstanceId: string) => void) | undefined): readonly DataTableColumn<PublicFailingInstance>[] {
  return [{
    id: "process", header: "Process", responsiveLabel: "Process",
    cell: ({ instance: { definition: { processId, version } } }) => <><code>{processId}</code> version {version}</>,
  }, {
    id: "reason", header: "Reason", responsiveLabel: "Reason", cardWidth: DataTableCardWidth.Full,
    cell: ({ reason }) => failingReasonText[reason],
  }, {
    id: "since", header: "Since", responsiveLabel: "Since",
    cell: ({ since }) => since === null ? "Not known" : <time dateTime={since}>{new Date(since).toLocaleString()}</time>,
  }, {
    id: "instance", header: "Process instance", responsiveLabel: "Process instance", cardWidth: DataTableCardWidth.Full,
    // No page shows an instance whose start is not confirmed.
    cell: ({ instance: { processInstanceId }, start }) => start || openInstance === undefined
      ? <><code>{processInstanceId}</code>{start ? ", whose start is not confirmed" : null}</>
      : (
        <Button aria-label={`Open Process instance ${processInstanceId}`} variant={ButtonVariant.Secondary} onPress={() => { openInstance(processInstanceId); }}>
          {processInstanceId}
        </Button>
      ),
  }];
}
