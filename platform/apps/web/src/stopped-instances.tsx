import { useCallback, useRef, useState } from "react";

import type { PublicStoppedInstance, PublicStoppedInstances } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant, DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import styles from "./failing-instances.module.css";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { LatestRequest } from "./latest-request.ts";
import { processStopLabels, stopReasonText } from "./process-stop-label.ts";

const heading = "Stopped Process instances";

/** The last answer, `"unknown"` where it did not come, `null` before the first one. */
export type StoppedInstancesView = PublicStoppedInstances | "unknown" | null;

/** Reads the stopped instances beside the incidents: neither reading waits for the other or fails with it. */
export function useStoppedInstances(api: Pick<IncidentOperationsApi, "listStoppedInstances">) {
  const [view, setView] = useState<StoppedInstancesView>(null);
  const requests = useRef(new LatestRequest());
  const load = useCallback(async (): Promise<void> => {
    const generation = requests.current.begin();
    let next: StoppedInstancesView;
    try {
      next = await api.listStoppedInstances();
    } catch {
      next = "unknown";
    }
    if (requests.current.isCurrent(generation)) setView(next);
  }, [api]);
  return { view, load };
}

/** The instances that go on no more although their Process did not end, which no other list has. Nothing resumes one, so nothing is offered. */
export function StoppedInstancesSection({ view, openInstance }: Readonly<{ view: StoppedInstancesView; openInstance?: (processInstanceId: string) => void }>) {
  if (view === "unknown") {
    return (
      <section className={styles.failing} data-ui="stopped-instances" aria-label={heading}>
        <h3>{heading}</h3>
        <p role="status">Whether instances were stopped is not known: the platform could not read it. Reload the page to ask again.</p>
      </section>
    );
  }
  if (view === null || view.count === 0) return null;
  const { count, named, everyInstance } = view;
  const more = count - named.length;
  return (
    <section className={styles.failing} data-ui="stopped-instances" aria-label={heading}>
      <h3>{heading}</h3>
      <p>
        {count === 1 ? "1 Process instance goes on" : `${count.toLocaleString("en")} Process instances go on`} no more, although
        {count === 1 ? " its Process" : " their Process"} did not end. No other list has their tasks or incidents any more. What they did stays done. Nobody who had one of their tasks is told, so tell them.
      </p>
      <p>
        Nothing resumes a stopped instance. Open it to see how far it came, and start the work again if it is still needed.
        If this page also warns above that the engine takes no further waiting instance, or soon will not, first make room as it says there, or the new one may be stopped as well.
      </p>
      {named.length === 0 ? null : (
        <DataTable
          aria-label={heading}
          columns={columnsFor(openInstance)}
          responsiveMode={DataTableResponsiveMode.Cards}
          rowId={({ instance }) => instance.processInstanceId}
          rows={named}
        />
      )}
      {more === 0 ? null : <p role="status">{named.length === 0 ? "None of them can be named here" : `${more.toLocaleString("en")} more are not named here`}: only the newest instances are searched for them.</p>}
      {everyInstance ? null : <p>In local mode, the platform learns that an instance stopped when somebody opens its page or the metrics of its Process.</p>}
    </section>
  );
}

function columnsFor(openInstance: ((processInstanceId: string) => void) | undefined): readonly DataTableColumn<PublicStoppedInstance>[] {
  return [{
    id: "process", header: "Process", responsiveLabel: "Process",
    cell: ({ instance: { definition: { processId, version } } }) => <><code>{processId}</code> version {version}</>,
  }, {
    id: "stopped", header: "What happened", responsiveLabel: "What happened",
    cell: ({ stopped }) => processStopLabels[stopped],
  }, {
    id: "reason", header: "Reason", responsiveLabel: "Reason", cardWidth: DataTableCardWidth.Full,
    cell: ({ stopped, stopReason }) => stopReasonText(stopped, stopReason),
  }, {
    id: "instance", header: "Process instance", responsiveLabel: "Process instance", cardWidth: DataTableCardWidth.Full,
    cell: ({ instance: { processInstanceId } }) => openInstance === undefined
      ? <code>{processInstanceId}</code>
      : (
        <Button aria-label={`Open Process instance ${processInstanceId}`} variant={ButtonVariant.Secondary} onPress={() => { openInstance(processInstanceId); }}>
          {processInstanceId}
        </Button>
      ),
  }];
}
