import type { PublicStoppedInstance } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant, DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import styles from "./failing-instances.module.css";
import { processStopLabels, stopReasonText } from "./process-stop-label.ts";
import { UnnamedEntries } from "./unnamed-entries.tsx";
import type { OlderStoppedInstances, StoppedInstancesView } from "./use-stopped-instances.ts";

const heading = "Stopped Process instances";

type StoppedInstancesSectionProps = Readonly<{
  view: StoppedInstancesView;
  /** Whether the last readings failed, so that what is shown is older than the rest of the page. */
  isAged?: boolean;
  older?: OlderStoppedInstances;
  loadOlder?: () => void;
  openInstance?: (processInstanceId: string) => void;
}>;

/** The instances that go on no more although their Process did not end, which no other list has. Nothing resumes one, so nothing is offered. */
export function StoppedInstancesSection({ view, isAged = false, older = "idle", loadOlder, openInstance }: StoppedInstancesSectionProps) {
  if (view === "unknown") {
    return (
      <section className={styles.failing} data-ui="stopped-instances" aria-label={heading}>
        <h3>{heading}</h3>
        <p role="status">Whether instances were stopped is not known: the platform could not read it. Reload the page to ask again.</p>
      </section>
    );
  }
  if (view === null || (view.count === 0 && view.everyInstance)) return null;
  const { count, named, unnamed, nextCursor, everyInstance } = view;
  const learns = everyInstance ? null : <p>In local mode, the platform learns that an instance stopped only when somebody opens its page or the metrics of its Process.</p>;
  const aged = isAged ? <p role="status">The platform could not read this list again. It is as it was at the last reading that went through.</p> : null;
  if (count === 0) {
    return (
      <section className={styles.failing} data-ui="stopped-instances" aria-label={heading}>
        <h3>{heading}</h3>
        <p>The platform knows of no stopped instance.</p>
        {aged}
        {learns}
      </section>
    );
  }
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
      {aged}
      <UnnamedEntries count={unnamed} one="stopped instance" many="stopped instances">The log of the platform server names what is missing.</UnnamedEntries>
      <DataTable
        aria-label={heading}
        columns={columnsFor(openInstance)}
        responsiveMode={DataTableResponsiveMode.Cards}
        rowId={({ instance }) => instance.processInstanceId}
        rows={named}
      />
      {nextCursor === null ? null : (
        <>
          <p>The {named.length.toLocaleString("en")} that {named.length === 1 ? "was" : "were"} noticed last {named.length === 1 ? "is" : "are"} shown.</p>
          {older === "failed" ? <p role="alert">The platform could not read the older ones. Try again.</p> : null}
          {loadOlder === undefined ? null : (
            <div>
              <Button variant={ButtonVariant.Secondary} isPending={older === "reading"} onPress={loadOlder}>{older === "reading" ? "Loading…" : "Load more"}</Button>
            </div>
          )}
        </>
      )}
      {learns}
    </section>
  );
}

function columnsFor(openInstance: ((processInstanceId: string) => void) | undefined): readonly DataTableColumn<PublicStoppedInstance>[] {
  return [{
    id: "process", header: "Process", responsiveLabel: "Process",
    cell: ({ instance: { definition: { processId, version } } }) => <><code>{processId}</code> version {version}</>,
  }, {
    id: "noticed", header: "Noticed", responsiveLabel: "Noticed",
    cell: ({ noticedAt }) => <time dateTime={noticedAt}>{new Date(noticedAt).toLocaleString()}</time>,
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
