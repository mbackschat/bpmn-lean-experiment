import { useCallback } from "react";

import type { FailingInstanceReason, PublicFailingInstance, PublicFailingInstances } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant, DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import styles from "./failing-instances.module.css";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { usePagePart } from "./page-part.ts";
import type { PartView } from "./page-part.ts";

// Temporal keeps the end of the first attempt alone; a later one may end otherwise.
export const failingReasonText: Readonly<Record<FailingInstanceReason, string>> = {
  failed: "The engine failed at this step at least five times in a row.",
  notFinished: "The engine failed at this step at least five times in a row. The first time, an engine Worker took it and did not finish it in time.",
  otherRelease: "The engine failed at this step at least five times in a row. The first time, its release could not continue what an earlier one began.",
};

/** Of an instance the same reason can have a harmless cause, which Temporal tells from no other. The engine's own Workflows wait in no such line. */
const instanceReasonText: typeof failingReasonText = {
  ...failingReasonText,
  notFinished: "An engine Worker did not finish this step in time, at least five times in a row. That is no proof of a fault: after a start of the engine Workers an instance can wait for an hour or longer until others are rebuilt. The log of the engine Worker names most that fail by a cause of their own, but none over which the Worker itself died.",
};

export const failingStepsHeading = "Steps the engine fails to carry out";
const heading = failingStepsHeading;

/** Said wherever the page tells that an instance can be terminated, since each one that a change of the release broke can be saved; one that only waits needs no way back. */
export const keepAfterChange = "If the release was changed since the instance began, terminate none. Go back to the release before if the log says of it “this release cannot continue it”, or after more than an hour.";

export type FailingInstancesView = PartView<PublicFailingInstances>;

/** Whether the view tells of an instance, so that the page is not empty. */
export function tellsFailingInstance(view: FailingInstancesView): boolean {
  return view !== null && view !== "unknown" && (view.instances.length > 0 || view.unnamed > 0);
}

/** Reads the failing instances beside the incidents: neither reading waits for the other or fails with it. */
export function useFailingInstances(api: Pick<IncidentOperationsApi, "listFailingInstances">) {
  return usePagePart(useCallback(async () => await api.listFailingInstances(), [api]));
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
        at the latest after ten minutes, so an instance goes on once the engine is repaired, or once its turn comes if it only waits for others
        to be rebuilt. The log of the engine Worker tells the cause; terminate none before the log names it.
        Which step it is cannot be told, since only the instance knows it. Until then, an instance can
        only be terminated in Temporal, and its work is then lost. {keepAfterChange}
      </p>
      <p>
        An instance whose start is not confirmed goes on too, so a new start would give a second one. Terminating it in Temporal is no way out:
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
    cell: ({ reason }) => instanceReasonText[reason],
  }, {
    id: "since", header: "Since", responsiveLabel: "Since",
    cell: ({ since }) => since === null ? "Not known" : <time dateTime={since}>{new Date(since).toLocaleString()}</time>,
  }, {
    id: "instance", header: "Process instance", responsiveLabel: "Process instance", cardWidth: DataTableCardWidth.Full,
    // No page shows an instance whose start is not confirmed.
    cell: ({ instance: { processInstanceId }, start }) => start || openInstance === undefined
      ? <><code>{processInstanceId}</code>{start ? ", whose start is not confirmed" : null}</>
      : (
        <Button everyPress aria-label={`Open Process instance ${processInstanceId}`} variant={ButtonVariant.Secondary} onPress={() => { openInstance(processInstanceId); }}>
          {processInstanceId}
        </Button>
      ),
  }];
}
