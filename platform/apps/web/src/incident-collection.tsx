import { Fragment } from "react";
import type { Ref } from "react";

import type { PublicIncident, PublicListedIncident } from "@bpmn-lean/platform-contracts";
import {
  Button,
  ButtonVariant,
  DataTable,
  DataTableCardWidth,
  DataTableResponsiveMode,
} from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import { EntryMark } from "./entry-mark.tsx";
import { incidentKey } from "./incident-key.ts";
import { scriptFailureText } from "./script-end-texts.ts";
import { BusinessKeyLines, CalledInstance, ListedStep } from "./listed-step.tsx";
import styles from "./incident-collection.module.css";
import { takesClick } from "./takes-click.ts";

export type IncidentCollectionProps = Readonly<{
  /** What the table holds, as its name. */
  label?: string;
  incidents: readonly PublicListedIncident[];
  onSelect: (incident: PublicIncident) => void;
  rowRef: (incident: PublicIncident) => Ref<HTMLButtonElement>;
}>;

/** Shown only where there is a Script among the incidents: of any other step the engine tells no reason. */
const scriptReasonColumn: DataTableColumn<PublicListedIncident> = {
  id: "reason",
  header: "Reason",
  responsiveLabel: "Reason",
  cardWidth: DataTableCardWidth.Full,
  cell: ({ incident: { script, scriptFailure } }) => script === true ? scriptFailureText(scriptFailure) : "The handler of the step failed",
};

/** The current incidents that could be read, with navigation-only row affordances. */
export function IncidentCollection({
  label = "Current incidents",
  incidents,
  onSelect,
  rowRef,
}: IncidentCollectionProps) {
  const columns: readonly DataTableColumn<PublicListedIncident>[] = [{
    id: "processId",
    header: "Process ID",
    responsiveLabel: "Process ID",
    cell: (row) => (
      <Button
        ref={rowRef(row)}
        variant={ButtonVariant.Plain}
        aria-label={incidentSelectionName(row)}
        onClick={(click) => { if (takesClick(click)) onSelect(row); }}
      >
        <code>{row.hostingInstance.definition.processId}</code>
      </Button>
    ),
  }, {
    id: "hostingInstance",
    header: "Hosting Process instance",
    responsiveLabel: "Hosting Process instance",
    cell: (row) => <><code>{row.hostingInstance.processInstanceId}</code><BusinessKeyLines keys={row.businessKeys} /></>,
  }, {
    id: "element",
    header: "Step",
    responsiveLabel: "Step",
    cell: ({ hostingInstance, incident: { id: { effectId }, calledProcess }, stepName, mayBeOver }) => (
      <>
        <ListedStep elementId={effectId.elementId} stepName={stepName} />
        <CalledInstance hosting={hostingInstance.processInstanceId} own={effectId.processInstanceId} calledProcess={calledProcess} />
        <EntryMark mayBeOver={mayBeOver}>This incident may no longer be open.</EntryMark>
      </>
    ),
  }, {
    id: "activation",
    header: "Activation",
    responsiveLabel: "Activation",
    cell: (row) => row.incident.id.effectId.activation,
  }, {
    id: "generation",
    header: "Generation",
    responsiveLabel: "Generation",
    cell: (row) => row.incident.id.generation,
  }, ...(incidents.some(({ incident }) => incident.script === true) ? [scriptReasonColumn] : []), {
    id: "available",
    header: "Available",
    responsiveLabel: "Available",
    cardWidth: DataTableCardWidth.Full,
    cell: (row) => (
      <InteractionLabels interactions={row.availableInteractions} />
    ),
  }];
  return (
    <DataTable
      aria-label={label}
      columns={columns}
      responsiveMode={DataTableResponsiveMode.Cards}
      rowId={incidentKey}
      rows={incidents}
    />
  );
}

export function InteractionLabels({
  interactions,
}: Readonly<{ interactions: PublicIncident["availableInteractions"] }>) {
  return (
    <span className={styles.labels}>
      {interactions.map((interaction, index) => (
        <Fragment key={interaction.kind}>
          {index === 0 ? null : ", "}{interactionLabel(interaction)}
        </Fragment>
      ))}
    </span>
  );
}

export function incidentSelectionName(incident: PublicIncident): string {
  const { effectId } = incident.incident.id;
  return `View incident ${effectId.processInstanceId} ${effectId.elementId} activation ${effectId.activation} generation ${incident.incident.id.generation}`;
}

export function interactionLabel(
  interaction: PublicIncident["availableInteractions"][number],
): string {
  switch (interaction.kind) {
    case "retryIncident":
      return "Retry";
    case "cancelIncidentProcess":
      return "Cancel Process";
  }
}
