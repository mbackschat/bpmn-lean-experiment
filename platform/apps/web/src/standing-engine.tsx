import type { EnginePart, PublicStandingEnginePart } from "@bpmn-lean/platform-contracts";
import { DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import styles from "./failing-instances.module.css";
import { failingReasonText } from "./failing-instances.tsx";
import type { FailingInstancesView } from "./failing-instances.tsx";

const heading = "Messages and new starts stand still";

const partText: Readonly<Record<EnginePart, string>> = {
  ingress: "The entrance for Messages, Signals, Timer starts and new deployments",
  registryShard: "The record of which instances wait for a Message or a Signal",
  keyShard: "The record of the deployed versions and what starts them",
  deployment: "The program of a deployed version",
};

const effectText: Readonly<Record<EnginePart, string>> = {
  ingress: "None of these is taken. A start or a step after which a Process waits for a Message or a Signal, or that sends a Signal, is not confirmed either.",
  registryShard: "The next Message or Signal waits for it, and all others behind that one. A start or a step after which a Process waits for one may not be confirmed.",
  keyShard: "Some Processes may neither be started nor get a new version. A Timer start that needs it waits, and all Messages and Signals behind that one.",
  deployment: "The next Message, Signal or Timer start that has to ask it waits, and all others behind that one.",
};

/** Whether the view tells of a part, so that the page is not empty. */
export function tellsStandingEngine(view: FailingInstancesView): boolean {
  return view !== null && view !== "unknown" && view.engine.parts.length > 0;
}

/** What stands of the engine itself, which all instances share. No operation of the platform reaches it, so none is offered. */
export function StandingEngineSection({ view }: Readonly<{ view: FailingInstancesView }>) {
  if (view === "unknown") {
    return (
      <section className={styles.failing} data-ui="standing-engine" aria-label="Messages and new starts">
        <h3>Messages and new starts</h3>
        <p role="status">Whether they stand still is not known: the engine could not be asked. Reload the page to ask again.</p>
      </section>
    );
  }
  if (view === null || !tellsStandingEngine(view)) return null;
  const { parts, more } = view.engine;
  return (
    <section className={styles.failing} data-ui="standing-engine" aria-label={heading}>
      <h3>{heading}</h3>
      <p>
        Wholly or in part: the engine fails at work of its own that all Process instances of this environment share. It takes Messages, Signals
        and Timer starts one after the other, so one that waits holds up all behind it. Steps that need none of this go on.
      </p>
      <p>
        The engine tries again by itself, at the latest after ten minutes, so everything goes on once the engine is repaired. The log of the
        engine Worker tells the cause. Where its release could not continue what an earlier one began, run the engine Workers of the earlier release again.
      </p>
      <p>
        Do not end any of this in Temporal: the engine does not begin it anew. Nobody has tried yet whether a Reset in Temporal helps,
        and it may lose a Message that was not taken yet.
      </p>
      <DataTable
        aria-label={heading}
        columns={columns}
        responsiveMode={DataTableResponsiveMode.Cards}
        rowId={({ part, reason }) => `${part} ${reason}`}
        rows={parts}
      />
      {more ? <p role="status">There are more than these.</p> : null}
    </section>
  );
}

const columns: readonly DataTableColumn<PublicStandingEnginePart>[] = [{
  id: "part", header: "What stands", responsiveLabel: "What stands", cardWidth: DataTableCardWidth.Full,
  cell: ({ part, count }) => <>{partText[part]}{count === 1 ? null : `, ${String(count)} of its kind`}</>,
}, {
  id: "effect", header: "What waits for it", responsiveLabel: "What waits for it", cardWidth: DataTableCardWidth.Full,
  cell: ({ part }) => effectText[part],
}, {
  id: "reason", header: "Reason", responsiveLabel: "Reason", cardWidth: DataTableCardWidth.Full,
  cell: ({ reason }) => failingReasonText[reason],
}, {
  id: "since", header: "Since", responsiveLabel: "Since",
  cell: ({ since }) => since === null ? "Not known" : <time dateTime={since}>{new Date(since).toLocaleString()}</time>,
}];
