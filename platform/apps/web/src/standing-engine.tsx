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
  timerStart: "A Timer start that is due",
};

const effectText: Readonly<Record<EnginePart, string>> = {
  ingress: "Every Message, Signal, Timer start and new deployment. A start or a step, Cancel Process included, is not confirmed if it changes which Messages or Signals a Process waits for, or sends a Signal.",
  registryShard: "The next Message or Signal, and all others behind it. A start or a step, Cancel Process included, may not be confirmed if it changes which of them a Process waits for. Once ten of these wait, the engine takes nothing more.",
  keyShard: "The first new deployment that needs it, and then every other one, of any Process. Behind such a deployment, or if it needs the record itself, a Timer start waits too, and all Messages and Signals behind that. Some Processes cannot be started.",
  deployment: "The next Message, Signal or Timer start that has to ask it, and all others behind that one.",
  timerStart: "Only the Process it starts, which does not begin.",
};

/** Whether the view tells of a part, so that the page is not empty. */
export function tellsStandingEngine(view: FailingInstancesView): boolean {
  return view !== null && view !== "unknown" && view.engine.parts.length > 0;
}

/** What stands of the engine itself, which all instances share. No operation of the platform reaches it, so none is offered. */
export function StandingEngineSection({ view }: Readonly<{ view: FailingInstancesView }>) {
  // One sentence for both is enough, and the section of the instances says it.
  if (view === null || view === "unknown" || !tellsStandingEngine(view)) return null;
  const { parts, more } = view.engine;
  return (
    <section className={styles.failing} data-ui="standing-engine" aria-label={heading}>
      <h3>{heading}</h3>
      <p>
        Wholly or in part: the engine fails at work of its own, on which Messages, Signals and new starts of this environment depend. It takes
        them one after the other, so one that waits holds up all behind it. Steps that need none of this go on.
      </p>
      <p>
        The log of the engine Worker tells the cause. The engine tries again by itself, at the latest after ten minutes, so everything goes on
        once a release runs that can do the work.
      </p>
      <p>
        To change the release, first stop all engine Workers of the present one. Then start those of the release that fits: the one that this
        environment was running before, or a repaired one. Never run both at once. An instance that the present release has begun may then fail in its turn.
      </p>
      <p>
        Do not end or reset any of this in Temporal. The engine does not begin it anew, and a Reset loses what was not taken yet and can lose what was.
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
