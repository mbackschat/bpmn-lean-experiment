import { SignalFailureReason } from "@bpmn-lean/platform-contracts";
import type { PublicFailedSignal } from "@bpmn-lean/platform-contracts";
import { DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import styles from "./failing-instances.module.css";
import type { FailingInstancesView } from "./failing-instances.tsx";
import { NamedInstance, isSignalShown } from "./named-instance.tsx";

type OpenInstance = (processInstanceId: string) => void;

/** The Signals whose receiver failed, which their sender was not told and of which the receiver keeps no trace. */
export function FailedSignalsSection({ view, openInstance }: Readonly<{ view: FailingInstancesView; openInstance?: OpenInstance }>) {
  if (view === null || view === "unknown") return null;
  const shown = view.engine.ingress.failedSignals.filter(({ last }) => isSignalShown(last));
  if (shown.length === 0) return null;
  const heading = "Signals that failed at their receiver";
  const kinds = new Set(shown.map(({ receiver }) => receiver.kind));
  return (
    <section className={styles.failing} data-ui="failed-signals" aria-label={heading}>
      <h3>{heading}</h3>
      <p>
        An instance sent a Signal, and whoever it was for failed at what comes next. The instance that sent it was told nothing and went on. Each line
        stands for all failures of one cause and names the last of them. Only the newest causes are kept, eight at most.
      </p>
      {kinds.has("waits") ? (
        <p>
          An instance that was left waiting stood where it was, as if no Signal had come. Open it to see whether it still waits there. These pages cannot change
          its data. If one of its open tasks enters what the next steps need, complete that task first. Otherwise only a corrected version of the Process helps: deploy it, end the
          waiting instance with Cancel Process on its page, and start the work again where all its steps may happen twice.
        </p>
      ) : null}
      {kinds.has("start") ? (
        <p>
          A Process that was not started left no instance. Deploy a corrected version of it, so that the next Signal starts it. If its work is needed
          now, start it yourself, provided that it has a start of its own beside the Signal.
        </p>
      ) : null}
      <p>
        Nothing sends the Signal again, and these pages cannot: only an instance that comes to the sending step does. Starting the Process of such an
        instance again therefore helps only where all its steps may happen twice. The Signal then reaches everybody who waits for it, and a
        Process that it starts begins once more as well.
      </p>
      <DataTable
        aria-label={heading}
        columns={columnsFor(openInstance)}
        responsiveMode={DataTableResponsiveMode.Cards}
        rowId={(line) => String(shown.indexOf(line))}
        rows={shown}
      />
    </section>
  );
}

function columnsFor(openInstance: OpenInstance | undefined): readonly DataTableColumn<PublicFailedSignal>[] {
  const opening = openInstance === undefined ? {} : { openInstance };
  return [{
    id: "last", header: "Last time", responsiveLabel: "Last time",
    cell: ({ count, first, last }) => <><Instant at={last} />{count === 1 ? null : <>, {count.toLocaleString("en")} times since <Instant at={first} /></>}</>,
  }, {
    id: "receiver", header: "What it was for", responsiveLabel: "What it was for", cardWidth: DataTableCardWidth.Full,
    cell: ({ elementId, receiver }) => receiver.kind === "waits"
      ? <><NamedInstance instance={receiver.instance} {...opening} /> was left waiting at <code>{elementId}</code></>
      : <>{receiver.processId === null ? "A Process that the platform cannot name" : <code>{receiver.processId}</code>} was not started at <code>{elementId}</code></>,
  }, {
    id: "reason", header: "Why", responsiveLabel: "Why", cardWidth: DataTableCardWidth.Full, cell: ({ reason }) => signalFailureText(reason),
  }, {
    id: "sender", header: "Sent by", responsiveLabel: "Sent by", cardWidth: DataTableCardWidth.Full,
    cell: ({ sender }) => <NamedInstance instance={sender} {...opening} />,
  }];
}

function Instant({ at }: Readonly<{ at: string }>) {
  return <time dateTime={at}>{new Date(at).toLocaleString()}</time>;
}

export function signalFailureText(reason: SignalFailureReason): string {
  switch (reason) {
    case SignalFailureReason.DataMissing:
      return "A step after it reads data that is not there.";
    case SignalFailureReason.ResultNotStorable:
      return "A step after it computes something that the engine cannot compute or store. Shorter texts or smaller numbers can help.";
    case SignalFailureReason.TooMuchData:
      return "It would have held or passed on more data at once than the engine can take. Shorter texts can help.";
    case SignalFailureReason.TooManySteps:
      return "It would have run more steps at once than the engine can take, as in a loop that does not end.";
    case SignalFailureReason.TooManyTimers:
      return "It would have waited for more Timers at once than the engine can keep.";
    case SignalFailureReason.NoIdentity:
      return "The engine could not name the new instance: the name would be too long, or an instance has it already.";
    case SignalFailureReason.VersionLost:
      return "The engine no longer has this version of the Process. Deploy the Process again.";
    case SignalFailureReason.StepFailed:
      return "A step after it failed, or is one that the engine cannot carry out. Whoever maintains the process model can find it from the step named here on.";
  }
}
