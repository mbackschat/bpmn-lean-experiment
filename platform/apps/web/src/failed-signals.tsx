import { SignalFailureReason } from "@bpmn-lean/platform-contracts";
import type { PublicFailedSignal } from "@bpmn-lean/platform-contracts";
import { DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import styles from "./failing-instances.module.css";
import type { FailingInstancesView } from "./failing-instances.tsx";
import { keyBeforeWait, waitWithoutKey } from "./message-key-texts.ts";
import { NamedInstance, isSignalShown } from "./named-instance.tsx";
import { tooMuchForScriptText } from "./script-end-texts.ts";

type OpenInstance = (processInstanceId: string) => void;

/** Why a receiver failed although nothing in its model is wrong. */
const outsideTheModel: ReadonlySet<SignalFailureReason> = new Set([SignalFailureReason.InstanceFull, SignalFailureReason.NoIdentity, SignalFailureReason.VersionLost, SignalFailureReason.EndedFromOutside,
  SignalFailureReason.NoAnswer]);

/** Whether the view shows a Signal that did not do what it was sent for, so that the page is not empty. */
export function tellsSignal(view: FailingInstancesView): boolean {
  if (view === null || view === "unknown") return false;
  const { cutSignals, failedSignals } = view.engine.ingress;
  return cutSignals.some(({ at }) => isSignalShown(at)) || failedSignals.some(({ last }) => isSignalShown(last));
}

/** The Signals whose receiver failed, which their sender was not told and of which the receiver keeps no trace. */
export function FailedSignalsSection({ view, openInstance }: Readonly<{ view: FailingInstancesView; openInstance?: OpenInstance }>) {
  if (view === null || view === "unknown") return null;
  const shown = view.engine.ingress.failedSignals.filter(({ last }) => isSignalShown(last));
  if (shown.length === 0) return null;
  const heading = "Signals that failed at their receiver";
  const kinds = new Set(shown.map(({ receiver }) => receiver.kind));
  const failedToGoOn = shown.some(({ reason, receiver }) => receiver.kind === "waits" && !outsideTheModel.has(reason));
  const failedToBegin = shown.some(({ reason, receiver }) => receiver.kind === "start" && !outsideTheModel.has(reason));
  return (
    <section className={styles.failing} data-ui="failed-signals" aria-label={heading}>
      <h3>{heading}</h3>
      <p>
        An instance sent a Signal, and whoever it was for did not take it or failed at what comes next. The instance that sent it was told nothing and went on. Each line
        stands for all failures of one cause and names the last of them, not the others. Only the newest causes are kept, eight at most.
      </p>
      {kinds.has("waits") ? (
        <p>
          An instance that was left waiting stood where it was, as if no Signal had come. Open it to see whether it still waits there. Where a line counts
          several times, every instance of the same version that waits at the same step may be one of the others.
          {failedToGoOn ? (
            <>
              {" "}These pages cannot change its data. If one of its open tasks enters what the next steps need, complete that task first. Otherwise only a corrected
              version of the Process helps: deploy it, end the waiting instance with Cancel Process on its page, and start the work again where all its steps may
              happen twice.
            </>
          ) : null}
          {shown.some(({ reason }) => reason === SignalFailureReason.InstanceFull) ? (
            <>
              {" "}One that had taken as much as it may has nothing wrong in its Process. If it waits for a service, see that the service answers: the instance then takes later
              Signals again, and it can be ended with Cancel Process on its page. If it waits for none, it takes later Signals again by itself.
            </>
          ) : null}
        </p>
      ) : null}
      {kinds.has("start") ? (
        <p>
          A Process that was not started left no instance.{" "}
          {failedToBegin ? "Where a step of it failed, deploy a corrected version, so that the next Signal starts it. " : null}
          If its work is needed now, start it yourself, provided that it has a start of its own beside the Signal.
        </p>
      ) : null}
      {failedToGoOn || failedToBegin ? (
        <p>
          The version named here is that of the Process that was started. The step can stand in the file of a Process that it calls. If several of these files
          have a step with this ID, the line counts them together if they failed for the same reason, so look at each of them. Then correct the file with the fault,
          deploy that file first, and then the files of the processes that call it, which keep the version they call until they are deployed again. The page
          of the corrected version lists them.
        </p>
      ) : null}
      {kinds.has("mayStart") ? (
        <p>
          The engine lost the current version of a Process, and with it which Signals start that Process. Everybody else was reached. If the Process should have begun,
          start it yourself. Deploy it again, so that later Signals start it. “Add BPMN definition” names the lost version if the platform still knows it.
        </p>
      ) : null}
      {kinds.has("mayWait") ? (
        <p>
          An instance that did not answer the engine may have missed the Signal, and nobody knows whether it waited for it. The engine asks such an instance for at
          least ten minutes, longer if there are many. For an hour after that, it waits for only two attempts, as long as no more instances are silent than it gave
          up before. An instance with nothing wrong can be among them, if the engine had too much to do, if broken instances beside it took the time, or if it only
          waited to be rebuilt in another engine Worker, as after a restart. A line counts how often an instance was left out, and names
          the last one alone: these pages cannot tell the others. The log of the engine Worker names them, ten at most each time some are left out, with the number of
          the rest. Open an instance to see whether it goes on: if it still waits for the Signal, it needs the
          Signal once more.
        </p>
      ) : null}
      <p>
        Nothing sends the Signal again, and these pages cannot: only an instance that comes to the sending step does. Starting the Process of such an
        instance again therefore helps only where all its steps may happen twice. The Signal then reaches those who wait for it, about 1,000 at most, and a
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
    cell: (line) => <FailedReceiver line={line} {...opening} />,
  }, {
    id: "reason", header: "Why", responsiveLabel: "Why", cardWidth: DataTableCardWidth.Full, cell: ({ reason }) => signalFailureText(reason),
  }, {
    id: "sender", header: "Sent by", responsiveLabel: "Sent by", cardWidth: DataTableCardWidth.Full,
    cell: ({ sender }) => <NamedInstance instance={sender} {...opening} />,
  }];
}

function FailedReceiver({ line: { elementId, process, receiver }, openInstance }: Readonly<{ line: PublicFailedSignal; openInstance?: OpenInstance }>) {
  switch (receiver.kind) {
    case "waits":
      return (
        <>
          <NamedInstance instance={receiver.instance} {...(openInstance === undefined ? {} : { openInstance })} />
          {receiver.instance !== null || process === null ? null : <>, of <ProcessVersion process={process} />,</>} was left waiting at <code>{elementId}</code>
        </>
      );
    case "start":
      return (
        <>
          {process !== null ? <ProcessVersion process={process} />
            : receiver.processId === null ? "A Process that the platform cannot name" : <><code>{receiver.processId}</code>, of a version that nobody can tell,</>} was not started at <code>{elementId}</code>
        </>
      );
    case "mayWait":
      return <><NamedInstance instance={receiver.instance} {...(openInstance === undefined ? {} : { openInstance })} /> did not answer and may have missed it</>;
    case "mayStart":
      return "A Process whose version the engine lost may not have been started";
  }
}

function ProcessVersion({ process: { processId, version } }: Readonly<{ process: NonNullable<PublicFailedSignal["process"]> }>) {
  return <><code>{processId}</code> version {version}</>;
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
    case SignalFailureReason.TooMuchForScript:
      return `It ${tooMuchForScriptText}`;
    case SignalFailureReason.TooManySteps:
      return "It would have run more steps at once than the engine can take, as in a loop that does not end.";
    case SignalFailureReason.TooManyTimers:
      return "It would have waited for more Timers at once than the engine can keep.";
    case SignalFailureReason.KeyMissing:
    case SignalFailureReason.KeyEmpty:
    case SignalFailureReason.KeyNotText:
      return `After it, the instance would ${waitWithoutKey(reason)} Tell whoever maintains the process model ${keyBeforeWait}.`;
    case SignalFailureReason.InstanceFull:
      return "The instance had taken as much as the engine lets it take at one stretch. It takes more once a service that it waits for has answered, or a moment later if it waits for none.";
    case SignalFailureReason.NoIdentity:
      return "The engine could not name the new instance: the name would be too long, or an instance has it already. The name comes from the instance that sent the Signal, so a corrected version of this Process does not help.";
    case SignalFailureReason.VersionLost:
      return "The engine no longer has this version of the Process. Deploy the Process again.";
    case SignalFailureReason.EndedFromOutside:
      return "Somebody ended the new instance in the engine before it did anything.";
    case SignalFailureReason.NoAnswer:
      return "The instance did not answer the engine in time, so the engine went on without it.";
    case SignalFailureReason.StepFailed:
      return "A step after it failed, or is one that the engine cannot carry out. Whoever maintains the process model can find it from the step named here on.";
  }
}
