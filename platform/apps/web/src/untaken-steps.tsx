import type { PublicUntakenHandler, PublicUntakenSteps, UntakenStepHandler, UntakenStepReason } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant, DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import { LineMark } from "./entry-mark.tsx";
import styles from "./untaken-steps.module.css";

const reasonText: Readonly<Record<UntakenStepReason, string>> = {
  notTaken: "No Worker has taken this step since it became due",
  nextAttemptNotTaken: "No Worker has taken the next attempt of this step",
  notBegun: "Workers take this step again and again, but cannot begin it",
  unanswered: "This step's service is called again and again, but has not answered in time",
  workerLost: "This step was called at least five times without a result. At the last call that ended, the program behind the handler gave no sign of life any more: it ended, hangs or lost its connection to Temporal. Restart that program. If this comes back, a single call may stop the program each time, and all its other calls are lost too, so this step need not be the cause. Look in that program's own log for the calls that began and did not end, and have the handler corrected. Use Cancel Process only for an instance that is known to be the cause.",
};

/** No Worker of the engine is missing where a Script is told, since one had to answer for its instance just before. */
const scriptReasonText: Readonly<Record<UntakenStepReason, string>> = {
  notTaken: "No Worker has taken this Script since it became due. All Workers of the engine are busy with other Scripts, or one has only just started. Another engine Worker evaluates four more at a time.",
  nextAttemptNotTaken: "No Worker has taken the next attempt of this Script. All Workers of the engine are busy with other Scripts, or one has only just started. Another engine Worker evaluates four more at a time.",
  notBegun: "This Script is taken again and again, but gets no process to evaluate it in. The Worker that took it may lack memory, or may not be allowed to start processes. The Worker's log names the reason.",
  unanswered: reasonText.unanswered,
  workerLost: reasonText.workerLost,
};

const heading = "Steps waiting for a Worker or a service";

/** The reasons whose time is the latest at which the wait can have begun. */
const beginsUnknown: ReadonlySet<UntakenStepReason> = new Set(["notBegun", "unanswered", "workerLost"]);

/**
 * The steps that wait for a Worker or for the answer of a service, by the handler they wait for. They are no failures and there is no
 * operation on them: they go on by themselves once a Worker takes them and gets an answer. A step the engine has not handed out yet is missing from every count,
 * so each is told as a minimum.
 */
export function UntakenStepsSection({ untaken, openInstance }: Readonly<{ untaken: PublicUntakenSteps; openInstance?: (processInstanceId: string) => void }>) {
  const { handlers, moreHandlers, unknownInstances } = untaken;
  return (
    <section className={styles.untaken} data-ui="untaken-steps" aria-label={heading}>
      <h3>{heading}</h3>
      {handlers.length === 0 ? null : (
        <>
          <p>
            These steps have waited for a Worker for five minutes or longer, or the service they call does not answer, or the Workers that take them are lost. The Worker may be missing, stopped or busy, or unable to begin them.
            Each one goes on by itself once a Worker begins it and the service it calls, if any, answers.
          </p>
          <DataTable
            aria-label={heading}
            columns={columnsFor(openInstance)}
            responsiveMode={DataTableResponsiveMode.Cards}
            rowId={({ handler, reason }) => JSON.stringify([handler?.protocol ?? null, handler?.operation ?? null, reason])}
            rows={handlers}
          />
        </>
      )}
      {moreHandlers === 0 ? null : <p>And {counted(moreHandlers, "more line", "more lines")}, whose steps have waited less long.</p>}
      {unknownInstances === 0 ? null : (
        <p role="status">
          Whether a Worker has taken every step is not known for {counted(unknownInstances, "Process instance", "Process instances")}, so more steps may wait.
        </p>
      )}
    </section>
  );
}

function columnsFor(openInstance: ((processInstanceId: string) => void) | undefined): readonly DataTableColumn<PublicUntakenHandler>[] {
  return [{
    id: "handler", header: "Waits for", responsiveLabel: "Waits for", cardWidth: DataTableCardWidth.Full,
    cell: ({ handler }) => <Handler handler={handler} />,
  }, {
    id: "reason", header: "Reason", responsiveLabel: "Reason", cardWidth: DataTableCardWidth.Full,
    cell: ({ handler, reason }) => (handler === null ? scriptReasonText : reasonText)[reason],
  }, {
    id: "steps", header: "Steps", responsiveLabel: "Steps",
    cell: (line) => (
      <>{`At least ${counted(line.steps, "step", "steps")} in at least ${counted(line.instances, "Process instance", "Process instances")}`}<LineMark steps={line.steps} instances={line.instances} mayBeOverInstances={line.mayBeOverInstances} /></>
    ),
  }, {
    id: "since", header: "Longest since", responsiveLabel: "Longest since",
    cell: ({ reason, since }) => <>{beginsUnknown.has(reason) ? "At least since " : null}<time dateTime={since}>{new Date(since).toLocaleString()}</time></>,
  }, {
    id: "places", header: "Where", responsiveLabel: "Where", cardWidth: DataTableCardWidth.Full,
    cell: ({ places, morePlaces }) => (
      <ul>
        {places.map(({ processId, version, calledProcessId, elementId, among }) => (
          <li key={JSON.stringify([processId, version, calledProcessId, elementId])}>
            {among ? "Perhaps " : null}<code>{elementId}</code> in {calledProcessId === null ? null : <>called Process <code>{calledProcessId}</code>, in an instance of </>}
            <code>{processId}</code> version {version}
          </li>
        ))}
        {morePlaces === 0 ? null : <li>and {morePlaces} more</li>}
      </ul>
    ),
  }, {
    id: "example", header: "Waits longest", responsiveLabel: "Waits longest", cardWidth: DataTableCardWidth.Full,
    cell: ({ example: { processInstanceId } }) => openInstance === undefined ? <code>{processInstanceId}</code> : (
      <Button aria-label={`Open Process instance ${processInstanceId}`} variant={ButtonVariant.Secondary} onPress={() => { openInstance(processInstanceId); }}>
        {processInstanceId}
      </Button>
    ),
  }];
}

function Handler({ handler }: Readonly<{ handler: UntakenStepHandler }>) {
  return handler === null ? "Scripts" : <>The handler <code>{handler.operation}</code> of <code>{handler.protocol}</code></>;
}

function counted(count: number, one: string, many: string): string {
  return `${count} ${count === 1 ? one : many}`;
}
