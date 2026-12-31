import type { PublicCutSignal, PublicWaitingRoom } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant, DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import styles from "./failing-instances.module.css";
import type { FailingInstancesView } from "./failing-instances.tsx";

/**
 * From four fifths on the page warns. At 200 further waiting instances a day that is about eight days before the engine
 * stops the first one, a judgement and no measurement.
 */
const warnsFrom = 0.8;

/** For how long a Signal that left somebody out is shown. The engine remembers the newest ones without an end. */
const cutSignalShownMs = 30 * 86_400_000;

/** The room of the waiting instances once it is worth a warning, `null` before and where nobody knows it. */
export function scarceWaitingRoom(view: FailingInstancesView): PublicWaitingRoom | null {
  const waiting = view === null || view === "unknown" ? null : view.engine.ingress.waiting;
  return waiting !== null && [waiting.instances, waiting.addresses].some(({ held, limit }) => held >= warnsFrom * limit) ? waiting : null;
}

/** Warns that the engine soon stops each further instance that comes to wait, or does so already. */
export function WaitingRoomSection({ view }: Readonly<{ view: FailingInstancesView }>) {
  const waiting = scarceWaitingRoom(view);
  if (waiting === null) return null;
  const { instances, addresses } = waiting;
  const isFull = [instances, addresses].some(({ held, limit }) => held >= limit);
  const heading = isFull ? "The engine stops every further instance that comes to wait" : "The engine soon takes no further waiting instance";
  return (
    <section className={styles.failing} data-ui="waiting-room" aria-label={heading}>
      <h3>{heading}</h3>
      <p role="alert">
        {number(instances.held)} of at most {number(instances.limit)} Process instances wait for a Message or a Signal,
        together at {number(addresses.held)} of at most {number(addresses.limit)} waiting points.
        {isFull ? " One of these limits is reached. " : " Once one of these limits is reached, "}
        {isFull ? "The engine stops" : "the engine stops"} each further instance that comes to such a wait, for good and however long it has run.
      </p>
      <p>
        An instance that waits already is safe only until it goes on: when it comes to its next wait, or to a step with more waiting points,
        it can be stopped as well. So not only new instances are concerned, and those that have run long are at risk first.
      </p>
      <p>
        A waiting point is one Message or Signal that one instance waits for. Two instances that wait for the same Signal count as two. An open
        task counts too if a Message or a Signal can interrupt it or go with it; a Timer does not count.
      </p>
      <p>
        Only an instance that ends surely makes room. End one that is not needed any more with Cancel Process on its page under Operations,
        Process instances. Completing a task or sending a Message makes room only where the instance then comes to no further wait; otherwise it
        can be stopped there. The two numbers here then fall. Until then, start nothing that will wait. No setting raises the limits.
      </p>
    </section>
  );
}

/** The Signals that left somebody out, which neither their sender nor anybody else was told. */
export function CutSignalsSection({ view, openInstance }: Readonly<{ view: FailingInstancesView; openInstance?: (processInstanceId: string) => void }>) {
  if (view === null || view === "unknown") return null;
  const shown = view.engine.ingress.cutSignals.filter(({ at }) => Date.now() - Date.parse(at) < cutSignalShownMs);
  if (shown.length === 0) return null;
  const heading = "Signals that did not reach everybody";
  return (
    <section className={styles.failing} data-ui="cut-signals" aria-label={heading}>
      <h3>{heading}</h3>
      <p>
        A Signal that an instance sends reaches about 1,000 waiting instances at most, together with the Signals that those send in turn. Each one
        below left somebody out. How many is not known. The instance that sent it was told nothing and went on.
      </p>
      <p>
        A waiting instance that was left out still waits. But a Process that the Signal starts may not have begun, and nothing begins it later:
        start it yourself if its work is needed and it has a start of its own beside the Signal.
      </p>
      <p>
        These pages cannot send a Signal: only an instance that comes to the sending step does. Starting the Process of
        such an instance again therefore helps only where all its steps may happen twice. The Signal then reaches the next ones, about 1,000 at
        most again. A Process that it starts, or a step that reacts to it each time, then begins once more as well.
      </p>
      <DataTable
        aria-label={heading}
        columns={columnsFor(openInstance)}
        responsiveMode={DataTableResponsiveMode.Cards}
        rowId={(cut) => String(shown.indexOf(cut))}
        rows={shown}
      />
    </section>
  );
}

function columnsFor(openInstance: ((processInstanceId: string) => void) | undefined): readonly DataTableColumn<PublicCutSignal>[] {
  return [{
    id: "at", header: "Sent", responsiveLabel: "Sent",
    cell: ({ at }) => <time dateTime={at}>{new Date(at).toLocaleString()}</time>,
  }, {
    id: "reached", header: "Reached", responsiveLabel: "Reached",
    cell: ({ reached }) => `${number(reached)}, and left others out`,
  }, {
    id: "instance", header: "Sent by", responsiveLabel: "Sent by", cardWidth: DataTableCardWidth.Full,
    cell: ({ instance }) => {
      if (instance === null) return "An instance that the platform cannot name";
      const { definition: { processId, version }, processInstanceId } = instance;
      return (
        <>
          <code>{processId}</code> version {version}{" "}
          {openInstance === undefined ? <code>{processInstanceId}</code> : (
            <Button aria-label={`Open Process instance ${processInstanceId}`} variant={ButtonVariant.Secondary} onPress={() => { openInstance(processInstanceId); }}>
              {processInstanceId}
            </Button>
          )}
        </>
      );
    },
  }];
}

function number(value: number): string {
  return value.toLocaleString("en");
}
