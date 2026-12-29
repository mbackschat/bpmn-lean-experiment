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
        for {number(addresses.held)} of at most {number(addresses.limit)} different names and correlation values.
        {isFull ? " One of these limits is reached. " : " Once one of these limits is reached, "}
        {isFull ? "The engine stops" : "the engine stops"} each further instance that comes to such a wait, for good and however long it has run.
      </p>
      <p>
        Those that wait already go on. To make room, cancel instances that need not wait any more or let their Messages come,
        and start no new ones that will wait until then. No setting raises the limits.
      </p>
    </section>
  );
}

/** The Signals that left waiting instances out, which neither their sender nor anybody else was told. */
export function CutSignalsSection({ view, openInstance }: Readonly<{ view: FailingInstancesView; openInstance?: (processInstanceId: string) => void }>) {
  if (view === null || view === "unknown") return null;
  const shown = view.engine.ingress.cutSignals.filter(({ at }) => Date.now() - Date.parse(at) < cutSignalShownMs);
  if (shown.length === 0) return null;
  const heading = "Signals that did not reach every waiting instance";
  return (
    <section className={styles.failing} data-ui="cut-signals" aria-label={heading}>
      <h3>{heading}</h3>
      <p>
        A Signal that an instance sends reaches about 1,000 waiting instances at most. Each one below left others out that waited for it.
        How many is not known. The instance that sent it was told nothing and went on.
      </p>
      <p>
        Those left out still wait. Once an instance sends the same Signal again, it reaches the next ones. A Process that it starts, or a step that
        reacts to it each time, then begins once more as well.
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
