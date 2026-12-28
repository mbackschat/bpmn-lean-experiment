import { useCallback, useRef, useState } from "react";

import { assumedRetentionMs, maximumCountedHistories } from "@bpmn-lean/platform-contracts";
import type { PublicHistoryInstances, PublicHistoryLosses } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant, DataTable, DataTableCardWidth, DataTableResponsiveMode, InlineDisclosure } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import styles from "./history-losses.module.css";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { LatestRequest } from "./latest-request.ts";

const heading = "Incomplete histories";

/** The last answer, `"unknown"` where it did not come, `null` before the first one. */
export type HistoryLossesView = PublicHistoryLosses | "unknown" | null;

/** Whether the view tells of steps that are lost unless somebody acts in time. */
export function mayLoseSteps(view: HistoryLossesView): boolean {
  return view !== null && view !== "unknown" && view.recovery !== null && view.recovery.atRisk.instances > 0;
}

/** Whether the view asks for something to be done. What is lost for good asks for nothing, and it stays for ever. */
export function asksForAction(view: HistoryLossesView): boolean {
  return mayLoseSteps(view) || (view !== null && view !== "unknown" && view.recovery !== null && view.recovery.unknown.count > 0);
}

/** Reads the losses beside the incidents: neither reading waits for the other or fails with it. */
export function useHistoryLosses(api: Pick<IncidentOperationsApi, "readHistoryLosses">) {
  const [view, setView] = useState<HistoryLossesView>(null);
  const requests = useRef(new LatestRequest());
  const load = useCallback(async (): Promise<void> => {
    const generation = requests.current.begin();
    let next: HistoryLossesView;
    try {
      next = await api.readHistoryLosses();
    } catch {
      next = "unknown";
    }
    if (requests.current.isCurrent(generation)) setView(next);
  }, [api]);
  return { view, load };
}

/** The histories that lack steps, that may come to and that are not read on, with what an operator can do and which they are. */
export function HistoryLossesSection({ view, openInstance }: Readonly<{ view: HistoryLossesView; openInstance?: (processInstanceId: string) => void }>) {
  if (view === "unknown") {
    return (
      <section className={styles.losses} data-ui="history-losses" aria-label={heading}>
        <h3>{heading}</h3>
        <p role="status">Whether steps are missing in a history is not known: the platform could not read it. Reload the page to ask again.</p>
      </section>
    );
  }
  if (view === null) return null;
  const { withGap, recovery, retentionMs } = view;
  const { unknown, givenUp } = recovery ?? withoutRecovery;
  if (!mayLoseSteps(view) && unknown.count + givenUp.count + withGap.count === 0) return null;
  return (
    <section className={styles.losses} data-ui="history-losses" aria-label={heading}>
      <h3>{heading}</h3>
      {recovery === null || recovery.atRisk.instances === 0 ? null : <AtRisk atRisk={recovery.atRisk} retentionMs={retentionMs} />}
      {unknown.count === 0 ? null : (
        <>
          <p role="status">
            The engine does not know {instances(unknown.count)} whose end the platform has not read
            {unknown.since === null ? null : <>, the first since <time dateTime={unknown.since}>{moment(new Date(unknown.since))}</time></>}.
            Either such an instance ended while the platform did not read it, and Temporal deleted it after its retention period, or somebody
            deleted it there, or Temporal lost data, or the platform reaches another Temporal server or Namespace than before.
          </p>
          <p>
            Check that address first: while it is wrong, steps can be lost. Once the engine knows an instance again, the platform reads on by itself,
            at the latest after five minutes. Until then, their history and the step metrics of their definition versions are not available. If the
            address is right, nothing brings the end of these instances back.
          </p>
          <InstanceList title="the instances the engine does not know" listed={unknown} openInstance={openInstance} />
        </>
      )}
      {givenUp.count === 0 ? null : (
        <>
          <p>
            The platform no longer reads the history of {instances(givenUp.count)}, because it contradicts what is stored or cannot be read.
            Their history and the step metrics of their definition versions are not available. The instances themselves are not affected. There is no
            command to read them again. The log of the recovery Worker names the reason, for a report to the maintainers.
          </p>
          <InstanceList title="the instances that are no longer read" listed={givenUp} openInstance={openInstance} />
        </>
      )}
      {withGap.count === 0 ? null : (
        <>
          <p>
            The history of {instances(withGap.count)} lacks steps that the platform can no longer reach. Nothing brings them back. The History of
            such an instance shows which ones are missing. The instances themselves, their work and their incidents are not affected.
          </p>
          <InstanceList title="the instances that lack steps" listed={withGap} openInstance={openInstance} />
        </>
      )}
      {recovery === null ? <p>Local mode does not tell in advance which histories may come to lack steps.</p> : null}
    </section>
  );
}

type Recovery = NonNullable<PublicHistoryLosses["recovery"]>;

const withoutRecovery: Pick<Recovery, "unknown" | "givenUp"> = { unknown: { count: 0, first: [], since: null }, givenUp: { count: 0, first: [] } };

type AtRiskProps = Readonly<{ atRisk: Recovery["atRisk"]; retentionMs: number | null }>;

function AtRisk({ atRisk: { instances: count, oldestReadAt }, retentionMs }: AtRiskProps) {
  const kept = retentionMs ?? assumedRetentionMs;
  // The section that was open at the last reading may have ended right after it, and is deleted this long after its end.
  const lostFrom = oldestReadAt === null ? null : new Date(Date.parse(oldestReadAt) + kept);
  const passed = lostFrom !== null && lostFrom.getTime() <= Date.now();
  return (
    <>
      <p role="status">
        {instances(count)} {passed ? "may already lack steps" : "may soon lack steps"}. The platform last read the whole history more than {duration(kept / 2)} ago
        {oldestReadAt === null ? "" : <>, the oldest one at <time dateTime={oldestReadAt}>{moment(new Date(oldestReadAt))}</time></>}.
        {lostFrom === null ? null : <> {passed ? "Steps can be lost since" : "Steps can be lost from"} <time dateTime={lostFrom.toISOString()}>{moment(lostFrom)}</time>{passed ? "." : ", on."}</>}
        {retentionMs === null
          ? " For how long Temporal keeps older steps of a running instance is not known, so one day is assumed."
          : ` Temporal keeps older steps of a running instance for ${duration(retentionMs)}.`}
      </p>
      <p>
        Check that a recovery Worker of the platform is running and reaches Temporal and the database.
        It reads the missing steps by itself as long as Temporal still keeps them.
      </p>
      <p>An instance named among the steps the engine fails to carry out is counted here too, and goes on once the engine is repaired.</p>
    </>
  );
}

function InstanceList({ title, listed: { count, first }, openInstance }: Readonly<{
  title: string;
  listed: PublicHistoryInstances;
  openInstance: ((processInstanceId: string) => void) | undefined;
}>) {
  const more = count - first.length;
  return (
    <InlineDisclosure title={title}>
      <DataTable
        aria-label={`List of ${title}`}
        columns={columnsFor(openInstance)}
        responsiveMode={DataTableResponsiveMode.Cards}
        rowId={({ processInstanceId }) => processInstanceId}
        rows={first}
      />
      {more === 0 ? null : <p>And {count >= maximumCountedHistories ? "at least " : ""}{more.toLocaleString("en")} more.</p>}
    </InlineDisclosure>
  );
}

function columnsFor(openInstance: ((processInstanceId: string) => void) | undefined): readonly DataTableColumn<PublicHistoryInstances["first"][number]>[] {
  return [{
    id: "process", header: "Process", responsiveLabel: "Process",
    cell: ({ definition: { processId, version } }) => <><code>{processId}</code> version {version}</>,
  }, {
    id: "instance", header: "Process instance", responsiveLabel: "Process instance", cardWidth: DataTableCardWidth.Full,
    cell: ({ processInstanceId }) => openInstance === undefined
      ? <code>{processInstanceId}</code>
      : (
        <Button aria-label={`Open Process instance ${processInstanceId}`} variant={ButtonVariant.Secondary} onPress={() => { openInstance(processInstanceId); }}>
          {processInstanceId}
        </Button>
      ),
  }];
}

function instances(count: number): string {
  if (count >= maximumCountedHistories) return `${maximumCountedHistories.toLocaleString("en")} Process instances or more`;
  return count === 1 ? "1 Process instance" : `${count.toLocaleString("en")} Process instances`;
}

/** A time with its zone, since an operator compares it with the logs of servers. */
function moment(at: Date): string {
  return at.toLocaleString(undefined, { day: "numeric", month: "long", year: "numeric", hour: "2-digit", minute: "2-digit", timeZoneName: "short" });
}

/** In days and hours, as "3 days and 12 hours". */
function duration(milliseconds: number): string {
  const hours = Math.max(1, Math.round(milliseconds / 3_600_000));
  const parts = [[Math.floor(hours / 24), "day"], [hours % 24, "hour"]] as const;
  return parts.filter(([count]) => count > 0).map(([count, unit]) => `${count} ${unit}${count === 1 ? "" : "s"}`).reduce((days, rest) => `${days} and ${rest}`);
}
