import { useCallback } from "react";

import { assumedRetentionMs, maximumCountedHistories } from "@bpmn-lean/platform-contracts";
import type { PublicActionHistoryCheck, PublicHistoryInstances, PublicHistoryLosses } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant, DataTable, DataTableCardWidth, DataTableResponsiveMode, InlineDisclosure } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";

import { useHasPassed } from "./answer-age.ts";
import styles from "./history-losses.module.css";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { momentText } from "./moment-text.ts";
import { usePagePart } from "./page-part.ts";
import type { PartView } from "./page-part.ts";
import { UnnamedEntries } from "./unnamed-entries.tsx";

const heading = "Incomplete histories";

export type HistoryLossesView = PartView<PublicHistoryLosses>;

/** Whether the view tells of steps that are lost unless somebody acts in time. */
export function mayLoseSteps(view: HistoryLossesView): boolean {
  return view !== null && view !== "unknown" && view.recovery !== null && view.recovery.atRisk.instances > 0;
}

/** Reads the losses beside the incidents: neither reading waits for the other or fails with it. */
export function useHistoryLosses(api: Pick<IncidentOperationsApi, "readHistoryLosses">) {
  return usePagePart(useCallback(async () => await api.readHistoryLosses(), [api]));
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
  const { givenUp, actionHistory } = recovery ?? withoutRecovery;
  const isHistoryDamaged = actionHistory.isLate || (actionHistory.checkedAt !== null && (!actionHistory.isCompared || actionHistory.damaged + actionHistory.missing + actionHistory.indexLosses.length + actionHistory.uncountedTables.length > 0));
  if (!mayLoseSteps(view) && givenUp.count + withGap.count === 0 && !isHistoryDamaged) return null;
  return (
    <section className={styles.losses} data-ui="history-losses" aria-label={heading}>
      <h3>{heading}</h3>
      {recovery === null || recovery.atRisk.instances === 0 ? null : <AtRisk atRisk={recovery.atRisk} retentionMs={retentionMs} />}
      {givenUp.count === 0 ? null : (
        <>
          <p>
            The platform no longer reads the whole history of {instances(givenUp.count)}, because it contradicts what is stored or cannot be read.
            Their history and the step metrics of their definition versions may not be available. The instances themselves are not affected. There is no
            command to read them again. The log of the recovery Worker names the reason, for a report to the maintainers.
          </p>
          <InstanceList title="the instances that are no longer read whole" listed={givenUp} openInstance={openInstance} />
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
      {isHistoryDamaged ? <ActionHistory check={actionHistory} /> : null}
      {recovery === null ? <p>Local mode does not tell in advance which histories may come to lack steps.</p> : null}
    </section>
  );
}

type Recovery = NonNullable<PublicHistoryLosses["recovery"]>;

const withoutRecovery: Pick<Recovery, "givenUp" | "actionHistory"> = { givenUp: { count: 0, first: [] }, actionHistory: { checkedAt: null, isLate: false } };

/** What the daily check of who did what found, and that it is late. */
function ActionHistory({ check }: Readonly<{ check: PublicActionHistoryCheck }>) {
  if (check.checkedAt === null) {
    return (
      <p role="status">
        A check of the action history began more than two days ago, and none has ended yet, which should happen every day. Check that a recovery Worker of
        the platform is running and reaches the database.
      </p>
    );
  }
  const { checkedAt, isLate, isCompared, entries, damaged, missing, unmarked, indexLosses, uncountedTables } = check;
  const at = <time dateTime={checkedAt}>{momentText(new Date(checkedAt))}</time>;
  return (
    <>
      {isLate ? (
        <p role="status">
          The action history was last checked at {at}, which should happen every day. Check that a recovery Worker of the platform is running and reaches
          the database.
        </p>
      ) : null}
      {isCompared ? null : (
        <p role="status">
          The last check of the action history, at {at}, could not compare the two records that the platform keeps of each action: how far one of them
          goes is lost or cannot be read. The history shows what it still can and says so on top. Every action goes on.
        </p>
      )}
      {isCompared && damaged + missing > 0 ? (
        <p role="status">
          The last check of the action history, at {at}, found {foundText(damaged, missing)} among {entries.toLocaleString("en")}. The history marks them
          in their place and shows all others.
          {unmarked === 0 ? "" : ` It marks and counts ${unmarked.toLocaleString("en")} of them only where a page reaches them, because there are more than 1,000.`} Every
          action goes on.
        </p>
      ) : null}
      {indexLosses.length === 0 ? null : (
        <p role="status">
          The last check of the action history, at {at}, counted the entries through each index. {indexLosses.map(({ index, entries }, position) => (
            <span key={index}>
              {position === 0 ? null : " "}<code>{index}</code> {entries === null ? "cannot be used or read." : <>lacks {entries.toLocaleString("en")} {entries === 1 ? "entry" : "entries"}.</>}
            </span>
          ))} A history that shows a selection, as of one person or one instance, can lack entries without a mark. No entry is lost by that. Build the
          indexes anew while all servers and recovery Workers stand still: {[...new Set(indexLosses.map(({ table }) => table))].map((table, position) => (
            <span key={table}>{position === 0 ? null : " "}<code>REINDEX TABLE {table};</code></span>
          ))}
        </p>
      )}
      {uncountedTables.length === 0 ? null : (
        <p role="status">
          The last check of the action history, at {at}, could not count the entries through each index of {uncountedTables.map((table, position) => (
            <span key={table}>{position === 0 ? null : " and "}<code>{table}</code></span>
          ))}, because the database cannot read an entry there. Until a check after the repair has counted them, nobody knows whether an index lacks entries,
          which a history of one person or one instance would then lack without a mark.
        </p>
      )}
      {isCompared && damaged + missing + indexLosses.length + uncountedTables.length === 0 ? null : (
        <p>That does not pass by itself. Have the disk of the database checked, and keep the backups from before the damage.</p>
      )}
    </>
  );
}

/** As "2 damaged entries and 1 missing". */
function foundText(damaged: number, missing: number): string {
  const entry = (count: number) => count === 1 ? "entry" : "entries";
  const [ofDamaged, ofMissing] = [damaged, missing].map((count) => count.toLocaleString("en"));
  if (damaged === 0) return `${ofMissing} missing ${entry(missing)}`;
  return `${ofDamaged} damaged ${entry(damaged)}${missing === 0 ? "" : ` and ${ofMissing} missing`}`;
}

type AtRiskProps = Readonly<{ atRisk: Recovery["atRisk"]; retentionMs: number | null }>;

function AtRisk({ atRisk: { instances: count, oldestReadAt }, retentionMs }: AtRiskProps) {
  const kept = retentionMs ?? assumedRetentionMs;
  // The section that was open at the last reading may have ended right after it, and is deleted this long after its end.
  const lostFrom = oldestReadAt === null ? null : new Date(Date.parse(oldestReadAt) + kept);
  const passed = useHasPassed(lostFrom?.getTime());
  return (
    <>
      <p role="status">
        {instances(count)} {passed ? "may already lack steps" : "may soon lack steps"}. The platform last read the whole history more than {duration(kept / 2)} ago
        {oldestReadAt === null ? "" : <>, the oldest one at <time dateTime={oldestReadAt}>{momentText(new Date(oldestReadAt))}</time></>}.
        {lostFrom === null ? null : <> {passed ? "Steps can be lost since" : "Steps can be lost from"} <time dateTime={lostFrom.toISOString()}>{momentText(lostFrom)}</time>{passed ? "." : ", on."}</>}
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

/** The named ones of `listed`, which open their pages, how many more there are, and that some are missing where their record cannot be read. */
export function InstanceList({ title, listed: { count, first, unnamed = 0 }, openInstance }: Readonly<{
  title: string;
  listed: PublicHistoryInstances;
  openInstance: ((processInstanceId: string) => void) | undefined;
}>) {
  const more = count - first.length - unnamed;
  return (
    <>
      {first.length + more === 0 ? null : (
        <InlineDisclosure title={title}>
          {first.length === 0 ? null : (
            <DataTable
              aria-label={`List of ${title}`}
              columns={columnsFor(openInstance)}
              responsiveMode={DataTableResponsiveMode.Cards}
              rowId={({ processInstanceId }) => processInstanceId}
              rows={first}
            />
          )}
          {more === 0 ? null : <p>And {count >= maximumCountedHistories ? "at least " : ""}{more.toLocaleString("en")} more.</p>}
        </InlineDisclosure>
      )}
      <UnnamedEntries count={unnamed === 0 ? undefined : unnamed} one="Process instance" many="Process instances" />
    </>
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
        <Button everyPress aria-label={`Open Process instance ${processInstanceId}`} variant={ButtonVariant.Secondary} onPress={() => { openInstance(processInstanceId); }}>
          {processInstanceId}
        </Button>
      ),
  }];
}

function instances(count: number): string {
  if (count >= maximumCountedHistories) return `${maximumCountedHistories.toLocaleString("en")} Process instances or more`;
  return count === 1 ? "1 Process instance" : `${count.toLocaleString("en")} Process instances`;
}

/** In days and hours, as "3 days and 12 hours". */
function duration(milliseconds: number): string {
  const hours = Math.max(1, Math.round(milliseconds / 3_600_000));
  const parts = [[Math.floor(hours / 24), "day"], [hours % 24, "hour"]] as const;
  return parts.filter(([count]) => count > 0).map(([count, unit]) => `${count} ${unit}${count === 1 ? "" : "s"}`).reduce((days, rest) => `${days} and ${rest}`);
}
