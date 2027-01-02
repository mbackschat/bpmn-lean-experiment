import { useEffect, useState } from "react";
import { Link } from "@tanstack/react-router";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import type { DefinitionApiClient } from "./definitions-api.ts";
import type { FlowNodeMetricsApi } from "./flow-node-metrics-api.ts";
import { FlowNodeMetricsPanel } from "./flow-node-metrics-panel.tsx";
import { useKeptReading } from "./kept-reading.ts";
import type { OperationsSearch, WorkspaceNavigation } from "./navigation/route-search.ts";
import { UnnamedEntries } from "./unnamed-entries.tsx";
import { NotReadAgain, OldReading } from "./unread-instances.tsx";
import styles from "./process-metrics-workspace.module.css";

type Props = Readonly<{
  definitionApi: Pick<DefinitionApiClient, "listDefinitions" | "listVersions" | "getPresentation">;
  metricsApi: FlowNodeMetricsApi;
  navigation?: WorkspaceNavigation<OperationsSearch>;
}>;

export function ProcessMetricsWorkspace({ definitionApi, metricsApi, navigation }: Props) {
  const [localSelection, setLocalSelection] = useState<OperationsSearch>({});
  const selection = navigation?.search ?? localSelection;
  const definitions = useKeptReading(["process-metrics", "definitions"], () => definitionApi.listDefinitions());
  const choices = definitions.shown?.definitions ?? [];
  const process = selection.process ?? choices[0]?.processId;
  const knownProcess = choices.some((entry) => entry.processId === process);
  const versions = useKeptReading(["process-metrics", "versions", process], () => definitionApi.listVersions(process!), process !== undefined && knownProcess);
  const versionChoices = versions.shown?.versions.filter((entry) => entry.processId === process) ?? [];
  const version = selection.version ?? versionChoices.at(-1)?.version;
  const selected = versionChoices.find((entry) => entry.version === version);

  // Only the selected Metrics tab may complete its own route; a stale one that reappears while another tab is being
  // opened would otherwise write `tab: "metrics"` over that navigation (a guided start's opened instance, 2026-11-14).
  useEffect(() => {
    if (selected === undefined || navigation === undefined || selection.tab !== "metrics") return;
    if (selection.process !== selected.processId || selection.version !== selected.version) {
      navigation.navigate({ ...selection, tab: "metrics", process: selected.processId, version: selected.version }, true);
    }
  }, [selected, navigation, selection]);

  function select(next: OperationsSearch) {
    if (navigation === undefined) setLocalSelection(next);
    else navigation.navigate(next);
  }

  if (definitions.shown === null && definitions.failure === null) return <p role="status">Loading processes…</p>;
  if (definitions.shown === null) return <div className={styles.workspace}>
    <p role="alert">The process list could not be loaded.</p>
    <Button everyPress variant={ButtonVariant.Secondary} onPress={() => { definitions.readNow(); }}>Retry process list</Button>
  </div>;
  if (choices.length === 0) return <div className={styles.workspace}>
    <UnnamedEntries count={definitions.shown.unnamed} one="process" many="processes" />
    <p>No process definitions are available yet. Prepare or add a process in Definitions first.</p>
    <Link className={styles.link} to="/definitions" search={{}}>Open Definitions</Link>
  </div>;

  return <div className={styles.workspace}>
    <section data-only-shows className={styles.selection} aria-label="Process metrics selection">
      <label>Process
        <select value={knownProcess ? process : ""} onChange={(event) => {
          const { version: _version, ...search } = selection;
          select({ ...search, tab: "metrics", process: event.currentTarget.value });
        }}>
          {knownProcess ? null : <option value="" disabled>Choose an available process</option>}
          {choices.map((entry) => <option key={entry.processId} value={entry.processId}>{entry.processId}</option>)}
        </select>
      </label>
      <label>Version
        <select disabled={!knownProcess || versions.shown === null} value={selected?.version ?? ""}
          onChange={(event) => { select({ ...selection, tab: "metrics", process: process!, version: Number(event.currentTarget.value) }); }}>
          {selected === undefined ? <option value="" disabled>Choose a retained version</option> : null}
          {versionChoices.map((entry) => <option key={entry.version} value={entry.version}>Version {entry.version}</option>)}
        </select>
      </label>
      {selected === undefined ? null : <Link className={styles.link} to="/definitions" search={{ process: selected.processId, version: selected.version, tab: "diagram" }}>View definition</Link>}
    </section>
    <UnnamedEntries count={definitions.shown.unnamed} one="process" many="processes" />
    <UnnamedEntries count={versions.shown?.unnamed} one="version of this process" many="versions of this process" />
    <OldReading sinceMs={definitions.oldSinceMs ?? versions.oldSinceMs} what="The list of processes and versions" />
    <NotReadAgain sinceMs={definitions.notReadSinceMs ?? versions.notReadSinceMs} what="The list of processes and versions" />
    {!knownProcess ? <p role="alert">This process is unavailable. Choose an available process above.</p>
      : versions.shown === null && versions.failure === null ? <p role="status">Loading process versions…</p>
      : versions.shown === null ? <div className={styles.workspace}>
        <p role="alert">The process versions could not be loaded.</p>
        <Button everyPress variant={ButtonVariant.Secondary} onPress={() => { versions.readNow(); }}>Retry process versions</Button>
      </div>
      : selected === undefined ? <p role="alert">This version is unavailable. Choose a retained version above.</p>
      : <FlowNodeMetricsPanel active definition={selected} definitionApi={definitionApi} metricsApi={metricsApi} />}
  </div>;
}
