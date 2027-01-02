import { useCallback, useMemo, useState } from "react";

import type {
  PublicCommittedExecution,
  DeployedDefinitionVersion,
  StateOpenWait,
} from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";

import { CalledDiagram } from "./called-diagram.tsx";
import { DefinitionDiagram } from "./definition-diagram.tsx";
import type { WaitNotes } from "./instance-waits.tsx";
import type { DefinitionApiClient } from "./definitions-api.ts";
import { BpmnDiagramMarkerKind } from "./bpmn-viewer-contract.ts";
import {
  calledPositions,
  displayOccurrence,
  openWaitKey,
} from "./process-instance-position-identity.ts";
import styles from "./process-instance-execution-diagram.module.css";

export type ProcessInstanceExecutionDiagramProps = Readonly<{
  api: Pick<DefinitionApiClient, "getCalledDefinition" | "getPresentation">;
  current: PublicCommittedExecution;
  definition: DeployedDefinitionVersion;
  /** When an open wait is due and why it waits. */
  waitNotes?: WaitNotes;
}>;

/** The open waits of the committed state over the matching deployed definition presentation. */
export function ProcessInstanceExecutionDiagram({
  api,
  current,
  definition,
  waitNotes,
}: ProcessInstanceExecutionDiagramProps) {
  const elementIds = useMemo(() => positionElementIds(current), [current]);
  const [missing, setMissing] = useState<readonly string[]>([]);
  const publishMissing = useCallback((ids: readonly string[]) => {
    setMissing(ids);
  }, []);
  return (
    <section className={styles.panel} data-ui="execution-diagram" aria-labelledby="execution-diagram-heading">
      <div>
        <p className={styles.eyebrow}>Current committed position</p>
        <h3 id="execution-diagram-heading">Diagram</h3>
        <p>Highlights mark every open wait of this Process instance on the presentation whose source digest matches this confirmed definition. Waits in a process of another file are listed below with the diagram of that file, never drawn on this one.</p>
        {current.released === true ? <p>The platform follows this Process instance no more: its open waits are those last read.</p>
          : current.stopped === undefined ? null : <p>This Process instance goes on no more: its open waits are those of its last state.</p>}
      </div>
      <div className={styles.guide} aria-label="Diagram position guide">
        <span><span className={styles.waitKey} aria-hidden="true" />Open wait</span>
      </div>
      <DefinitionDiagram
        api={api}
        definition={definition}
        highlight={{
          elementIds,
          markerKind: BpmnDiagramMarkerKind.Current,
        }}
        onMissingElementIds={publishMissing}
      />
      <PositionList current={current} notes={waitNotes} />
      {waitNotes?.rest}
      <MissingElements elementIds={missing} />
      <CalledPositions api={api} current={current} definition={definition} />
    </section>
  );
}

function MissingElements({ elementIds }: Readonly<{ elementIds: readonly string[] }>) {
  return elementIds.length === 0 ? null : (
    <div className={styles.missing} role="status">
      <strong>Open waits outside this diagram</strong>
      <p>These open-wait elements have no rendered shape in this presentation and were not guessed onto it.</p>
      <ul>{elementIds.map((elementId) => <li key={elementId}><code>{elementId}</code></li>)}</ul>
    </div>
  );
}

/** The called processes of other files with an open wait, of which one shows its diagram. Instances of one version share it. */
function CalledPositions({ api, current, definition }: ProcessInstanceExecutionDiagramProps) {
  const processes = useMemo(() => calledPositions(current.state.openWaits), [current]);
  const [shownKey, setShownKey] = useState<string | null>(null);
  const [missing, setMissing] = useState<readonly string[]>([]);
  const shown = processes.find(({ key }) => key === shownKey);
  if (processes.length === 0) return null;
  return (
    <>
      <div className={styles.guide} role="group" aria-label="Diagrams of called processes">
        {processes.map(({ key, called }) => (
          <Button everyPress key={key} variant={ButtonVariant.Secondary} onPress={() => { setMissing([]); setShownKey(key === shownKey ? null : key); }}>
            {key === shownKey ? "Hide" : "Show"} the diagram of {called.processId}, version {called.version}
          </Button>
        ))}
      </div>
      {shown === undefined ? null : (
        <>
          <CalledDiagram
            api={api}
            hosting={definition}
            called={shown.called}
            highlight={{ elementIds: shown.elementIds, markerKind: BpmnDiagramMarkerKind.Current }}
            onMissingElementIds={setMissing}
          />
          <MissingElements elementIds={missing} />
        </>
      )}
    </>
  );
}

function PositionList({ current, notes }: Readonly<{ current: PublicCommittedExecution; notes: WaitNotes | undefined }>) {
  const waits = current.state.openWaits;
  return (
    <div className={styles.positions}>
      <div>
        <h4>Open waits</h4>
        <OpenWaitList waits={waits.filter(isRootInstanceWait)} notes={notes} />
      </div>
      <div>
        <h4>Open waits in called instances</h4>
        <OpenWaitList waits={waits.filter((wait) => !isRootInstanceWait(wait))} notes={notes} />
      </div>
    </div>
  );
}

function OpenWaitList({ waits, notes }: Readonly<{ waits: readonly StateOpenWait[]; notes: WaitNotes | undefined }>) {
  return waits.length === 0 ? <p>None.</p> : (
    <ul>{waits.map((wait) => (
      <li key={openWaitKey(wait)}>
        <code>{wait.id.elementId}</code>{wait.definition === null ? null : <> in the called Process <code>{wait.definition.key}</code>{typeof wait.definition["version"] === "number" ? <>, version {wait.definition["version"]}</> : null}</>}, kind <code>{wait.detail.kind}</code>, occurrence <code>{displayOccurrence(wait.id)}</code>{notes?.of(wait)}
      </li>
    ))}</ul>
  );
}

/** A wait runs in a called instance exactly when the engine names the called definition it runs in. */
function isRootInstanceWait(wait: StateOpenWait): boolean {
  return wait.definition === null;
}

/** The waits in the hosting instance's own file: in a called process of that file too, as no two elements of a file have the same ID. */
function positionElementIds(current: PublicCommittedExecution): readonly string[] {
  return [...new Set(current.state.openWaits.filter(({ definition }) => definition === null || (definition["version"] === null && definition["sourceSha256"] === null)).map(({ id }) => id.elementId))];
}
