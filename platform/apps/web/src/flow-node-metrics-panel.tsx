import {
  useCallback,
  useEffect,
  useId,
  useMemo,
  useRef,
  useState,
} from "react";

import type { DeployedDefinitionVersion, FlowNodeMetricsSnapshot } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";

import { useOldAge } from "./answer-age.ts";
import type { Aging } from "./answer-age.ts";
import { DefinitionDiagram } from "./definition-diagram.tsx";
import type { DefinitionApiClient } from "./definitions-api.ts";
import type { FlowNodeMetricsApi } from "./flow-node-metrics-api.ts";
import { sameExactDefinition } from "./exact-definition.ts";
import { useFlowNodeMetrics, whyNoMetrics } from "./flow-node-metrics-load.ts";
import {
  FlowNodeMetricMode,
  missingStepsText,
  projectFlowNodeMetrics,
  stoppedInstanceTexts,
} from "./flow-node-metrics-projection.ts";
import { RefreshNote } from "./refresh-note.tsx";
import { NoNewerAnswer, OldPart } from "./partial-lists.tsx";
import { NotReadAgain, OldReading, Since } from "./unread-instances.tsx";
import styles from "./flow-node-metrics-panel.module.css";

export type FlowNodeMetricsPanelProps = Readonly<{
  active: boolean;
  definition: DeployedDefinitionVersion;
  definitionApi: Pick<DefinitionApiClient, "getPresentation">;
  metricsApi: FlowNodeMetricsApi;
}>;

export function FlowNodeMetricsPanel({
  active,
  definition,
  definitionApi,
  metricsApi,
}: FlowNodeMetricsPanelProps) {
  const { shown, failure, isRefused, isRefreshing, oldSinceMs, notReadSinceMs, readNow } = useFlowNodeMetrics(metricsApi, definition, active);
  const heading = useRef<HTMLHeadingElement>(null);
  const unavailableAlert = useRef<HTMLParagraphElement>(null);
  const [mode, setMode] = useState<FlowNodeMetricMode>(FlowNodeMetricMode.Frequency);
  // They stand with their version, because another one has a diagram of its own, which tells later what it lacks.
  const [missing, setMissing] = useState<Readonly<{ of: DeployedDefinitionVersion; elementIds: readonly string[] }> | null>(null);
  const missingElementIds = missing !== null && sameExactDefinition(missing.of, definition) ? missing.elementIds : [];
  const why = whyNoMetrics({ failure, isRefused });
  const loadState = shown !== null ? "available" : failure === null ? "loading" : "unavailable";
  const projection = useMemo(() => shown === null ? null : projectFlowNodeMetrics(shown, mode), [shown, mode]);
  const missingSteps = useId();
  const refusal = useId();
  const missingStepsNotice = shown === null ? null : missingStepsText(shown);

  useEffect(() => {
    if (!active) return;
    const target = loadState === "unavailable" ? unavailableAlert.current : heading.current;
    if (target === null) return;
    const frame = requestAnimationFrame(() => { target.focus(); });
    return () => { cancelAnimationFrame(frame); };
  }, [active, loadState]);

  const reportMissingElements = useCallback((elementIds: readonly string[]) => {
    setMissing({ of: definition, elementIds });
  }, [definition]);

  if (!active) return null;

  function selectMode(nextMode: FlowNodeMetricMode): void {
    setMissing(null);
    setMode(nextMode);
  }

  return (
    <section
      className={styles.panel}
      aria-label={`Process metrics for ${definition.processId}, version ${definition.version}`}
      data-ui="flow-node-metrics-detail"
      data-load-state={loadState}
    >
      <header className={styles.heading}>
        <div>
          <p className={styles.eyebrow}>Definition version insight</p>
          <h2 ref={heading} tabIndex={-1}>Process metrics</h2>
          <p>How often each step ran and how long completed steps took. Instances that another Process called are not counted here.</p>
        </div>
        <span>Version {definition.version}</span>
      </header>

      {isRefreshing ? <RefreshNote>Loading later metrics…</RefreshNote> : null}
      {shown === null ? null
        // The button goes with the answer, and the focus is not to go with it.
        : <OldMetricsNote metrics={shown} oldSinceMs={oldSinceMs} notReadSinceMs={notReadSinceMs} onReadAgain={() => { heading.current?.focus(); readNow(); }} />}

      {loadState === "loading" ? (
        <p className={styles.loading} role="status">Loading process metrics…</p>
      ) : null}

      {loadState === "unavailable" ? (
        <div className={styles.unavailable}>
          <p ref={unavailableAlert} tabIndex={-1} role="alert" {...(why === null ? {} : { "aria-describedby": refusal })}>
            Process metrics are unavailable.
          </p>
          {why === null ? null : <p id={refusal}>{why}</p>}
          <Button everyPress variant={ButtonVariant.Secondary} onPress={readNow}>Retry</Button>
        </div>
      ) : null}

      {shown !== null && projection !== null ? (
        <>
          <div className={styles.summary}>
            <p>
              <strong>All retained evidence</strong>
              <span>{shown.population.processInstances} Process instance{shown.population.processInstances === 1 ? "" : "s"}</span>
              {stoppedInstanceTexts(shown).map((text) => <span key={text}>{text}</span>)}
            </p>
            <div className={styles.modes} role="group" aria-label="Process metric mode">
              <Button everyPress
                className={styles.modeButton!}
                variant={ButtonVariant.Secondary}
                aria-pressed={mode === FlowNodeMetricMode.Frequency}
                onPress={() => { selectMode(FlowNodeMetricMode.Frequency); }}
              >
                Frequency
              </Button>
              <Button everyPress
                className={styles.modeButton!}
                variant={ButtonVariant.Secondary}
                aria-pressed={mode === FlowNodeMetricMode.Duration}
                onPress={() => { selectMode(FlowNodeMetricMode.Duration); }}
              >
                Duration
              </Button>
            </div>
          </div>

          {missingStepsNotice === null ? null : (
            <div id={missingSteps} className={styles.missing} role="status">{missingStepsNotice}</div>
          )}

          <DefinitionDiagram
            api={definitionApi}
            definition={definition}
            metricBadges={projection.badges}
            onMissingMetricElementIds={reportMissingElements}
          />

          {missingElementIds.length === 0 ? null : (
            <div className={styles.missing} role="status">
              <strong>Metrics not present in this diagram</strong>
              <ul>
                {missingElementIds.map((elementId) => <li key={elementId}><code>{elementId}</code></li>)}
              </ul>
            </div>
          )}

          <div className={styles.tableOwner} data-ui="flow-node-metrics-table-owner">
            <table
              aria-label="Process metric values"
              {...(missingStepsNotice === null ? {} : { "aria-describedby": missingSteps })}
            >
              <thead>
                <tr>
                  <th scope="col" rowSpan={2}>Element ID</th>
                  <th scope="col" rowSpan={2}>Frequency</th>
                  <th scope="col" rowSpan={2}>Running</th>
                  <th scope="col" rowSpan={2}>Completed</th>
                  <th scope="col" rowSpan={2}>Cancelled</th>
                  <th scope="col" rowSpan={2}>Stopped</th>
                  <th scope="colgroup" colSpan={4}>Completed duration (ms)</th>
                </tr>
                <tr>
                  <th scope="col">Samples</th>
                  <th scope="col">Minimum</th>
                  <th scope="col">Maximum</th>
                  <th scope="col">Average</th>
                </tr>
              </thead>
              <tbody>
                {projection.rows.map((metric) => (
                  <tr key={metric.elementId}>
                    <th scope="row"><code>{metric.elementId}</code></th>
                    <td>{metric.frequency}</td>
                    <td>{metric.running}</td>
                    <td>{metric.completed}</td>
                    <td>{metric.cancelled}</td>
                    <td>{metric.stopped}</td>
                    {metric.completedDuration === null ? (
                      <td className={styles.noSamples} colSpan={4}>No completed samples</td>
                    ) : (
                      <>
                        <td>{metric.completedDuration.sampleCount}</td>
                        <td>{metric.completedDuration.minimumMs}</td>
                        <td>{metric.completedDuration.maximumMs}</td>
                        <td>{metric.completedDuration.averageMs}</td>
                      </>
                    )}
                  </tr>
                ))}
              </tbody>
            </table>
          </div>
        </>
      ) : null}
    </section>
  );
}

/**
 * Says that metrics are old. They add up many instances, so where the server tells it, the line says how many of them are old: a single one
 * that cannot be read for days is not to have the whole sum taken for as old. `oldSinceMs` and `notReadSinceMs` are when the answer came, which
 * is not as of when its numbers are, so they are told of numbers alone that were fresh then or have no age.
 */
export function OldMetricsNote({ metrics: { age, aged }, oldSinceMs = null, notReadSinceMs = null, onReadAgain }: Readonly<{
  metrics: Aging<Pick<FlowNodeMetricsSnapshot, "aged">>; oldSinceMs?: number | null; notReadSinceMs?: number | null; onReadAgain: () => void;
}>) {
  const old = useOldAge(age);
  const unanswered = notReadSinceMs === null ? null : <NoNewerAnswer sinceMs={notReadSinceMs} what="numbers" />;
  if (old === null) {
    return <><OldReading sinceMs={oldSinceMs} what="This set of metrics" /><NotReadAgain sinceMs={notReadSinceMs} what="This set of metrics" /></>;
  }
  if (aged === undefined) {
    return <OldPart old={old} what="These metrics are" nothingNewer={unanswered} onReadAgain={onReadAgain}>Process instances may have gone on since.</OldPart>;
  }
  const { processInstances, ofProcessInstances, nothingReadSinceEpochMs } = aged;
  const isOne = processInstances === 1;
  return (
    <OldPart
      old={old}
      what={`${processInstances} of ${ofProcessInstances} open Process instances ${isOne ? "counts here as it was read last," : "count here as they were read last, the oldest"}`}
      nothingNewer={unanswered ?? (nothingReadSinceEpochMs === null ? null : <>Nothing has been read from the engine since <Since epochMs={nothingReadSinceEpochMs} />.</>)}
      onReadAgain={onReadAgain}
    >{isOne ? "It" : "They"} may have gone on since.</OldPart>
  );
}
