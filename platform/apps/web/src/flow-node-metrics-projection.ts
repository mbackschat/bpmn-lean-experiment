import { ProcessStop } from "@bpmn-lean/platform-contracts";
import type {
  FlowNodeMetric,
  FlowNodeMetricsSnapshot,
} from "@bpmn-lean/platform-contracts";

import type { FlowNodeMetricBadge } from "./flow-node-metric-overlay.ts";
import { processStopLabels } from "./process-stop-label.ts";

export const FlowNodeMetricMode = {
  Frequency: "frequency",
  Duration: "duration",
} as const;

export type FlowNodeMetricMode =
  typeof FlowNodeMetricMode[keyof typeof FlowNodeMetricMode];

export type FlowNodeMetricsProjection = Readonly<{
  badges: readonly FlowNodeMetricBadge[];
  rows: readonly FlowNodeMetric[];
}>;

/** Derives every diagram and table value from the same exact decoded snapshot. */
export function projectFlowNodeMetrics(
  snapshot: FlowNodeMetricsSnapshot,
  mode: FlowNodeMetricMode,
): FlowNodeMetricsProjection {
  const badges: FlowNodeMetricBadge[] = [];
  for (const metric of snapshot.flowNodes) {
    switch (mode) {
      case FlowNodeMetricMode.Frequency:
        badges.push({ elementId: metric.elementId, text: String(metric.frequency) });
        break;
      case FlowNodeMetricMode.Duration:
        if (metric.completedDuration !== null) {
          badges.push({
            elementId: metric.elementId,
            text: `${metric.completedDuration.averageMs}ms`,
          });
        }
        break;
    }
  }
  return { badges, rows: snapshot.flowNodes };
}

/** One text for each reason that stopped at least one of the counted instances. */
export function stoppedInstanceTexts({ population: { stopped } }: FlowNodeMetricsSnapshot): readonly string[] {
  return Object.values(ProcessStop)
    .filter((reason) => stopped[reason] > 0)
    .map((reason) => `${processStopLabels[reason]}: ${stopped[reason]}`);
}

/** That every step number leaves instances out or may be wrong, `null` while none does. */
export function missingStepsText(snapshot: FlowNodeMetricsSnapshot): string | null {
  const { lostRecords } = snapshot.population;
  const leftOut = leftOutText(snapshot);
  if (lostRecords === undefined) return leftOut;
  const lost = `The platform lost its records of ${lostRecords} Process instance${lostRecords === 1 ? "" : "s"} of any version. The numbers may leave them out, or count them twice where they are recorded again.`;
  return leftOut === null ? lost : `${leftOut} ${lost}`;
}

function leftOutText({ population: { processInstances, withoutSteps, notYetCounted, withGap, released } }: FlowNodeMetricsSnapshot): string | null {
  if (notYetCounted > 0 && notYetCounted === processInstances) {
    return `No steps have been read yet: ${processInstances === 1 ? "the only Process instance is" : `all ${processInstances} Process instances are`} new.`;
  }
  if (withGap > 0 && withGap === processInstances) {
    return `There are no numbers: the platform could not count the steps of ${processInstances === 1 ? "the only Process instance" : `any of the ${processInstances} Process instances`} in full.`;
  }
  const instances = (count: number, which: string) => `${count} ${which} Process instance${count === 1 ? "" : "s"}`;
  const stopped = withoutSteps === 0 ? null : `${instances(withoutSteps, "stopped")}, whose steps could not be read in full before the end`;
  const unread = notYetCounted === 0 ? null : `${notYetCounted} Process instance${notYetCounted === 1 ? "" : "s"}, whose steps the platform cannot count at the moment`;
  const unknown = released === 0 ? "" : ` (${released} of them ${released === 1 ? "was" : "were"} unknown to Temporal and released by an operator)`;
  const gap = withGap === 0 ? null : `${withGap} Process instance${withGap === 1 ? "" : "s"}, whose steps the platform could not count in full${unknown}`;
  const left = [stopped, gap, unread].filter((text) => text !== null);
  if (left.length === 0) return null;
  const last = left.pop()!;
  const all = left.length === 0 ? last : `${left.reduce((before, next) => `${before}, ${next}`)}, and ${last}`;
  // What becomes of these, which stand last, is told of no other kind: the others stay out for good.
  const passes = unread === null ? "" : ` ${left.length === 0 ? "This" : "The last"} usually passes by itself while the engine answers. If one ${left.length === 0 ? "" : "of those "}stays left out, the Incidents page or the platform's log names it.`;
  return `${withoutSteps + notYetCounted + withGap === processInstances ? "There are no numbers: the platform" : "Every number below is incomplete: it"} leaves out ${all}.${passes}`;
}
