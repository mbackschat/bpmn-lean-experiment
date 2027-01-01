import { decodeFlowNodeMetricsResult, FlowNodeMetricsResultKind, ProcessStop } from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion, FlowNodeMetric, FlowNodeMetricsResult, PublicAgedReadings } from "@bpmn-lean/platform-contracts";

import type { StepContribution, StepCounts } from "./step-contribution.js";

/** The sums over the final instances of one definition version. */
export type StepTotals = Readonly<{
  instances: number;
  stopped: Readonly<Record<ProcessStop, number>>;
  withoutSteps: number;
  withGap: number;
  released: number;
  steps: readonly StepCounts[];
}>;

export const noStepTotals: StepTotals = {
  instances: 0,
  stopped: { [ProcessStop.StoppedByEngine]: 0, [ProcessStop.EndedOutsideEngine]: 0, [ProcessStop.StoppedUnknown]: 0 },
  withoutSteps: 0,
  withGap: 0,
  released: 0,
  steps: [],
};

type MutableMetric = {
  running: bigint;
  completed: bigint;
  cancelled: bigint;
  stopped: bigint;
};

/** Adds instances one by one to the totals of their version and publishes the sum. */
export class FlowNodeMetricsTally {
  readonly #metrics = new Map<string, MutableMetric>();
  readonly #stopped: Record<ProcessStop, number>;
  #instances: number;
  #withoutSteps: number;
  #withGap: number;
  #released: number;
  #notYetCounted = 0;

  constructor(totals: StepTotals = noStepTotals) {
    this.#instances = totals.instances;
    this.#stopped = { ...totals.stopped };
    this.#withoutSteps = totals.withoutSteps;
    this.#withGap = totals.withGap;
    this.#released = totals.released;
    // Every occurrence of a final instance has ended, except where the instance stopped without an end.
    this.#addSteps(totals.steps, "stopped");
  }

  add({ stopped, steps, gap, released }: Pick<StepContribution, "stopped" | "steps" | "gap" | "released">): void {
    this.#instances += 1;
    if (stopped !== null) this.#stopped[stopped] += 1;
    if (released === true) this.#released += 1;
    if (gap === true) this.#withGap += 1;
    else if (steps === null) this.#withoutSteps += 1;
    else this.#addSteps(steps, stopped === null ? "running" : "stopped");
  }

  /** Adds an instance whose steps are not known in full or cannot be dated: it is one of the population and adds nothing else. */
  addUnread(): void {
    this.#instances += 1;
    this.#notYetCounted += 1;
  }

  /** The sum, which can be wrong by `lostRecords` instances and counts some as they were too long ago where it is `aged`. */
  result(definition: DeployedDefinitionVersion, { lostRecords = 0, aged = null }: Readonly<{ lostRecords?: number; aged?: PublicAgedReadings | null }> = {}): Extract<FlowNodeMetricsResult, { kind: typeof FlowNodeMetricsResultKind.Available }> {
    const result = decodeFlowNodeMetricsResult({
      kind: FlowNodeMetricsResultKind.Available,
      snapshot: {
        definition: structuredClone(definition),
        population: {
          processInstances: this.#instances,
          label: "allRetainedEvidence",
          stopped: { ...this.#stopped },
          withoutSteps: this.#withoutSteps,
          notYetCounted: this.#notYetCounted,
          withGap: this.#withGap,
          released: this.#released,
          ...(lostRecords === 0 ? {} : { lostRecords }),
        },
        flowNodes: publicMetrics(this.#metrics),
        ...(aged === null ? {} : { aged }),
      },
    } satisfies FlowNodeMetricsResult, definition);
    if (result.kind !== FlowNodeMetricsResultKind.Available) throw new TypeError("flow-node metrics did not aggregate");
    return result;
  }

  #addSteps(steps: readonly StepCounts[], open: "running" | "stopped"): void {
    for (const [elementId, reached, completed, cancelled] of steps) {
      const metric = this.#metrics.get(elementId) ?? { running: 0n, completed: 0n, cancelled: 0n, stopped: 0n };
      metric[open] += BigInt(reached);
      metric.completed += BigInt(completed);
      metric.cancelled += BigInt(cancelled);
      this.#metrics.set(elementId, metric);
    }
  }
}

function publicMetrics(metrics: ReadonlyMap<string, MutableMetric>): FlowNodeMetric[] {
  return [...metrics.entries()]
    .sort(([left], [right]) => compareCanonicalStrings(left, right))
    .map(([elementId, metric]) => toPublicMetric(elementId, metric))
    // Totals keep the row of a step that a rebuilt history took out again.
    .filter(({ frequency }) => frequency > 0);
}

function toPublicMetric(elementId: string, metric: MutableMetric): FlowNodeMetric {
  const frequency = metric.running + metric.completed + metric.cancelled + metric.stopped;
  return {
    elementId,
    frequency: safeNumber(frequency),
    running: safeNumber(metric.running),
    completed: safeNumber(metric.completed),
    cancelled: safeNumber(metric.cancelled),
    stopped: safeNumber(metric.stopped),
    // Neither publication carries a timestamp, so no elapsed duration can be derived from the projection.
    completedDuration: null,
  };
}

function safeNumber(value: bigint): number {
  if (value < 0n || value > BigInt(Number.MAX_SAFE_INTEGER)) {
    throw new RangeError("flow-node metric exhausted the safe integer domain");
  }
  return Number(value);
}

function compareCanonicalStrings(left: string, right: string): number {
  const leftPoints = Array.from(left, (character) => character.codePointAt(0)!);
  const rightPoints = Array.from(right, (character) => character.codePointAt(0)!);
  const length = Math.min(leftPoints.length, rightPoints.length);
  for (let index = 0; index < length; index += 1) {
    if (leftPoints[index] !== rightPoints[index]) {
      return leftPoints[index]! - rightPoints[index]!;
    }
  }
  return leftPoints.length - rightPoints.length;
}
