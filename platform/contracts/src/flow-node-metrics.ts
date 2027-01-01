import type { DeepReadonly } from "@bpmn-lean/contract-types";
import type { PublicAgedReadings } from "./aged-readings.js";
import type { DeployedDefinitionVersion } from "./definitions.js";
import type { ProcessStop } from "./execution-publications.js";

export type CompletedFlowNodeDuration = DeepReadonly<{
  sampleCount: number;
  minimumMs: number;
  maximumMs: number;
  averageMs: number;
}>;

/**
 * `completedDuration` is `null` when nothing completed, and also when completions are counted but the evidence carries
 * no completion times: the engine's publications are untimed, so a duration is never derived from them. `stopped` counts
 * the open occurrences of instances that stopped without a BPMN end, which are neither running nor cancelled.
 */
export type FlowNodeMetric = DeepReadonly<{
  elementId: string;
  frequency: number;
  running: number;
  completed: number;
  cancelled: number;
  stopped: number;
  completedDuration: CompletedFlowNodeDuration | null;
}>;

export type FlowNodeMetricsSnapshot = DeepReadonly<{
  definition: DeployedDefinitionVersion;
  population: {
    processInstances: number;
    label: "allRetainedEvidence";
    /** How many of the instances stopped without a BPMN end, by why. */
    stopped: Record<ProcessStop, number>;
    /**
     * How many of the `stopped` instances add no steps, because what is retained of their steps does not reach their last
     * state and the engine can tell no more. While it is not 0, every count in `flowNodes` is incomplete.
     */
    withoutSteps: number;
    /**
     * How many of the instances add no steps, because the platform cannot count them at the moment: it is new, the engine is silent since
     * its start, nobody has read it or counted its stored steps since an update, something keeps it from being read, or its stored steps are
     * damaged. They are not among the `stopped` ones, also where they have stopped by then. While it is not 0, every count in `flowNodes` is incomplete.
     */
    notYetCounted: number;
    /**
     * How many of the instances add no steps, because the platform can no longer reach some of them. They are not among the
     * `withoutSteps` ones, also where they stopped. While it is not 0, every count in `flowNodes` is incomplete.
     */
    withGap: number;
    /** How many of the `withGap` ones an operator released, because the engine did not know them; how they ended is not known. */
    released: number;
    /**
     * How many instances of any version the platform lost its own record of. Every count here can be wrong by as many: they lack such
     * an instance, or count it twice where it was counted before the loss and registered again since. Present exactly when there are some
     * that nobody has dealt with, or that the counts of this version still hold.
     */
    lostRecords?: number;
  };
  flowNodes: FlowNodeMetric[];
  /**
   * How many of the instances that go on count as they were longer ago than the permitted age, and how old the oldest is. `ofProcessInstances`
   * are all that go on. Present exactly when there is one, so that a single instance that cannot be read is not taken for the age of all.
   */
  aged?: PublicAgedReadings;
}>;

export const FlowNodeMetricsResultKind = {
  Available: "available",
  Unavailable: "unavailable",
} as const;

export type FlowNodeMetricsResultKind =
  typeof FlowNodeMetricsResultKind[keyof typeof FlowNodeMetricsResultKind];

export type FlowNodeMetricsResult = DeepReadonly<
  | {
      kind: typeof FlowNodeMetricsResultKind.Available;
      snapshot: FlowNodeMetricsSnapshot;
    }
  | {
      kind: typeof FlowNodeMetricsResultKind.Unavailable;
      reason: "flowNodeMetricsUnavailable";
    }
>;
