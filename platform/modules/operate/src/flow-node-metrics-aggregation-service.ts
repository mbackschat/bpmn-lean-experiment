import { FlowNodeMetricsResultKind, ProcessStop } from "@bpmn-lean/platform-contracts";
import type {
  DeployedDefinitionVersion,
  FlowNodeMetricsResult,
} from "@bpmn-lean/platform-contracts";

import {
  ExecutionPublicationReconciliationKind,
} from "./execution-publication-reconciliation-service.js";
import type {
  ExecutionPublicationReconciliationService,
} from "./execution-publication-reconciliation-service.js";
import {
  FlowNodeOccurrenceReconciliationKind,
} from "./flow-node-occurrence-reconciliation-service.js";
import type {
  FlowNodeOccurrenceReconciliationService,
} from "./flow-node-occurrence-reconciliation-service.js";
import { isFinal } from "./execution-publication-projection.js";
import { FlowNodeOccurrenceProjectionStatus, reachesRetainedState } from "./flow-node-occurrence-projection.js";
import { FlowNodeMetricsTally } from "./flow-node-metrics-tally.js";
import type { StepTotals } from "./flow-node-metrics-tally.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import { stepCounts } from "./step-contribution.js";
import type { StepContribution } from "./step-contribution.js";

/** The instances of one definition version at one moment: the totals of the final ones, and the others by name. */
export type StepStatisticsCut = Readonly<{
  totals: StepTotals;
  /** Every instance that is not in the totals, oldest first, or one more than the statistics take. */
  open: readonly OperateProcessRegistration[];
}>;

/** How many instances that the totals do not hold one answer reads from the engine. */
export const maximumOpenInstances = 100;

export type FlowNodeMetricsDefinitionReference = Readonly<{
  processId: string;
  version: number;
}>;

export interface FlowNodeMetricsDefinitionResolver {
  get(
    reference: FlowNodeMetricsDefinitionReference,
  ): Promise<DeployedDefinitionVersion | null>;
}

/**
 * An aggregate, or that there is none. `cause` is set only when a failure nobody expects is behind that, not for an
 * engine that has no answer yet or a population over the limit; the HTTP boundary reports it. `why` is one sentence for whoever asked,
 * where the reason is known and is no such failure.
 */
export type FlowNodeMetricsAnswer =
  | Extract<FlowNodeMetricsResult, { kind: typeof FlowNodeMetricsResultKind.Available }>
  | Extract<FlowNodeMetricsResult, { kind: typeof FlowNodeMetricsResultKind.Unavailable }> & Readonly<{ cause?: unknown; why?: string }>;

export type FlowNodeMetricsAggregationServiceOptions = Readonly<{
  definitions: FlowNodeMetricsDefinitionResolver;
  statistics: Readonly<{ cut(definition: DeployedDefinitionVersion): Promise<StepStatisticsCut> }>;
  executions: Pick<ExecutionPublicationReconciliationService, "reconcile">;
  occurrences: Pick<FlowNodeOccurrenceReconciliationService, "reconcile" | "retained">;
  now?: () => number;
}>;

/**
 * Produces one all-or-unavailable exact-version aggregate from the request-start cut. The engine is asked only for the
 * instances that the totals do not hold, so that how many have finished does not matter.
 */
export class FlowNodeMetricsAggregationService {
  constructor(private readonly options: FlowNodeMetricsAggregationServiceOptions) {}

  async get(
    reference: FlowNodeMetricsDefinitionReference,
  ): Promise<FlowNodeMetricsAnswer | null> {
    const resolved = await this.options.definitions.get(reference);
    if (resolved === null) return null;
    const definition = structuredClone(resolved);
    const beganAtMs = (this.options.now ?? Date.now)();
    try {
      const { totals, open } = await this.options.statistics.cut(definition);
      if (open.length > maximumOpenInstances) return unavailableFlowNodeMetrics({ why: tooManyForMetrics(maximumOpenInstances) });
      const tally = new FlowNodeMetricsTally(totals);
      for (const registration of open) {
        const read = await this.#read(registration, beganAtMs);
        if ("unavailable" in read) return unavailableFlowNodeMetrics({ cause: read.unavailable });
        tally.add(read);
      }
      return tally.result(definition);
    } catch (error: unknown) {
      return unavailableFlowNodeMetrics({ cause: error });
    }
  }

  /** What one instance adds, or the cause why nobody can tell at the moment. */
  async #read(registration: OperateProcessRegistration, beganAtMs: number): Promise<Pick<StepContribution, "stopped" | "steps" | "gap"> | Readonly<{ unavailable: unknown }>> {
    const { processInstanceId } = registration.instance;
    const execution = await this.options.executions.reconcile(processInstanceId, beganAtMs);
    switch (execution.kind) {
      case ExecutionPublicationReconciliationKind.EndedOutside: {
        const retained = await this.options.occurrences.retained(processInstanceId);
        if (retained?.status === FlowNodeOccurrenceProjectionStatus.Lost) return { stopped: ProcessStop.EndedOutsideEngine, steps: null, gap: true };
        return {
          stopped: ProcessStop.EndedOutsideEngine,
          steps: reachesRetainedState(retained, execution.projection) ? stepCounts(processInstanceId, retained.occurrences) : null,
        };
      }
      case ExecutionPublicationReconciliationKind.Available:
        break;
      case ExecutionPublicationReconciliationKind.NotFound:
        return { unavailable: undefined };
      case ExecutionPublicationReconciliationKind.Unavailable:
      case ExecutionPublicationReconciliationKind.Gap:
        return { unavailable: execution.cause };
    }
    const { projection } = execution;
    const stopped = projection.current?.stopped ?? null;
    const steps = await this.options.occurrences.reconcile(registration, isFinal(projection) ? projection.headRevision : undefined, beganAtMs);
    switch (steps.kind) {
      case FlowNodeOccurrenceReconciliationKind.Available:
        return { stopped, steps: stepCounts(processInstanceId, steps.projection.occurrences) };
      case FlowNodeOccurrenceReconciliationKind.Lost:
        return { stopped, steps: null, gap: true };
      case FlowNodeOccurrenceReconciliationKind.EndedOutside:
        // An instance retained as running is known to have ended from its next reading on.
        if (stopped === null) return { unavailable: undefined };
        return {
          stopped,
          steps: reachesRetainedState(steps.projection, projection) ? stepCounts(processInstanceId, steps.projection.occurrences) : null,
        };
      case FlowNodeOccurrenceReconciliationKind.Unavailable:
      case FlowNodeOccurrenceReconciliationKind.Gap:
        return { unavailable: steps.cause };
    }
  }
}

export function tooManyForMetrics(limit: number): string {
  return `This version has more than ${String(limit)} Process instances that are open or not yet counted, and the metrics take no more.`;
}

export function unavailableFlowNodeMetrics({ cause, why }: Readonly<{ cause?: unknown; why?: string }>): FlowNodeMetricsAnswer {
  return {
    kind: FlowNodeMetricsResultKind.Unavailable,
    reason: "flowNodeMetricsUnavailable",
    ...(cause === undefined ? {} : { cause }),
    ...(why === undefined ? {} : { why }),
  };
}
