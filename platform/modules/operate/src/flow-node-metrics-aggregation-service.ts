import {
  decodeFlowNodeMetricsResult,
  FlowNodeMetricsResultKind,
  FlowNodeOccurrenceRole,
  FlowNodeOccurrenceTerminalKind,
  ProcessStop,
} from "@bpmn-lean/platform-contracts";
import type {
  DeployedDefinitionVersion,
  FlowNodeMetric,
  FlowNodeMetricsResult,
} from "@bpmn-lean/platform-contracts";

import type { ProcessInstanceRepository } from "./contracts.js";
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
import type { ProjectedFlowNodeOccurrence } from "./flow-node-occurrence-projection.js";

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
 * engine that has no answer yet or a population over the limit; the HTTP boundary reports it.
 */
export type FlowNodeMetricsAnswer =
  | Extract<FlowNodeMetricsResult, { kind: typeof FlowNodeMetricsResultKind.Available }>
  | Extract<FlowNodeMetricsResult, { kind: typeof FlowNodeMetricsResultKind.Unavailable }> & Readonly<{ cause?: unknown }>;

export type FlowNodeMetricsAggregationServiceOptions = Readonly<{
  definitions: FlowNodeMetricsDefinitionResolver;
  population: Pick<ProcessInstanceRepository, "listExactDefinitionVersion">;
  executions: Pick<ExecutionPublicationReconciliationService, "reconcile">;
  occurrences: Pick<FlowNodeOccurrenceReconciliationService, "reconcile">;
}>;

/** Produces one all-or-unavailable exact-version aggregate from the request-start cut. */
export class FlowNodeMetricsAggregationService {
  constructor(private readonly options: FlowNodeMetricsAggregationServiceOptions) {}

  async get(
    reference: FlowNodeMetricsDefinitionReference,
  ): Promise<FlowNodeMetricsAnswer | null> {
    const resolved = await this.options.definitions.get(reference);
    if (resolved === null) return null;
    const definition = structuredClone(resolved);
    let population;
    try {
      population = await this.options.population.listExactDefinitionVersion(definition);
    } catch (error: unknown) {
      return unavailableFlowNodeMetrics(error);
    }
    if (population.length > 100) return unavailableFlowNodeMetrics();

    const metrics = new Map<string, MutableMetric>();
    const stopped = { [ProcessStop.StoppedByEngine]: 0, [ProcessStop.EndedOutsideEngine]: 0, [ProcessStop.StoppedUnknown]: 0 };
    for (const registration of population) {
      try {
        const execution = await this.options.executions.reconcile(
          registration.instance.processInstanceId,
        );
        if (execution.kind !== ExecutionPublicationReconciliationKind.Available) {
          return unavailableFlowNodeMetrics("cause" in execution ? execution.cause : undefined);
        }
        const { projection } = execution;
        const occurrences = await this.options.occurrences.reconcile(
          registration, isFinal(projection) ? projection.headRevision : undefined);
        if (occurrences.kind !== FlowNodeOccurrenceReconciliationKind.Available) {
          return unavailableFlowNodeMetrics(occurrences.cause);
        }
        const reason = projection.current?.stopped;
        if (reason !== undefined) stopped[reason] += 1;
        for (const occurrence of occurrences.projection.occurrences) {
          if (counted(occurrence, registration.instance.processInstanceId)) {
            count(metrics, occurrence, reason === undefined ? "running" : "stopped");
          }
        }
      } catch (error: unknown) {
        return unavailableFlowNodeMetrics(error);
      }
    }
    try {
      const result: FlowNodeMetricsResult = {
        kind: FlowNodeMetricsResultKind.Available,
        snapshot: {
          definition: structuredClone(definition),
          population: {
            processInstances: population.length,
            label: "allRetainedEvidence",
            stopped,
          },
          flowNodes: publicMetrics(metrics),
        },
      };
      return decodeFlowNodeMetricsResult(result, definition);
    } catch (error: unknown) {
      return unavailableFlowNodeMetrics(error);
    }
  }
}

type MutableMetric = {
  running: bigint;
  completed: bigint;
  cancelled: bigint;
  stopped: bigint;
};

/**
 * Counts an occurrence of the hosting instance's own diagram: a called process's interior runs under its own instance
 * key and stays out, and a Multi-Instance body shares its Activity's element id, so only the instances count as that
 * element's executions.
 */
function counted(occurrence: ProjectedFlowNodeOccurrence, hostingProcessInstanceId: string): boolean {
  return occurrence.occurrence.processInstanceId === hostingProcessInstanceId &&
    occurrence.occurrence.role === FlowNodeOccurrenceRole.Element;
}

/** Counts one occurrence, as `open` where it has not ended. */
function count(metrics: Map<string, MutableMetric>, occurrence: ProjectedFlowNodeOccurrence, open: "running" | "stopped"): void {
  const elementId = occurrence.occurrence.elementId;
  const metric = metrics.get(elementId) ?? emptyMetric();
  switch (occurrence.terminal) {
    case null:
      metric[open] += 1n;
      break;
    case FlowNodeOccurrenceTerminalKind.Completed:
      metric.completed += 1n;
      break;
    case FlowNodeOccurrenceTerminalKind.Cancelled:
      metric.cancelled += 1n;
      break;
  }
  metrics.set(elementId, metric);
}

function publicMetrics(metrics: ReadonlyMap<string, MutableMetric>): FlowNodeMetric[] {
  return [...metrics.entries()]
    .sort(([left], [right]) => compareCanonicalStrings(left, right))
    .map(([elementId, metric]) => toPublicMetric(elementId, metric));
}

function emptyMetric(): MutableMetric {
  return {
    running: 0n,
    completed: 0n,
    cancelled: 0n,
    stopped: 0n,
  };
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

export function unavailableFlowNodeMetrics(cause?: unknown): FlowNodeMetricsAnswer {
  return {
    kind: FlowNodeMetricsResultKind.Unavailable,
    reason: "flowNodeMetricsUnavailable",
    ...(cause === undefined ? {} : { cause }),
  };
}
