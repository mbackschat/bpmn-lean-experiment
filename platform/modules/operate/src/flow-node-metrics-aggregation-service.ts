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
import { reachesRetainedState } from "./flow-node-occurrence-projection.js";
import type { ProjectedFlowNodeOccurrence } from "./flow-node-occurrence-projection.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";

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
  occurrences: Pick<FlowNodeOccurrenceReconciliationService, "reconcile" | "retained">;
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
    let withoutSteps = 0;
    for (const registration of population) {
      try {
        const read = await this.#read(registration);
        if ("unavailable" in read) return unavailableFlowNodeMetrics(read.unavailable);
        const { reason, occurrences } = read;
        if (reason !== undefined) stopped[reason] += 1;
        if (occurrences === null) withoutSteps += 1;
        for (const occurrence of occurrences ?? []) {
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
            withoutSteps,
          },
          flowNodes: publicMetrics(metrics),
        },
      };
      return decodeFlowNodeMetricsResult(result, definition);
    } catch (error: unknown) {
      return unavailableFlowNodeMetrics(error);
    }
  }

  /** What one instance adds, or the cause why nobody can tell at the moment. */
  async #read(registration: OperateProcessRegistration): Promise<InstanceReading | Readonly<{ unavailable: unknown }>> {
    const { processInstanceId } = registration.instance;
    const execution = await this.options.executions.reconcile(processInstanceId);
    switch (execution.kind) {
      case ExecutionPublicationReconciliationKind.EndedOutside: {
        const retained = await this.options.occurrences.retained(processInstanceId);
        return {
          reason: ProcessStop.EndedOutsideEngine,
          occurrences: reachesRetainedState(retained, execution.projection) ? retained.occurrences : null,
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
    const reason = projection.current?.stopped;
    const steps = await this.options.occurrences.reconcile(registration, isFinal(projection) ? projection.headRevision : undefined);
    switch (steps.kind) {
      case FlowNodeOccurrenceReconciliationKind.Available:
        return { reason, occurrences: steps.projection.occurrences };
      case FlowNodeOccurrenceReconciliationKind.EndedOutside:
        // An instance retained as running is known to have ended from its next reading on.
        if (reason === undefined) return { unavailable: undefined };
        return { reason, occurrences: reachesRetainedState(steps.projection, projection) ? steps.projection.occurrences : null };
      case FlowNodeOccurrenceReconciliationKind.Unavailable:
      case FlowNodeOccurrenceReconciliationKind.Gap:
        return { unavailable: steps.cause };
    }
  }
}

/** Why an instance stopped, if it did, and its occurrences: `null` where what is retained of them does not reach its last state. */
type InstanceReading = Readonly<
  | { reason: ProcessStop | undefined; occurrences: readonly ProjectedFlowNodeOccurrence[] }
  | { reason: ProcessStop; occurrences: null }
>;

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
