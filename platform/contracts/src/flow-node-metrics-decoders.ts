import {
  readOwn,
  requireExactKeys,
  requireNonemptyString,
  requireNonnegativeSafeInteger,
  requireObject,
  requirePositiveSafeInteger,
} from "./decoder-primitives.js";
import { decodePublicAgedReadings } from "./aged-readings.js";
import { decodeDeployedDefinitionVersion } from "./deployed-definition-decoder.js";
import type { DeployedDefinitionVersion } from "./definitions.js";
import { ProcessStop } from "./execution-publications.js";
import { FlowNodeMetricsResultKind } from "./flow-node-metrics.js";
import type {
  CompletedFlowNodeDuration,
  FlowNodeMetric,
  FlowNodeMetricsResult,
  FlowNodeMetricsSnapshot,
} from "./flow-node-metrics.js";
import {
  compareFlowNodeCanonicalStrings,
  isDenseFlowNodeArray,
} from "./flow-node-publication-decoder-primitives.js";

export function decodeFlowNodeMetricsResult(
  value: unknown,
  expectedDefinition: DeployedDefinitionVersion,
): FlowNodeMetricsResult {
  const expected = decodeExactDefinition(expectedDefinition, "expected definition");
  requireObject(value, "flow-node metrics result");
  switch (readOwn(value, "kind")) {
    case FlowNodeMetricsResultKind.Available:
      requireExactKeys(value, "available flow-node metrics result", ["kind", "snapshot"]);
      requireSnapshot(readOwn(value, "snapshot"), expected);
      return value as FlowNodeMetricsResult;
    case FlowNodeMetricsResultKind.Unavailable:
      requireExactKeys(value, "unavailable flow-node metrics result", ["kind", "reason"]);
      if (readOwn(value, "reason") !== "flowNodeMetricsUnavailable") {
        throw new TypeError("unavailable flow-node metrics result has an unknown reason");
      }
      return value as FlowNodeMetricsResult;
    default:
      throw new TypeError("flow-node metrics result has an unknown kind");
  }
}

export function decodeFlowNodeMetricsSnapshot(
  value: unknown,
  expectedDefinition: DeployedDefinitionVersion,
): FlowNodeMetricsSnapshot {
  const expected = decodeExactDefinition(expectedDefinition, "expected definition");
  requireSnapshot(value, expected);
  return value as FlowNodeMetricsSnapshot;
}

function requireSnapshot(
  value: unknown,
  expectedDefinition: DeployedDefinitionVersion,
): void {
  requireObject(value, "flow-node metrics snapshot");
  const isAged = Object.hasOwn(value, "aged");
  requireExactKeys(value, "flow-node metrics snapshot", [
    ...(isAged ? ["aged"] : []),
    "definition",
    "population",
    "flowNodes",
  ]);
  const definition = decodeExactDefinition(
    readOwn(value, "definition"),
    "flow-node metrics snapshot.definition",
  );
  if (JSON.stringify(definition) !== JSON.stringify(expectedDefinition)) {
    throw new TypeError("flow-node metrics snapshot does not match the expected definition");
  }
  const population = readOwn(value, "population");
  requireObject(population, "flow-node metrics snapshot.population");
  const lostRecords = Object.hasOwn(population, "lostRecords");
  requireExactKeys(population, "flow-node metrics snapshot.population", [
    ...(lostRecords ? ["lostRecords"] : []),
    "processInstances",
    "label",
    "stopped",
    "withoutSteps",
    "notYetCounted",
    "withGap",
    "released",
  ]);
  const processInstances = requireNonnegativeSafeInteger(
    readOwn(population, "processInstances"),
    "flow-node metrics snapshot.population.processInstances",
  );
  if (readOwn(population, "label") !== "allRetainedEvidence") {
    throw new TypeError("flow-node metrics snapshot.population.label must be allRetainedEvidence");
  }
  const stoppedInstances = requireStoppedInstances(readOwn(population, "stopped"));
  if (stoppedInstances > processInstances) {
    throw new TypeError("flow-node metrics snapshot.population.stopped counts more than the process instances");
  }
  const withoutSteps = requireNonnegativeSafeInteger(
    readOwn(population, "withoutSteps"), "flow-node metrics snapshot.population.withoutSteps");
  if (withoutSteps > stoppedInstances) {
    throw new TypeError("flow-node metrics snapshot.population.withoutSteps counts more than the stopped instances");
  }
  const notYetCounted = requireNonnegativeSafeInteger(
    readOwn(population, "notYetCounted"), "flow-node metrics snapshot.population.notYetCounted");
  if (notYetCounted > processInstances - stoppedInstances) {
    throw new TypeError("flow-node metrics snapshot.population.notYetCounted counts more than the instances beside the stopped ones");
  }
  const withGap = requireNonnegativeSafeInteger(
    readOwn(population, "withGap"), "flow-node metrics snapshot.population.withGap");
  if (withGap > processInstances - withoutSteps - notYetCounted) {
    throw new TypeError("flow-node metrics snapshot.population.withGap counts more than the other instances");
  }
  const released = requireNonnegativeSafeInteger(
    readOwn(population, "released"), "flow-node metrics snapshot.population.released");
  if (released > withGap || released > processInstances - stoppedInstances) {
    throw new TypeError("flow-node metrics snapshot.population.released counts more than the instances with a gap that did not stop");
  }
  if (lostRecords) requirePositiveSafeInteger(readOwn(population, "lostRecords"), "flow-node metrics snapshot.population.lostRecords");
  if (isAged) {
    const { ofProcessInstances } = decodePublicAgedReadings(readOwn(value, "aged"), "flow-node metrics snapshot.aged");
    if (ofProcessInstances > processInstances) {
      throw new TypeError("flow-node metrics snapshot.aged counts more than the process instances");
    }
  }
  const flowNodes = readOwn(value, "flowNodes");
  if (!isDenseFlowNodeArray(flowNodes)) {
    throw new TypeError("flow-node metrics snapshot.flowNodes must be a dense array");
  }
  const decoded = flowNodes.map((metric, index) => requireMetric(
    metric,
    `flow-node metrics snapshot.flowNodes[${index}]`,
  ));
  if (!decoded.every((metric, index) =>
    index === 0 || compareFlowNodeCanonicalStrings(decoded[index - 1]!.elementId, metric.elementId) < 0)) {
    throw new TypeError("flow-node metrics snapshot.flowNodes must use canonical elementId order");
  }
  if (processInstances === withoutSteps + notYetCounted + withGap && decoded.length > 0) {
    throw new TypeError("flow-node metrics snapshot.flowNodes count steps without an instance that adds steps");
  }
  if (stoppedInstances === withoutSteps && decoded.some(({ stopped }) => stopped > 0)) {
    throw new TypeError("flow-node metrics snapshot.flowNodes count stopped steps without a stopped instance that adds steps");
  }
}

function requireStoppedInstances(value: unknown): number {
  const label = "flow-node metrics snapshot.population.stopped";
  const reasons = Object.values(ProcessStop);
  requireObject(value, label);
  requireExactKeys(value, label, reasons);
  return reasons.reduce((sum, reason) =>
    sum + requireNonnegativeSafeInteger(readOwn(value, reason), `${label}.${reason}`), 0);
}

function requireMetric(value: unknown, label: string): FlowNodeMetric {
  requireObject(value, label);
  requireExactKeys(value, label, [
    "elementId",
    "frequency",
    "running",
    "completed",
    "cancelled",
    "stopped",
    "completedDuration",
  ]);
  const elementId = requireNonemptyString(readOwn(value, "elementId"), `${label}.elementId`);
  const frequency = requirePositiveSafeInteger(readOwn(value, "frequency"), `${label}.frequency`);
  const running = requireNonnegativeSafeInteger(readOwn(value, "running"), `${label}.running`);
  const completed = requireNonnegativeSafeInteger(readOwn(value, "completed"), `${label}.completed`);
  const cancelled = requireNonnegativeSafeInteger(readOwn(value, "cancelled"), `${label}.cancelled`);
  const stopped = requireNonnegativeSafeInteger(readOwn(value, "stopped"), `${label}.stopped`);
  const counted = running + completed + cancelled + stopped;
  if (frequency !== counted || !Number.isSafeInteger(counted)) {
    throw new TypeError(`${label}.frequency must equal its safe status-count sum`);
  }
  const durationValue = readOwn(value, "completedDuration");
  if (completed === 0) {
    if (durationValue !== null) {
      throw new TypeError(`${label}.completedDuration must be null when completed is zero`);
    }
  } else if (durationValue !== null) {
    const duration = requireDuration(durationValue, `${label}.completedDuration`);
    if (duration.sampleCount !== completed) {
      throw new TypeError(`${label}.completedDuration.sampleCount must equal completed`);
    }
  }
  return {
    elementId,
    frequency,
    running,
    completed,
    cancelled,
    stopped,
    completedDuration: durationValue as CompletedFlowNodeDuration | null,
  };
}

function requireDuration(value: unknown, label: string): CompletedFlowNodeDuration {
  requireObject(value, label);
  requireExactKeys(value, label, ["sampleCount", "minimumMs", "maximumMs", "averageMs"]);
  const sampleCount = requirePositiveSafeInteger(readOwn(value, "sampleCount"), `${label}.sampleCount`);
  const minimumMs = requireNonnegativeSafeInteger(readOwn(value, "minimumMs"), `${label}.minimumMs`);
  const maximumMs = requireNonnegativeSafeInteger(readOwn(value, "maximumMs"), `${label}.maximumMs`);
  const averageMs = requireNonnegativeSafeInteger(readOwn(value, "averageMs"), `${label}.averageMs`);
  if (minimumMs > averageMs || averageMs > maximumMs) {
    throw new TypeError(`${label} must satisfy minimum <= average <= maximum`);
  }
  return { sampleCount, minimumMs, maximumMs, averageMs };
}

function decodeExactDefinition(
  value: unknown,
  label: string,
): DeployedDefinitionVersion {
  requireDefinitionArraysDense(value, label);
  return decodeDeployedDefinitionVersion(value, label);
}

function requireDefinitionArraysDense(value: unknown, label: string): void {
  requireObject(value, label);
  const startCapabilities = readOwn(value, "startCapabilities");
  requireObject(startCapabilities, `${label}.startCapabilities`);
  for (const field of ["messageStarts", "timerStarts"] as const) {
    if (!isDenseFlowNodeArray(readOwn(startCapabilities, field))) {
      throw new TypeError(`${label}.startCapabilities.${field} must be a dense array`);
    }
  }
}
