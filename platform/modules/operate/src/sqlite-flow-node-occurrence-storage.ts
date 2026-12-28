import type { DatabaseSync, SQLOutputValue } from "node:sqlite";

import { decodePublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";
import type { FlowNodeOccurrenceBatch } from "@bpmn-lean/platform-contracts";

import type { ExecutionPublicationProjectionImage } from "./execution-publication-contracts.js";
import {
  canonicalBatchText,
  canonicalOccurrenceText,
  createEmptyFlowNodeOccurrenceProjection,
  FlowNodeOccurrenceProjectionStatus,
  occurrenceIdentityFromRegistration,
  occurrenceIdentityText,
  replayStoredFlowNodeOccurrences,
} from "./flow-node-occurrence-projection.js";
import type { FlowNodeOccurrenceProjectionImage, ProjectedFlowNodeOccurrence } from "./flow-node-occurrence-projection.js";

/**
 * The occurrences stored of one instance, judged against `execution`, which is needed where any were stored. It takes the
 * caller's connection, so that a store beside this one reads them in its own transaction.
 */
export function readSqliteOccurrences(
  database: DatabaseSync,
  processInstanceId: string,
  execution: ExecutionPublicationProjectionImage | null,
): FlowNodeOccurrenceProjectionImage | null {
  const row = database.prepare(`
    SELECT
      o.identity_json,
      o.status,
      o.head_revision,
      o.producer_head_revision,
      p.public_identity_json
    FROM flow_node_occurrence_publications o
    JOIN process_instances p USING (process_instance_id)
    WHERE o.process_instance_id = ?
  `).get(processInstanceId);
  if (row === undefined) return null;
  const publicInstance = decodePublicProcessInstanceIdentity(
    JSON.parse(requireText(row.public_identity_json, "public_identity_json")),
  );
  const identity = occurrenceIdentityFromRegistration({ instance: publicInstance });
  if (requireText(row.identity_json, "identity_json") !== occurrenceIdentityText(identity)) {
    throw new TypeError("stored occurrence identity disagrees with registration");
  }
  const status = requireStatus(row.status);
  const headRevision = requireNonnegative(row.head_revision, "head_revision");
  const producerHeadRevision = row.producer_head_revision === null
    ? null
    : requirePositive(row.producer_head_revision, "producer_head_revision");
  const batches = readBatches(database, processInstanceId);
  let image = createEmptyFlowNodeOccurrenceProjection(identity);
  if (headRevision > 0) {
    if (producerHeadRevision === null || execution === null) {
      throw new TypeError("positive occurrence head has no producer authority");
    }
    image = replayStoredFlowNodeOccurrences(identity, producerHeadRevision, batches, execution);
  } else if (batches.length > 0 || producerHeadRevision !== null) {
    throw new TypeError("revision-zero occurrence projection retained content");
  }
  const storedOccurrences = readOccurrences(database, processInstanceId);
  if (
    image.headRevision !== headRevision ||
    storedOccurrences.length !== image.occurrences.length ||
    storedOccurrences.some((occurrence, index) =>
      canonicalOccurrenceText(occurrence) !==
        canonicalOccurrenceText(image.occurrences[index]!)
    )
  ) {
    throw new TypeError("stored occurrence projection columns disagree");
  }
  return { ...image, status };
}

function readBatches(database: DatabaseSync, processInstanceId: string): FlowNodeOccurrenceBatch[] {
  return database.prepare(`
    SELECT
      from_revision,
      through_revision,
      command_id,
      batch_json
    FROM flow_node_occurrence_batches
    WHERE process_instance_id = ?
    ORDER BY from_revision ASC
  `).all(processInstanceId).map((row) => {
    const encoded = requireText(row.batch_json, "batch_json");
    const batch = JSON.parse(encoded) as FlowNodeOccurrenceBatch;
    if (
      canonicalBatchText(batch) !== encoded ||
      batch.fromRevision !== requireNonnegative(row.from_revision, "from_revision") ||
      batch.throughRevision !== requirePositive(row.through_revision, "through_revision") ||
      batch.commandId !== requireText(row.command_id, "command_id")
    ) {
      throw new TypeError("stored occurrence batch columns disagree");
    }
    return batch;
  });
}

function readOccurrences(database: DatabaseSync, processInstanceId: string): ProjectedFlowNodeOccurrence[] {
  return database.prepare(`
    SELECT start_revision, start_index, occurrence_json
    FROM flow_node_occurrences
    WHERE hosting_process_instance_id = ?
    ORDER BY start_revision ASC, start_index ASC
  `).all(processInstanceId).map((row) => {
    const encoded = requireText(row.occurrence_json, "occurrence_json");
    const occurrence = JSON.parse(encoded) as ProjectedFlowNodeOccurrence;
    if (
      canonicalOccurrenceText(occurrence) !== encoded ||
      occurrence.startRevision !== requirePositive(
        row.start_revision,
        "start_revision",
      ) ||
      occurrence.startIndex !== requireNonnegative(row.start_index, "start_index")
    ) {
      throw new TypeError("stored occurrence row columns disagree");
    }
    return occurrence;
  });
}

function requireStatus(value: SQLOutputValue | undefined): FlowNodeOccurrenceProjectionStatus {
  switch (value) {
    case FlowNodeOccurrenceProjectionStatus.Healthy:
    case FlowNodeOccurrenceProjectionStatus.Gap:
    case FlowNodeOccurrenceProjectionStatus.Unavailable:
    case FlowNodeOccurrenceProjectionStatus.EndedOutside:
    case FlowNodeOccurrenceProjectionStatus.Lost:
      return value;
    default:
      throw new TypeError("stored occurrence status is invalid");
  }
}

export function requireText(value: SQLOutputValue | undefined, name: string): string {
  if (typeof value !== "string" || value.length === 0) {
    throw new TypeError(`${name} must be nonempty text`);
  }
  return value;
}

export function requirePositive(
  value: SQLOutputValue | number | undefined,
  name: string,
): number {
  const number = typeof value === "bigint" ? Number(value) : value;
  if (typeof number !== "number" || !Number.isSafeInteger(number) || number <= 0) {
    throw new RangeError(`${name} must be a positive safe integer`);
  }
  return number;
}

export function requireNonnegative(
  value: SQLOutputValue | undefined,
  name: string,
): number {
  const number = typeof value === "bigint" ? Number(value) : value;
  if (typeof number !== "number" || !Number.isSafeInteger(number) || number < 0) {
    throw new RangeError(`${name} must be a nonnegative safe integer`);
  }
  return number;
}
