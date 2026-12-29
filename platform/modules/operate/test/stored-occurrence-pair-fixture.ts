import { serializeCanonicalExecutionPublicationValue } from "@bpmn-lean/platform-contracts";
import type { FlowNodeOccurrencePage } from "@bpmn-lean/platform-contracts";
import {
  applyExecutionPublicationPage,
  applyFlowNodeOccurrencePage,
  createEmptyExecutionPublicationProjection,
  createEmptyFlowNodeOccurrenceProjection,
} from "@bpmn-lean/platform-operate";
import type { ExecutionPublicationProjectionImage, FlowNodeOccurrenceProjectionImage } from "@bpmn-lean/platform-operate";
import type { ExecutionHistoryGap, ExecutionPublicationPage } from "@bpmn-lean/platform-contracts";

import { identity, registration } from "./execution-publication-fixture.ts";

const canonical = (value: unknown) => new TextDecoder().decode(serializeCanonicalExecutionPublicationValue(value));

/** The execution that the pages, applied in turn, leave stored. */
export function storedExecution(...pages: readonly ExecutionPublicationPage[]): ExecutionPublicationProjectionImage {
  return pages.reduce(applyExecutionPublicationPage, createEmptyExecutionPublicationProjection(identity));
}

/** The occurrences that one page leaves stored under `execution`. */
export function storedOccurrences(page: FlowNodeOccurrencePage, execution: ExecutionPublicationProjectionImage): FlowNodeOccurrenceProjectionImage {
  return applyFlowNodeOccurrencePage(createEmptyFlowNodeOccurrenceProjection(identity), page, execution, "mayDiffer");
}

/** The gaps as a statement reads them beside the batches. */
export function storedGaps(gaps: readonly ExecutionHistoryGap[] = []): readonly unknown[] {
  return gaps.map(({ afterRevision, throughRevision, noticedAtEpochMs, early }) => ({
    after_revision: String(afterRevision), through_revision: String(throughRevision), noticed_at_epoch_ms: String(noticedAtEpochMs), early: early === true,
  }));
}

/**
 * The row in which one statement reads an instance's registration, execution and occurrences, with the columns of the statements that read
 * the heads alone or the ends. Nobody has counted the steps where `contribution` does not say so.
 */
export function storedPairRow(
  execution: ExecutionPublicationProjectionImage | null,
  occurrence: FlowNodeOccurrenceProjectionImage | null,
  contribution: string | null = null,
): Readonly<Record<string, unknown>> {
  const stored = (batch: Readonly<{ fromRevision: number; throughRevision: number; commandId: string }>) => ({
    from_revision: String(batch.fromRevision),
    through_revision: String(batch.throughRevision),
    command_id_hex: Buffer.from(batch.commandId).toString("hex"),
  });
  const revision = (value: number | null | undefined) => value === null || value === undefined ? null : String(value);
  return {
    ...headColumns(execution, registration.observation, null),
    public_identity_json: JSON.stringify(registration.instance),
    process_locator: Buffer.from(registration.locator),
    observation: registration.observation,
    execution_identity_json: execution === null ? null : canonical(execution.identity),
    execution_status: execution?.status ?? null,
    execution_head_revision: revision(execution?.headRevision),
    execution_producer_head_revision: revision(execution?.producerHeadRevision),
    execution_observed_at_epoch_ms: execution === null ? null : "1",
    execution_current_json: execution === null || execution.current === null ? null : canonical(execution.current),
    execution_gaps: storedGaps(execution?.gaps),
    execution_batches: (execution?.batches ?? []).map((batch) => ({ ...stored(batch), batch_json: canonical(batch) })),
    execution_records: (execution?.batches ?? []).flatMap((batch) => batch.transitions.map((record) => ({
      revision: String(record.revision),
      batch_from_revision: String(batch.fromRevision),
      record_json: canonical(record),
    }))),
    occurrence_identity_json: occurrence === null ? null : JSON.stringify(occurrence.identity),
    occurrence_status: occurrence?.status ?? null,
    occurrence_head_revision: revision(occurrence?.headRevision),
    occurrence_producer_head_revision: revision(occurrence?.producerHeadRevision),
    occurrence_batches: (occurrence?.batches ?? []).map((batch) => ({ ...stored(batch), batch_json: JSON.stringify(batch) })),
    occurrence_rows: (occurrence?.occurrences ?? []).map((value) => ({
      start_revision: String(value.startRevision),
      start_index: String(value.startIndex),
      occurrence_json: JSON.stringify(value),
    })),
    last_occurrence_revision: revision(occurrence?.batches.at(-1)?.throughRevision),
    open_occurrence_rows: (occurrence?.occurrences ?? []).filter(({ terminal }) => terminal === null).map((value) => ({
      start_revision: String(value.startRevision), start_index: String(value.startIndex), occurrence_json: JSON.stringify(value),
    })),
    contribution_json: contribution,
  };
}

/** The same row as the statement of the occurrences' step reads it: of the execution only what follows the occurrences. */
export function storedEndRow(...[execution, occurrence, contribution]: Parameters<typeof storedPairRow>): Readonly<Record<string, unknown>> {
  const from = occurrence?.headRevision ?? 0;
  const following = (execution?.batches ?? []).filter(({ fromRevision }) => fromRevision >= from).slice(0, 100);
  const { execution_batches: batches } = storedPairRow(execution === null ? null : { ...execution, batches: following }, null);
  const { execution_records: records } = storedPairRow(execution === null ? null : { ...execution, batches: following.filter(({ fromRevision }) => fromRevision === from) }, null);
  const { occurrence_batches: _batches, occurrence_rows: _rows, ...row } = storedPairRow(execution, occurrence, contribution);
  return { ...row, execution_batches: batches, execution_records: records };
}

/** The row in which a statement reads the registration, the head of `image` and where its history ends. */
export function executionRows(
  image: ExecutionPublicationProjectionImage | null, observation: string = registration.observation, unknownSince: string | null = null,
): readonly Readonly<Record<string, unknown>>[] {
  return [headColumns(image, observation, unknownSince)];
}

/** The columns of the registration and of the execution's head. */
function headColumns(image: ExecutionPublicationProjectionImage | null, observation: string, unknownSince: string | null): Readonly<Record<string, unknown>> {
  const { instance, locator, ordinal } = registration;
  return {
    registration_ordinal: String(ordinal),
    registration_process_instance_id: Buffer.from(instance.processInstanceId),
    registration_process_id: Buffer.from(instance.definition.processId),
    registration_definition_version: String(instance.definition.version),
    registration_source_sha256: instance.definition.source.sha256,
    registration_identity_json: JSON.stringify(instance),
    registration_locator: Buffer.from(locator),
    registration_observation: observation,
    registration_unknown_since: unknownSince,
    identity_json: image === null ? null : canonical(image.identity),
    status: image?.status ?? null,
    head_revision: image === null ? null : String(image.headRevision),
    producer_head_revision: image === null ? null : String(image.producerHeadRevision),
    current_json: image === null || image.current === null ? null : canonical(image.current),
    last_batch_revision: revisionText(image?.batches.at(-1)?.throughRevision),
    last_gap_revision: revisionText(image?.gaps.at(-1)?.throughRevision),
  };
}

function revisionText(value: number | undefined): string | null {
  return value === undefined ? null : String(value);
}
