import { serializeCanonicalExecutionPublicationValue } from "@bpmn-lean/platform-contracts";
import type { ExecutionPublicationPage } from "@bpmn-lean/platform-contracts";
import type { ExecutionPublicationProjectionImage } from "@bpmn-lean/platform-operate";

import { identity, registration, secondPage } from "./execution-publication-fixture.ts";

export const canonical = (value: unknown) => new TextDecoder().decode(serializeCanonicalExecutionPublicationValue(value));

const { instance } = registration;
/** The columns one row repeats, of a healthy instance whose head is at revision 3. */
export const context = {
  now_epoch_ms: "1000",
  population_head: "1",
  registration_count: "1",
  lost_records: "0",
  registration_ordinal: "1",
  population_ordinal: "1",
  process_instance_id: Buffer.from(instance.processInstanceId),
  process_id: Buffer.from(instance.definition.processId),
  definition_version: "1",
  source_sha256: instance.definition.source.sha256,
  public_identity_json: JSON.stringify(instance),
  process_locator: Buffer.from("locator"),
  observation: "active",
  identity_json: canonical(identity),
  status: "healthy",
  head_revision: "3",
  producer_head_revision: "3",
  current_json: canonical(secondPage().current),
  last_complete_observed_at_epoch_ms: "999",
  current_process_status: "running", current_stopped: null, execution_gaps: [],
  occurrence_identity_json: JSON.stringify(identity),
  occurrence_status: "healthy",
  occurrence_head_revision: "3",
  occurrence_producer_head_revision: "3",
  occurrence_observed_at_epoch_ms: "999",
  occurrence_open_count: "1",
} as const;
const noBatch = {
  lies_around: null,
  from_revision: null, through_revision: null, command_id: null, batch_json: null,
  revision: null, batch_from_revision: null, record_json: null,
} as const;

export type Row = Readonly<Record<string, unknown>>;

/** The rows the statement gives for the batches it selects: one for each transition, or one without a batch. */
export function rowsOf(batches: ExecutionPublicationPage["batches"], changed: Row = {}): readonly Row[] {
  const rows = batches.flatMap((batch) => batch.transitions.map((transition) => ({
    lies_around: false,
    from_revision: String(batch.fromRevision),
    through_revision: String(batch.throughRevision),
    command_id: Buffer.from(batch.commandId),
    batch_json: canonical(batch),
    revision: String(transition.revision),
    batch_from_revision: String(batch.fromRevision),
    record_json: canonical(transition),
  })));
  return (rows.length === 0 ? [noBatch] : rows).map((row) => ({ ...context, ...row, ...changed }));
}

/** The columns of a head at `revision`. */
export function headAt(revision: number): Row {
  const head = String(revision);
  return { head_revision: head, producer_head_revision: head, occurrence_head_revision: head, occurrence_producer_head_revision: head,
    current_json: canonical({ ...secondPage().current, revision }) };
}

/** The rows of an export of `image`, whose occurrences are read as far. */
export function projectionRows({ batches, headRevision }: ExecutionPublicationProjectionImage): readonly Row[] {
  return rowsOf(batches, headAt(headRevision));
}
