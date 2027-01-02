import { serializeCanonicalExecutionPublicationValue } from "@bpmn-lean/platform-contracts";
import type { ExecutionPublicationPage } from "@bpmn-lean/platform-contracts";
import type { ExecutionPublicationProjectionImage } from "@bpmn-lean/platform-operate";

import { identity, registration, secondPage } from "./execution-publication-fixture.ts";

export const canonical = (value: unknown) => new TextDecoder().decode(serializeCanonicalExecutionPublicationValue(value));

const { instance } = registration;
/** The columns that tell of the instance, a healthy one whose head is at revision 3. */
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
  confirmed_at_epoch_ms: "999",
  current_process_status: "running", current_stopped: null, execution_gaps: [],
  occurrence_identity_json: JSON.stringify(identity),
  occurrence_status: "healthy",
  occurrence_head_revision: "3",
  occurrence_producer_head_revision: "3",
  occurrence_open_count: "1",
} as const;
const noBatch = {
  lies_around: null,
  from_revision: null, through_revision: null, command_id: null, batch_json: null,
  revision: null, batch_from_revision: null, record_json: null,
} as const;

export type Row = Readonly<Record<string, unknown>>;

/** What the statement of an export says of the size of `batches`: how many, the bytes of their texts, the revisions and the records. */
export function exportColumns(batches: ExecutionPublicationPage["batches"]): Row {
  const sum = (of: (batch: ExecutionPublicationPage["batches"][number]) => number) => batches.reduce((total, batch) => total + of(batch), 0);
  return {
    export_size: [String(batches.length), String(sum((batch) => Buffer.byteLength(canonical(batch)))), String(sum((batch) => batch.throughRevision - batch.fromRevision))],
    export_records: String(sum((batch) => batch.transitions.length)),
  };
}

/** The rows the statement joins for the batches it selects, with every column in each: one for each transition, or one without a batch. */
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
  const size = exportColumns(batches);
  return (rows.length === 0 ? [noBatch] : rows).map((row) => ({ ...context, ...size, ...row, ...changed }));
}

/** What the statement says of the instance, which it says in its first row alone. */
const ofInstance = [
  "public_identity_json", "identity_json", "current_json", "wished_at_epoch_ms", "confirmed_at_epoch_ms", "execution_gaps",
  "occurrence_identity_json", "occurrence_open_count", "export_size", "export_records",
] as const;

/** `rows` as the statement answers them: what is said of the instance in the first row alone, a batch's text in that batch's first row. */
export function asAnswered(rows: readonly Row[]): readonly Row[] {
  const told = new Set<unknown>();
  return rows.map((row, index) => {
    const answered = {
      ...row,
      ...index === 0 ? {} : Object.fromEntries(ofInstance.map((column) => [column, null])),
      ...told.has(row.from_revision) ? { batch_json: null } : {},
    };
    told.add(row.from_revision);
    return answered;
  });
}

/** The columns of a head at `revision`. */
export function headAt(revision: number): Row {
  const head = String(revision);
  return { head_revision: head, producer_head_revision: head, occurrence_head_revision: head, occurrence_producer_head_revision: head,
    current_json: canonical({ ...secondPage().current, revision }) };
}

/** The rows of an export of `image`, whose occurrences are read as far. */
export function projectionRows({ batches, headRevision }: ExecutionPublicationProjectionImage): readonly Row[] {
  return asAnswered(rowsOf(batches, headAt(headRevision)));
}
