import { isDeepStrictEqual } from "node:util";

import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRow, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { isInstanceDeleted, readableItems } from "@bpmn-lean/platform-recovery-runtime";

import { requireNotDeleted } from "./confirmed-process-instance-values.js";
import type {
  DefinitionMessageStartCapability,
} from "./contracts.js";
import {
  MessageStartPublicationIntegrityError,
  MessageStartPublicationState,
} from "./message-start-publication-contracts.js";
import type {
  MessageStartPublicationRecord,
  MessageStartPublicationRepository,
  MessageStartPublicationReservation,
  NewMessageStartPublicationRecord,
} from "./message-start-publication-contracts.js";
import { requireOwnPublication, requireTakeOver, storedMessageChannel, storedOperation } from "./message-start-publication-values.js";
import { readConfirmedRecoveryRecord } from "./postgresql-confirmed-process-instance-recovery-storage.js";
import {
  decodeNonemptyDefinitionMetadata,
  encodePostgresqlText,
  hasPostgresqlCode,
  metadataSqlValues,
  requireNonemptyByteText,
  requireNonemptyString,
  requireSha256,
  snapshotDefinitionMetadata,
} from "./postgresql-definition-values.js";

/** Shared durable Message Start publication identity and lifecycle storage. */
export class PostgresqlMessageStartPublicationRepository
  implements MessageStartPublicationRepository {
  readonly #runtime: PostgresqlRuntime;

  constructor(runtime: PostgresqlRuntime) {
    this.#runtime = runtime;
  }

  async reserve(
    record: NewMessageStartPublicationRecord,
  ): Promise<MessageStartPublicationReservation> {
    const exact = snapshotRecord(record);
    try {
      const inserted = await this.#runtime.transaction(async (session) => {
        const { processInstanceId } = exact.identity;
        if (await isInstanceDeleted(session, processInstanceId)) requireNotDeleted(await readConfirmedRecoveryRecord(session, processInstanceId, false));
        return await insertRecord(session, exact, MessageStartPublicationState.Reserved);
      });
      if (inserted !== undefined) {
        return { inserted: true, record: requireOwnPublication(exact.publicationId, decodeRecord(inserted)) };
      }
      const existing = await this.get(exact.publicationId);
      if (existing === null) {
        throw new MessageStartPublicationIntegrityError(
          "publication conflict winner disappeared",
        );
      }
      return { inserted: false, record: existing };
    } catch (error: unknown) {
      if (hasPostgresqlCode(error, "23505")) {
        throw new MessageStartPublicationIntegrityError(
          "publication private identity collides with another durable publication",
        );
      }
      throw error;
    }
  }

  async get(publicationId: string): Promise<MessageStartPublicationRecord | null> {
    return await getRecord(this.#runtime, publicationId);
  }

  async listForReconciliation(reportUnreadable: (error: unknown) => void): Promise<ReadonlyArray<string>> {
    const result = await this.#runtime.query({
      text: `
        SELECT publication_id FROM bpmn_platform.message_start_publications
        WHERE state IN ('reserved', 'starting', 'indeterminate', 'accepted')
        ORDER BY publication_id ASC
      `,
    });
    return readableItems(result.rows, (row) => requireNonemptyByteText(row, "publication_id"), reportUnreadable);
  }

  async compareAndSet(
    judged: MessageStartPublicationRecord,
    next: MessageStartPublicationState,
  ): Promise<MessageStartPublicationRecord | null> {
    requireLegalTransition(judged.state, next);
    return await this.#runtime.transaction(async (session) => {
      if (!isDeepStrictEqual(await getRecord(session, judged.publicationId, true), judged)) return null;
      const result = await session.query({
        text: `
          UPDATE bpmn_platform.message_start_publications
          SET state = $1
          WHERE publication_id = $2
          RETURNING *
        `,
        values: [next, encodePostgresqlText(judged.publicationId)],
      });
      const row = result.rows[0];
      return row === undefined ? null : requireOwnPublication(judged.publicationId, decodeRecord(row));
    });
  }

  async takeOver(
    judged: MessageStartPublicationRecord,
    held: NewMessageStartPublicationRecord,
  ): Promise<MessageStartPublicationRecord | null> {
    requireTakeOver(judged, held);
    const exact = snapshotRecord(held);
    return await this.#runtime.transaction(async (session) => {
      if (!isDeepStrictEqual(await getRecord(session, judged.publicationId, true), judged)) return null;
      await session.query({
        text: "DELETE FROM bpmn_platform.message_start_publications WHERE publication_id = $1",
        values: [encodePostgresqlText(judged.publicationId)],
      });
      const row = await insertRecord(session, exact, MessageStartPublicationState.Accepted);
      return row === undefined ? null : requireOwnPublication(judged.publicationId, decodeRecord(row));
    });
  }
}

async function insertRecord(
  session: Pick<PostgresqlSession, "query">,
  record: NewMessageStartPublicationRecord,
  state: MessageStartPublicationState,
): Promise<PostgresqlRow | undefined> {
  const result = await session.query({
    text: `
      INSERT INTO bpmn_platform.message_start_publications (
        publication_id, process_id, version, source_kind, source_id,
        source_sha256, source_byte_length, source_declared_encoding,
        source_decoded_as, source_overlay_id, source_overlay_sha256, semantic_profile, start_capabilities_json,
        message_start_event_id, message_interface_id,
        message_interface_operation_id, message_id, process_instance_id,
        command_id, workflow_id, intent_protocol, intent_sha256, state, business_key, started_by
      ) VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10, $11, $12, $13, $14, $15, $16, $17, $18, $19, $20, $21, $22, $23, $24, $25)
      ON CONFLICT (publication_id) DO NOTHING
      RETURNING *
    `,
    values: [
      encodePostgresqlText(record.publicationId),
      encodePostgresqlText(record.definition.processId),
      record.definition.version,
      ...metadataSqlValues(record.definition),
      encodePostgresqlText(record.messageStart.startEventId),
      ...storedOperation(record.messageStart).map((id) => id === null ? null : encodePostgresqlText(id)),
      encodePostgresqlText(record.messageStart.channel.messageId),
      encodePostgresqlText(record.identity.processInstanceId),
      encodePostgresqlText(record.identity.commandId),
      encodePostgresqlText(record.identity.workflowId),
      encodePostgresqlText(record.intent.protocol),
      record.intent.intentSha256,
      state,
      record.businessKey === undefined ? null : encodePostgresqlText(record.businessKey),
      record.startedBy === undefined ? null : encodePostgresqlText(record.startedBy),
    ],
  });
  return result.rows[0];
}

async function getRecord(
  session: Pick<PostgresqlSession, "query">,
  publicationId: string,
  lock: boolean = false,
): Promise<MessageStartPublicationRecord | null> {
  const result = await session.query({
    text: `
      SELECT * FROM bpmn_platform.message_start_publications
      WHERE publication_id = $1${lock ? " FOR UPDATE" : ""}
    `,
    values: [encodePostgresqlText(publicationId)],
  });
  const row = result.rows[0];
  return row === undefined ? null : requireOwnPublication(publicationId, decodeRecord(row));
}

function snapshotRecord(
  record: NewMessageStartPublicationRecord,
): NewMessageStartPublicationRecord {
  requireInputString(record.publicationId, "publicationId");
  const definition = snapshotDefinitionMetadata(record.definition);
  const messageStart = snapshotMessageStart(record.messageStart);
  if (record.businessKey !== undefined) requireInputString(record.businessKey, "businessKey");
  if (record.startedBy !== undefined) requireInputString(record.startedBy, "startedBy");
  requireInputString(record.identity.processInstanceId, "processInstanceId");
  requireInputString(record.identity.commandId, "commandId");
  requireInputString(record.identity.workflowId, "workflowId");
  requireInputString(record.intent.protocol, "intent.protocol");
  if (!/^[0-9a-f]{64}$/u.test(record.intent.intentSha256)) {
    throw new TypeError("intent.intentSha256 must be a lowercase SHA-256 digest");
  }
  return {
    publicationId: record.publicationId,
    definition,
    messageStart,
    ...(record.businessKey === undefined ? {} : { businessKey: record.businessKey }),
    ...(record.startedBy === undefined ? {} : { startedBy: record.startedBy }),
    identity: { ...record.identity },
    intent: { ...record.intent },
  };
}

function snapshotMessageStart(
  value: DefinitionMessageStartCapability,
): DefinitionMessageStartCapability {
  requireInputString(value.startEventId, "messageStart.startEventId");
  if (value.channel.kind === "operationMessage") {
    requireInputString(value.channel.interfaceId, "messageStart.channel.interfaceId");
    requireInputString(value.channel.interfaceOperationId, "messageStart.channel.interfaceOperationId");
  }
  requireInputString(value.channel.messageId, "messageStart.channel.messageId");
  return { startEventId: value.startEventId, channel: { ...value.channel } };
}

export function decodePostgresqlMessageStartPublicationRecord(
  row: PostgresqlRow,
): MessageStartPublicationRecord {
  return {
    publicationId: requireNonemptyByteText(row, "publication_id"),
    definition: decodeNonemptyDefinitionMetadata(row),
    messageStart: {
      startEventId: requireNonemptyByteText(row, "message_start_event_id"),
      channel: storedMessageChannel(
        requireNonemptyByteText(row, "message_id"),
        row.message_interface_id === null ? null : requireNonemptyByteText(row, "message_interface_id"),
        row.message_interface_operation_id === null ? null : requireNonemptyByteText(row, "message_interface_operation_id"),
      ),
    },
    ...(row.business_key === null ? {} : { businessKey: requireNonemptyByteText(row, "business_key") }),
    ...(row.started_by === null ? {} : { startedBy: requireNonemptyByteText(row, "started_by") }),
    identity: {
      processInstanceId: requireNonemptyByteText(row, "process_instance_id"),
      commandId: requireNonemptyByteText(row, "command_id"),
      workflowId: requireNonemptyByteText(row, "workflow_id"),
    },
    intent: {
      protocol: requireNonemptyByteText(row, "intent_protocol"),
      intentSha256: requireSha256(row, "intent_sha256"),
    },
    state: decodeState(requireNonemptyString(row, "state")),
  };
}

const decodeRecord = decodePostgresqlMessageStartPublicationRecord;

function requireLegalTransition(
  current: MessageStartPublicationState,
  next: MessageStartPublicationState,
): void {
  const legal = next === MessageStartPublicationState.IntegrityFailure
    ? current !== MessageStartPublicationState.IntegrityFailure && current !== MessageStartPublicationState.AddressTaken
    : legalNextStates(current).includes(next);
  if (!legal) {
    throw new MessageStartPublicationIntegrityError(
      `illegal Message Start publication transition ${current} -> ${next}`,
    );
  }
}

function legalNextStates(
  state: MessageStartPublicationState,
): readonly MessageStartPublicationState[] {
  switch (state) {
    case MessageStartPublicationState.Reserved:
      return [MessageStartPublicationState.Starting];
    case MessageStartPublicationState.Starting:
      return [
        MessageStartPublicationState.Accepted,
        MessageStartPublicationState.Indeterminate,
        MessageStartPublicationState.AddressTaken,
      ];
    case MessageStartPublicationState.Indeterminate:
      return [MessageStartPublicationState.Accepted, MessageStartPublicationState.AddressTaken];
    case MessageStartPublicationState.IntegrityFailure:
      return [MessageStartPublicationState.AddressTaken];
    case MessageStartPublicationState.Accepted:
    case MessageStartPublicationState.AddressTaken:
      return [];
    default:
      return assertNever(state);
  }
}

function decodeState(value: string): MessageStartPublicationState {
  if (Object.values(MessageStartPublicationState).includes(
    value as MessageStartPublicationState,
  )) return value as MessageStartPublicationState;
  throw new TypeError("PostgreSQL publication row has invalid state");
}

function requireInputString(value: string, label: string): void {
  if (typeof value !== "string" || value.length === 0 || !value.isWellFormed()) {
    throw new TypeError(`${label} must be nonempty well-formed Unicode`);
  }
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported Message Start publication state: ${String(value)}`);
}
