import { messageStartPublicationsTableSql } from "./definition-sqlite-tables.js";
import { decodeStoredSourceOverlayIdentity, sourceOverlaySqlValues } from "./definition-overlay-values.js";
import { readableItems, withExactTexts } from "@bpmn-lean/platform-recovery-runtime";
import { DatabaseSync } from "node:sqlite";
import type { SQLOutputValue } from "node:sqlite";
import { isDeepStrictEqual } from "node:util";

import { requireDefinitionDatabaseSchemaEpoch } from "./database-schema-epoch.js";
import {
  decodeDefinitionStartCapabilities,
  encodeDefinitionStartCapabilities,
} from "./definition-capabilities.js";
import type {
  DefinitionMessageStartCapability,
  DefinitionMetadata,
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
import { immediately } from "./sqlite-immediate-transaction.js";

const defaultBusyTimeoutMs = 5_000;

/** Durable immutable Message Start publications and closed lifecycle transitions. */
export class SqliteMessageStartPublicationRepository
implements MessageStartPublicationRepository {
  readonly #database: DatabaseSync;

  constructor(databaseFile: string, busyTimeoutMs: number = defaultBusyTimeoutMs) {
    requirePositiveSafeInteger(busyTimeoutMs, "busyTimeoutMs");
    this.#database = new DatabaseSync(databaseFile);
    this.#database.exec(`PRAGMA busy_timeout = ${busyTimeoutMs}`);
    try {
      requireDefinitionDatabaseSchemaEpoch(this.#database);
      initializeSchema(this.#database);
    } catch (error: unknown) {
      this.#database.close();
      throw error;
    }
  }

  get isOpen(): boolean {
    return this.#database.isOpen;
  }

  async reserve(
    record: NewMessageStartPublicationRecord,
  ): Promise<MessageStartPublicationReservation> {
    this.#database.exec("BEGIN IMMEDIATE");
    try {
      const existing = this.#get(record.publicationId);
      if (existing !== null) {
        this.#database.exec("COMMIT");
        return { inserted: false, record: existing };
      }
      this.#insert(record, MessageStartPublicationState.Reserved);
      const inserted = this.#require(record.publicationId);
      this.#database.exec("COMMIT");
      return { inserted: true, record: inserted };
    } catch (error: unknown) {
      if (this.#database.isTransaction) {
        this.#database.exec("ROLLBACK");
      }
      if (isSqliteConstraint(error)) {
        throw new MessageStartPublicationIntegrityError(
          "publication private identity collides with another durable publication",
        );
      }
      throw error;
    }
  }

  async get(
    publicationId: string,
  ): Promise<MessageStartPublicationRecord | null> {
    return this.#get(publicationId);
  }

  async listForReconciliation(reportUnreadable: (error: unknown) => void): Promise<ReadonlyArray<string>> {
    return readableItems(this.#database.prepare(`
      SELECT CAST(publication_id AS BLOB) AS publication_id FROM message_start_publications
      WHERE state IN ('reserved', 'starting', 'indeterminate', 'accepted')
      ORDER BY publication_id COLLATE BINARY ASC
    `).all(), (row) => requireNonemptyString(withExactTexts(row, "publication_id"), "publication_id"), reportUnreadable);
  }

  async compareAndSet(
    judged: MessageStartPublicationRecord,
    next: MessageStartPublicationState,
  ): Promise<MessageStartPublicationRecord | null> {
    requireLegalTransition(judged.state, next);
    return immediately(this.#database, () => {
      if (!isDeepStrictEqual(this.#get(judged.publicationId), judged)) return null;
      const row = this.#database.prepare(`
        UPDATE message_start_publications SET state = ? WHERE publication_id = ? RETURNING *
      `).get(next, judged.publicationId);
      return row === undefined ? null : requireOwnPublication(judged.publicationId, decodeRecord(row));
    });
  }

  async takeOver(
    judged: MessageStartPublicationRecord,
    held: NewMessageStartPublicationRecord,
  ): Promise<MessageStartPublicationRecord | null> {
    requireTakeOver(judged, held);
    return immediately(this.#database, () => {
      if (!isDeepStrictEqual(this.#get(judged.publicationId), judged)) return null;
      this.#database.prepare("DELETE FROM message_start_publications WHERE publication_id = ?").run(judged.publicationId);
      this.#insert(held, MessageStartPublicationState.Accepted);
      return this.#require(judged.publicationId);
    });
  }

  close(): void {
    if (this.#database.isOpen) {
      this.#database.close();
    }
  }

  #get(publicationId: string): MessageStartPublicationRecord | null {
    const row = this.#database.prepare(`
      ${selectColumns}
      WHERE publication_id = ?
    `).get(publicationId);
    return row === undefined ? null : requireOwnPublication(publicationId, decodeRecord(row));
  }

  #require(publicationId: string): MessageStartPublicationRecord {
    const record = this.#get(publicationId);
    if (record === null) {
      throw new MessageStartPublicationIntegrityError(
        "publication row disappeared inside its database transaction",
      );
    }
    return record;
  }

  #insert(record: NewMessageStartPublicationRecord, state: MessageStartPublicationState): void {
    this.#database.prepare(`
      INSERT INTO message_start_publications (
        publication_id, process_id, version, source_kind, source_id,
        source_sha256, source_byte_length, source_declared_encoding,
        source_decoded_as, source_overlay_id, source_overlay_sha256, semantic_profile, start_capabilities_json,
        message_start_event_id, message_interface_id,
        message_interface_operation_id, message_id, process_instance_id,
        command_id, workflow_id, intent_protocol, intent_sha256, state, business_key, started_by
      ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
    `).run(
      record.publicationId,
      record.definition.processId,
      record.definition.version,
      record.definition.source.kind,
      record.definition.source.id,
      record.definition.source.sha256,
      record.definition.source.byteLength,
      record.definition.source.declaredEncoding,
      record.definition.source.decodedAs,
      ...sourceOverlaySqlValues(record.definition.sourceOverlay),
      record.definition.semanticProfile,
      encodeDefinitionStartCapabilities(record.definition.startCapabilities),
      record.messageStart.startEventId,
      ...storedOperation(record.messageStart),
      record.messageStart.channel.messageId,
      record.identity.processInstanceId,
      record.identity.commandId,
      record.identity.workflowId,
      record.intent.protocol,
      record.intent.intentSha256,
      state,
      record.businessKey ?? null,
      record.startedBy ?? null,
    );
  }
}

const selectColumns = `SELECT
  publication_id, process_id, version, source_kind, source_id, source_sha256,
  source_byte_length, source_declared_encoding, source_decoded_as,
  source_overlay_id, source_overlay_sha256, semantic_profile, start_capabilities_json, message_start_event_id,
  message_interface_id, message_interface_operation_id, message_id,
  process_instance_id, command_id, workflow_id, intent_protocol, intent_sha256,
  state, business_key, started_by
FROM message_start_publications`;

function initializeSchema(database: DatabaseSync): void {
  database.exec(messageStartPublicationsTableSql);
}

function decodeRecord(
  row: Record<string, SQLOutputValue>,
): MessageStartPublicationRecord {
  const sourceKind = requireString(row, "source_kind");
  const decodedAs = requireNullableString(row, "source_decoded_as");
  if (sourceKind !== "bpmnSource" || (decodedAs !== null && decodedAs !== "UTF-8")) {
    throw new TypeError("SQLite publication row has invalid source identity");
  }
  return {
    publicationId: requireNonemptyString(row, "publication_id"),
    definition: decodeDefinition(row, sourceKind, decodedAs),
    messageStart: decodeMessageStart(row),
    ...(row.business_key === null ? {} : { businessKey: requireNonemptyString(row, "business_key") }),
    ...(row.started_by === null ? {} : { startedBy: requireNonemptyString(row, "started_by") }),
    identity: {
      processInstanceId: requireNonemptyString(row, "process_instance_id"),
      commandId: requireNonemptyString(row, "command_id"),
      workflowId: requireNonemptyString(row, "workflow_id"),
    },
    intent: {
      protocol: requireNonemptyString(row, "intent_protocol"),
      intentSha256: requireSha256(row, "intent_sha256"),
    },
    state: decodeState(requireString(row, "state")),
  };
}

function decodeDefinition(
  row: Record<string, SQLOutputValue>,
  sourceKind: "bpmnSource",
  decodedAs: "UTF-8" | null,
): DefinitionMetadata {
  return {
    processId: requireNonemptyString(row, "process_id"),
    version: requirePositiveSafeInteger(row, "version"),
    source: {
      kind: sourceKind,
      id: requireNonemptyString(row, "source_id"),
      sha256: requireSha256(row, "source_sha256"),
      byteLength: requireNonnegativeSafeInteger(row, "source_byte_length"),
      declaredEncoding: requireNullableString(row, "source_declared_encoding"),
      decodedAs,
    },
    semanticProfile: requireNonemptyString(row, "semantic_profile"),
    sourceOverlay: decodeStoredSourceOverlayIdentity(row.source_overlay_id, row.source_overlay_sha256),
    startCapabilities: decodeDefinitionStartCapabilities(
      requireString(row, "start_capabilities_json"),
    ),
  };
}

function decodeMessageStart(
  row: Record<string, SQLOutputValue>,
): DefinitionMessageStartCapability {
  return {
    startEventId: requireNonemptyString(row, "message_start_event_id"),
    channel: storedMessageChannel(
      requireNonemptyString(row, "message_id"), requireNullableString(row, "message_interface_id"), requireNullableString(row, "message_interface_operation_id"),
    ),
  };
}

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
  if (Object.values(MessageStartPublicationState).some((state) => state === value)) {
    return value as MessageStartPublicationState;
  }
  throw new TypeError("SQLite publication row has invalid state");
}

function requireString(row: Record<string, SQLOutputValue>, field: string): string {
  const value = row[field];
  if (typeof value !== "string") {
    throw new TypeError(`SQLite publication row has invalid ${field}`);
  }
  return value;
}

function requireNonemptyString(
  row: Record<string, SQLOutputValue>,
  field: string,
): string {
  const value = requireString(row, field);
  if (value.length === 0 || !value.isWellFormed()) {
    throw new TypeError(`SQLite publication row has invalid ${field}`);
  }
  return value;
}

function requireNullableString(
  row: Record<string, SQLOutputValue>,
  field: string,
): string | null {
  const value = row[field];
  if (value !== null && typeof value !== "string") {
    throw new TypeError(`SQLite publication row has invalid ${field}`);
  }
  return value;
}

function requirePositiveSafeInteger(
  rowOrValue: Record<string, SQLOutputValue> | number,
  field: string,
): number {
  const value = typeof rowOrValue === "number" ? rowOrValue : rowOrValue[field];
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value <= 0) {
    throw new TypeError(`SQLite publication row has invalid ${field}`);
  }
  return value;
}

function requireNonnegativeSafeInteger(
  row: Record<string, SQLOutputValue>,
  field: string,
): number {
  const value = row[field];
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value < 0) {
    throw new TypeError(`SQLite publication row has invalid ${field}`);
  }
  return value;
}

function requireSha256(
  row: Record<string, SQLOutputValue>,
  field: string,
): string {
  const value = requireString(row, field);
  if (!/^[0-9a-f]{64}$/u.test(value)) {
    throw new TypeError(`SQLite publication row has invalid ${field}`);
  }
  return value;
}

function isSqliteConstraint(error: unknown): boolean {
  return error instanceof Error &&
    (
      ("code" in error && typeof error.code === "string" &&
        error.code.startsWith("SQLITE_CONSTRAINT")) ||
      error.message.startsWith("UNIQUE constraint failed:")
    );
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported Message Start publication state: ${String(value)}`);
}
