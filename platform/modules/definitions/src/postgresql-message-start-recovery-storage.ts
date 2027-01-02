import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import type { ConfirmedProcessInstancePublication } from "./confirmed-process-instance-contracts.js";
import type {
  MessageStartPublicationRecord,
  MessageStartPublicationState,
} from "./message-start-publication-contracts.js";
import {
  confirmProcessInstanceForRecovery,
} from "./postgresql-confirmed-process-instance-recovery-storage.js";
import { requireOwnPublication } from "./message-start-publication-values.js";
import { encodePostgresqlText } from "./postgresql-definition-values.js";
import {
  decodePostgresqlMessageStartPublicationRecord,
} from "./postgresql-message-start-publication-repository.js";
import {
  PostgresqlDefinitionsRecoveryStoredValueError,
} from "./postgresql-definitions-recovery-step.js";

export async function readMessageStartRecoveryRecord(
  session: PostgresqlSession,
  publicationId: string,
  lock: boolean,
): Promise<MessageStartPublicationRecord | null> {
  const result = await session.query({
    text: `
      SELECT * FROM bpmn_platform.message_start_publications
      WHERE publication_id = $1${lock ? " FOR UPDATE" : ""}
    `,
    values: [encodePostgresqlText(publicationId)],
  });
  const row = result.rows[0];
  if (row === undefined) return null;
  try {
    return requireOwnPublication(publicationId, decodePostgresqlMessageStartPublicationRecord(row));
  } catch (error: unknown) {
    throw new PostgresqlDefinitionsRecoveryStoredValueError(error);
  }
}

/** Applies an exact publication transition and optional confirmation atomically. `losesStarter` says that nobody can tell who began the start (`isStarterLost`). */
export async function applyMessageStartRecovery(
  session: PostgresqlSession,
  expected: MessageStartPublicationRecord,
  next: MessageStartPublicationState | null,
  confirmation: ConfirmedProcessInstancePublication | null,
  losesStarter = false,
): Promise<boolean> {
  const current = await readMessageStartRecoveryRecord(
    session,
    expected.publicationId,
    true,
  );
  if (current === null || JSON.stringify(current) !== JSON.stringify(expected)) return false;
  if (next !== null) {
    const result = await session.query({
      text: `
        UPDATE bpmn_platform.message_start_publications
        SET state = $1, started_by = CASE WHEN $4 THEN NULL ELSE started_by END
        WHERE publication_id = $2 AND state = $3
      `,
      values: [next, encodePostgresqlText(expected.publicationId), expected.state, losesStarter],
    });
    if (result.rowCount !== 1) return false;
  }
  if (confirmation !== null) {
    await confirmProcessInstanceForRecovery(session, confirmation, losesStarter || expected.startedBy === undefined ? undefined : { person: expected.startedBy });
    await noteStoredConfirmation(session, expected);
  }
  return true;
}

export async function isConfirmationStored(session: PostgresqlSession, { identity }: MessageStartPublicationRecord): Promise<boolean> {
  const { rows } = await session.query({
    text: "SELECT 1 FROM bpmn_platform.confirmed_process_instances WHERE process_instance_id = $1 AND state IN ('confirmed', 'deleted')",
    values: [encodePostgresqlText(identity.processInstanceId)],
  });
  return rows.length > 0;
}

/**
 * Takes an accepted start whose instance is confirmed off recovery's list for good, since nothing takes a confirmation back. The
 * mark says so to the list alone: nobody else reads it, and where it is missing recovery looks at the start once more.
 */
export async function noteStoredConfirmation(session: PostgresqlSession, { publicationId }: MessageStartPublicationRecord): Promise<void> {
  await session.query({
    text: `
      UPDATE bpmn_platform.message_start_publications AS publication
      SET confirmation_stored = true
      WHERE publication.publication_id = $1 AND publication.state = 'accepted' AND EXISTS (
        SELECT 1 FROM bpmn_platform.confirmed_process_instances AS confirmed
        WHERE confirmed.process_instance_id = publication.process_instance_id AND confirmed.state IN ('confirmed', 'deleted')
      )
    `,
    values: [encodePostgresqlText(publicationId)],
  });
}
