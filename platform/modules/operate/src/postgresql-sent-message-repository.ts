import type { FinalMessageResult } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";

import { encodePostgresqlByteText } from "./process-instance-values.js";
import { askedAgainSql, readNewest, readOpenSentMessage, readResult, readSentMessage } from "./sent-message-storage.js";
import { openAskedAfterMs } from "./sent-messages.js";
import type { OpenSentMessage, SentMessageRepository, SentMessageToStore, StoredSentMessage } from "./sent-messages.js";

const table = "bpmn_platform.operate_sent_commands";
/** The same throughout a statement, so that an index can be searched up to it. */
const nowSql = "floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint";
const columns = "command_id, actor_id, sent_at_epoch_ms::text, content_sha256, engine_sha256, name, receivers, result_json";

/** Whether the turn of a Message without an answer has come. */
export const sentMessagesDueSql = `
  SELECT 1 FROM ${table}
  WHERE kind = 'message' AND answered_at_epoch_ms IS NULL AND asks_at_epoch_ms <= ${nowSql}
  LIMIT 1
`;

/** The shared store's sent Messages, in the time of the database. Sending one costs two statements on one row, whatever else is stored. */
export class PostgresqlSentMessageRepository implements SentMessageRepository {
  constructor(private readonly runtime: Pick<PostgresqlRuntime, "query">) {}

  async take(message: SentMessageToStore): Promise<StoredSentMessage> {
    const { commandId, actorId, contentSha256, engineSha256, name, receivers, businessKey, processInstanceId, valueNames } = message;
    // Another sending of the same Message can hold the row, and be withdrawn before it is read.
    for (let attempt = 0; attempt < 3; attempt += 1) {
      const { rows: [inserted] } = await this.runtime.query({
        text: `
          INSERT INTO ${table} (kind, command_id, actor_id, sent_at_epoch_ms, asks_at_epoch_ms, content_sha256, engine_sha256, name, receivers, business_key, process_instance_id, value_names_json)
          VALUES ('message', $1, $2, ${nowSql}, ${nowSql} + ${String(openAskedAfterMs)}, $3, $4, $5, $6, $7, $8, $9)
          ON CONFLICT (kind, command_id) DO NOTHING
          RETURNING ${columns}, ${nowSql}::text AS now_epoch_ms
        `,
        values: [encodePostgresqlByteText(commandId), encodePostgresqlByteText(actorId), contentSha256, engineSha256, encodePostgresqlByteText(name), receivers,
          businessKey === null ? null : encodePostgresqlByteText(businessKey), processInstanceId === null ? null : encodePostgresqlByteText(processInstanceId), JSON.stringify(valueNames)],
      });
      const stored = inserted === undefined ? await this.find(commandId) : readSentMessage(withTexts(inserted));
      if (stored !== null) return stored;
    }
    throw new Error("a sent Message was withdrawn again and again while it was read");
  }

  async find(commandId: string): Promise<StoredSentMessage | null> {
    const { rows: [row] } = await this.runtime.query({
      text: `SELECT ${columns}, ${nowSql}::text AS now_epoch_ms FROM ${table} WHERE kind = 'message' AND command_id = $1`,
      values: [encodePostgresqlByteText(commandId)],
    });
    return row === undefined ? null : readSentMessage(withTexts(row));
  }

  async newest(limit: number, before: Parameters<SentMessageRepository["newest"]>[1]): ReturnType<SentMessageRepository["newest"]> {
    const { rows } = await this.runtime.query({
      text: `
        SELECT ${columns}, business_key, ${nowSql}::text AS now_epoch_ms FROM ${table} AS sent
        WHERE kind = 'message' ${before === null ? "" : "AND sent_at_epoch_ms <= $2::bigint AND (sent_at_epoch_ms < $2::bigint OR command_id > $3)"}
        ORDER BY sent.sent_at_epoch_ms DESC, sent.command_id LIMIT $1
      `,
      values: [limit + 1, ...before === null ? [] : [before.sentAtEpochMs, encodePostgresqlByteText(before.commandId)]],
    });
    return readNewest(rows, limit, (row) => ({ ...withTexts(row as PostgresqlRow), business_key: row.business_key === null ? null : textOf(row.business_key) }));
  }

  async answer(commandId: string, contentSha256: string, result: FinalMessageResult): Promise<FinalMessageResult | null> {
    const { rowCount } = await this.runtime.query({
      text: `
        UPDATE ${table} SET result_json = $3, answered_at_epoch_ms = ${nowSql}
        WHERE kind = 'message' AND command_id = $1 AND content_sha256 = $2 AND answered_at_epoch_ms IS NULL
      `,
      values: [encodePostgresqlByteText(commandId), contentSha256, JSON.stringify(result)],
    });
    if (rowCount === 1) return result;
    const { rows: [row] } = await this.runtime.query({
      text: `SELECT result_json FROM ${table} WHERE kind = 'message' AND command_id = $1 AND content_sha256 = $2 AND answered_at_epoch_ms IS NOT NULL`,
      values: [encodePostgresqlByteText(commandId), contentSha256],
    });
    return row === undefined ? null : readResult(row.result_json);
  }

  async withdraw(commandId: string, contentSha256: string): Promise<void> {
    await this.runtime.query({
      text: `DELETE FROM ${table} WHERE kind = 'message' AND command_id = $1 AND content_sha256 = $2 AND answered_at_epoch_ms IS NULL`,
      values: [encodePostgresqlByteText(commandId), contentSha256],
    });
  }

  async takeDue(limit: number): Promise<readonly OpenSentMessage[]> {
    const { rows } = await this.runtime.query({
      text: `
        WITH due AS MATERIALIZED (
          SELECT command_id FROM ${table}
          WHERE kind = 'message' AND answered_at_epoch_ms IS NULL AND asks_at_epoch_ms <= ${nowSql}
          ORDER BY asks_at_epoch_ms LIMIT $1 FOR UPDATE SKIP LOCKED
        )
        UPDATE ${table} AS sent SET asks_at_epoch_ms = ${askedAgainSql(nowSql, "sent.sent_at_epoch_ms", "LEAST", "GREATEST")} FROM due
        WHERE sent.kind = 'message' AND sent.command_id = due.command_id
        RETURNING sent.command_id, sent.content_sha256, sent.engine_sha256, GREATEST(0, ${nowSql} - sent.sent_at_epoch_ms)::text AS age_ms
      `,
      values: [limit],
    });
    return rows.map((row) => readOpenSentMessage({ ...row, command_id: textOf(row.command_id) }));
  }
}

function withTexts(row: PostgresqlRow): Readonly<Record<string, unknown>> {
  return { ...row, command_id: textOf(row.command_id), actor_id: textOf(row.actor_id), name: textOf(row.name) };
}

function textOf(value: unknown): string | null {
  return value instanceof Uint8Array ? decodeExactText(value) : null;
}
