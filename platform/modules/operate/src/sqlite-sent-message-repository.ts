import { DatabaseSync } from "node:sqlite";

import type { FinalMessageResult } from "@bpmn-lean/platform-contracts";
import { exactRows } from "@bpmn-lean/platform-recovery-runtime";

import { askedAgainSql, readNewest, readOpenSentMessage, readResult, readSentMessage } from "./sent-message-storage.js";
import { openAskedAfterMs } from "./sent-messages.js";
import type { OpenSentMessage, SentMessageRepository, SentMessageToStore, StoredSentMessage } from "./sent-messages.js";
import { initializeOperateSchema } from "./sqlite-operate-schema.js";

/** Local mode's sent Messages, in the time of this process. */
export class SqliteSentMessageRepository implements SentMessageRepository {
  readonly #database: DatabaseSync;

  constructor(databaseFile: string, private readonly now: () => number = Date.now, busyTimeoutMs = 5_000) {
    this.#database = new DatabaseSync(databaseFile);
    this.#database.exec(`PRAGMA busy_timeout = ${String(busyTimeoutMs)}`);
    try {
      initializeOperateSchema(this.#database);
    } catch (error: unknown) {
      this.#database.close();
      throw error;
    }
  }

  close(): void {
    if (this.#database.isOpen) this.#database.close();
  }

  async take(message: SentMessageToStore): Promise<StoredSentMessage> {
    const now = this.now();
    this.#database.prepare(`
      INSERT INTO sent_commands (kind, command_id, actor_id, sent_at_epoch_ms, asks_at_epoch_ms, content_sha256, engine_sha256, name, receivers, business_key, process_instance_id, value_names_json)
      VALUES ('message', ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?) ON CONFLICT (kind, command_id) DO NOTHING
    `).run(message.commandId, message.actorId, now, now + openAskedAfterMs, message.contentSha256, message.engineSha256, message.name, message.receivers, message.businessKey, message.processInstanceId,
      JSON.stringify(message.valueNames));
    const stored = await this.find(message.commandId);
    if (stored === null) throw new Error("a sent Message that is there cannot be read");
    return stored;
  }

  async find(commandId: string): Promise<StoredSentMessage | null> {
    const [row] = exactRows(this.#database.prepare("SELECT *, ? AS now_epoch_ms FROM sent_commands WHERE kind = 'message' AND command_id = ?"), this.now(), commandId);
    return row === undefined ? null : readSentMessage(row);
  }

  async newest(limit: number, before: Parameters<SentMessageRepository["newest"]>[1]): ReturnType<SentMessageRepository["newest"]> {
    const after = before === null ? "" : "AND sent_at_epoch_ms <= ? AND (sent_at_epoch_ms < ? OR command_id > ?)";
    const place = before === null ? [] : [before.sentAtEpochMs, before.sentAtEpochMs, before.commandId];
    // Left to choose, SQLite searches by the kind and sorts every row for one page.
    return readNewest(exactRows(this.#database.prepare(`
      SELECT *, ? AS now_epoch_ms FROM sent_commands INDEXED BY sent_commands_newest WHERE kind = 'message' ${after} ORDER BY sent_at_epoch_ms DESC, kind, command_id LIMIT ?
    `), this.now(), ...place, limit + 1), limit);
  }

  async answer(commandId: string, contentSha256: string, result: FinalMessageResult): Promise<FinalMessageResult | null> {
    const { changes } = this.#database.prepare(`
      UPDATE sent_commands SET result_json = ?, answered_at_epoch_ms = ?
      WHERE kind = 'message' AND command_id = ? AND content_sha256 = ? AND answered_at_epoch_ms IS NULL
    `).run(JSON.stringify(result), this.now(), commandId, contentSha256);
    if (Number(changes) === 1) return result;
    const [row] = exactRows(this.#database.prepare(
      "SELECT result_json FROM sent_commands WHERE kind = 'message' AND command_id = ? AND content_sha256 = ? AND answered_at_epoch_ms IS NOT NULL"),
    commandId, contentSha256);
    return row === undefined ? null : readResult(row.result_json);
  }

  async withdraw(commandId: string, contentSha256: string): Promise<void> {
    this.#database.prepare("DELETE FROM sent_commands WHERE kind = 'message' AND command_id = ? AND content_sha256 = ? AND answered_at_epoch_ms IS NULL").run(commandId, contentSha256);
  }

  async takeDue(limit: number): Promise<readonly OpenSentMessage[]> {
    const now = this.now();
    return exactRows(this.#database.prepare(`
      UPDATE sent_commands SET asks_at_epoch_ms = ${askedAgainSql(String(now), "sent_at_epoch_ms", "min", "max")}
      WHERE kind = 'message' AND command_id IN (
        SELECT command_id FROM sent_commands WHERE kind = 'message' AND answered_at_epoch_ms IS NULL AND asks_at_epoch_ms <= ? ORDER BY asks_at_epoch_ms LIMIT ?
      )
      RETURNING command_id, content_sha256, engine_sha256, max(0, ${String(now)} - sent_at_epoch_ms) AS age_ms
    `), now, limit).map(readOpenSentMessage);
  }
}
