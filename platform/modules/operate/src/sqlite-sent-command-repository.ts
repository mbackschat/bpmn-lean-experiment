import { DatabaseSync } from "node:sqlite";

import type { FinalMessageResult, FinalSignalResult, MessageReceivers } from "@bpmn-lean/platform-contracts";
import { exactRows } from "@bpmn-lean/platform-recovery-runtime";

import { askedAgainSql, readNewest, readOpenSentCommand, readResult, readSentCommand, storedMessages, storedSignals } from "./sent-command-storage.js";
import type { StoredKind } from "./sent-command-storage.js";
import { openAskedAfterMs } from "./sent-commands.js";
import type { FinalSendResult, OpenSentCommand, SentCommandRepository, SentCommandToStore, SentReceivers, StoredPlace, StoredSentCommand } from "./sent-commands.js";
import { initializeOperateSchema } from "./sqlite-operate-schema.js";

/** Local mode's sent commands of one kind, in the time of this process. */
class SqliteSentCommandRepository<Receivers extends SentReceivers, Final extends FinalSendResult> implements SentCommandRepository<Receivers, Final> {
  readonly #database: DatabaseSync;

  constructor(private readonly stored: StoredKind<Receivers, Final>, databaseFile: string, private readonly now: () => number, busyTimeoutMs: number) {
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

  async take(command: SentCommandToStore<Receivers>): Promise<StoredSentCommand<Receivers, Final>> {
    const now = this.now();
    this.#database.prepare(`
      INSERT INTO sent_commands (kind, command_id, actor_id, sent_at_epoch_ms, asks_at_epoch_ms, content_sha256, engine_sha256, name, receivers, business_key, process_instance_id, value_names_json)
      VALUES ('${this.stored.kind}', ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?) ON CONFLICT (kind, command_id) DO NOTHING
    `).run(command.commandId, command.actorId, now, now + openAskedAfterMs, command.contentSha256, command.engineSha256, command.name, command.receivers, command.businessKey, command.processInstanceId,
      JSON.stringify(command.valueNames));
    const stored = await this.find(command.commandId);
    if (stored === null) throw new Error(`a sent ${this.stored.noun} that is there cannot be read`);
    return stored;
  }

  async find(commandId: string): Promise<StoredSentCommand<Receivers, Final> | null> {
    const [row] = exactRows(this.#database.prepare(`SELECT *, ? AS now_epoch_ms FROM sent_commands WHERE kind = '${this.stored.kind}' AND command_id = ?`), this.now(), commandId);
    return row === undefined ? null : readSentCommand(this.stored, row);
  }

  async newest(limit: number, before: StoredPlace | null): ReturnType<SentCommandRepository<Receivers, Final>["newest"]> {
    const after = before === null ? "" : "AND sent_at_epoch_ms <= ? AND (sent_at_epoch_ms < ? OR command_id > ?)";
    const place = before === null ? [] : [before.sentAtEpochMs, before.sentAtEpochMs, before.commandId];
    return readNewest(this.stored, exactRows(this.#database.prepare(`
      SELECT *, ? AS now_epoch_ms FROM sent_commands WHERE kind = '${this.stored.kind}' ${after} ORDER BY sent_at_epoch_ms DESC, command_id LIMIT ?
    `), this.now(), ...place, limit + 1), limit);
  }

  async answer(commandId: string, contentSha256: string, result: Final): Promise<Final | null> {
    const { changes } = this.#database.prepare(`
      UPDATE sent_commands SET result_json = ?, answered_at_epoch_ms = ?
      WHERE kind = '${this.stored.kind}' AND command_id = ? AND content_sha256 = ? AND answered_at_epoch_ms IS NULL
    `).run(JSON.stringify(result), this.now(), commandId, contentSha256);
    if (Number(changes) === 1) return result;
    const [row] = exactRows(this.#database.prepare(
      `SELECT result_json FROM sent_commands WHERE kind = '${this.stored.kind}' AND command_id = ? AND content_sha256 = ? AND answered_at_epoch_ms IS NOT NULL`),
    commandId, contentSha256);
    return row === undefined ? null : readResult(this.stored, row.result_json);
  }

  async withdraw(commandId: string, contentSha256: string): Promise<void> {
    this.#database.prepare(`DELETE FROM sent_commands WHERE kind = '${this.stored.kind}' AND command_id = ? AND content_sha256 = ? AND answered_at_epoch_ms IS NULL`).run(commandId, contentSha256);
  }

  async takeDue(limit: number): Promise<readonly OpenSentCommand[]> {
    const now = this.now();
    return exactRows(this.#database.prepare(`
      UPDATE sent_commands SET asks_at_epoch_ms = ${askedAgainSql(String(now), "sent_at_epoch_ms", "min", "max")}
      WHERE kind = '${this.stored.kind}' AND command_id IN (
        SELECT command_id FROM sent_commands WHERE kind = '${this.stored.kind}' AND answered_at_epoch_ms IS NULL AND asks_at_epoch_ms <= ? ORDER BY asks_at_epoch_ms LIMIT ?
      )
      RETURNING command_id, content_sha256, engine_sha256, max(0, ${String(now)} - sent_at_epoch_ms) AS age_ms
    `), now, limit).map((row) => readOpenSentCommand(this.stored.noun, row));
  }
}

export class SqliteSentMessageRepository extends SqliteSentCommandRepository<MessageReceivers, FinalMessageResult> {
  constructor(databaseFile: string, now: () => number = Date.now, busyTimeoutMs = 5_000) {
    super(storedMessages, databaseFile, now, busyTimeoutMs);
  }
}

export class SqliteSentSignalRepository extends SqliteSentCommandRepository<null, FinalSignalResult> {
  constructor(databaseFile: string, now: () => number = Date.now, busyTimeoutMs = 5_000) {
    super(storedSignals, databaseFile, now, busyTimeoutMs);
  }
}
