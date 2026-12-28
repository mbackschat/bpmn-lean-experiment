import { DatabaseSync } from "node:sqlite";

import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";

import type { InstanceSearchChange, InstanceSearchRepository } from "./instance-search.js";
import { definitionText, instanceSearchColumns, readDefinition, readInstanceSearchRow, readVersionRow, replacedInstanceSearchSql, storedInstanceSearch, whole, wholeOrNull } from "./instance-search-storage.js";
import { initializeOperateSchema } from "./sqlite-operate-schema.js";

/** What is told of: each instance without those that were registered since, unless a taking up began to and did not end. */
const told = `
  FROM unrecorded_instances AS unrecorded
  WHERE (NOT EXISTS (SELECT 1 FROM process_instances WHERE process_instances.process_instance_id = unrecorded.process_instance_id)
    OR EXISTS (SELECT 1 FROM taken_up_instances AS begun WHERE begun.process_instance_id = unrecorded.process_instance_id))
`;

/** Local mode's search for instances without a record, in the time of this process. */
export class SqliteInstanceSearchRepository implements InstanceSearchRepository {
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

  async read(): ReturnType<InstanceSearchRepository["read"]> {
    return { ...readInstanceSearchRow(this.#database.prepare("SELECT * FROM instance_search").get()), nowEpochMs: this.now() };
  }

  async write(revision: number, { state, anew = false, found = [], answered = [], settled = [], arrived }: InstanceSearchChange): Promise<boolean> {
    this.#database.exec("BEGIN IMMEDIATE");
    try {
      const { changes } = this.#database.prepare(`
        INSERT INTO instance_search AS stored (singleton, revision, ${instanceSearchColumns})
        VALUES (1, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
        ON CONFLICT (singleton) DO UPDATE SET ${replacedInstanceSearchSql}
        WHERE stored.revision = ?
      `).run(revision + 1, ...storedInstanceSearch(state, Number), revision);
      if (changes === 1) {
        if (anew) this.#database.exec("DELETE FROM unrecorded_instances");
        const add = this.#database.prepare(`
          INSERT INTO unrecorded_instances (process_instance_id, definition_json, deployment_id, start_state, asks_at_epoch_ms)
          VALUES (?, ?, ?, 'unasked', ?) ON CONFLICT (process_instance_id) DO NOTHING
        `);
        for (const { processInstanceId, definition, deploymentId, asksAtEpochMs } of found) add.run(processInstanceId, definitionText(definition), deploymentId, asksAtEpochMs);
        const answer = this.#database.prepare("UPDATE unrecorded_instances SET start_state = coalesce(?, start_state), asks_at_epoch_ms = ? WHERE process_instance_id = ?");
        for (const { processInstanceId, committed, asksAtEpochMs } of answered) answer.run(committed === null ? null : committed ? "committed" : "undecided", asksAtEpochMs, processInstanceId);
        const remove = this.#database.prepare("DELETE FROM unrecorded_instances WHERE process_instance_id = ?");
        for (const processInstanceId of settled) remove.run(processInstanceId);
        const wake = this.#database.prepare("UPDATE unrecorded_instances SET asks_at_epoch_ms = ?1 WHERE start_state = 'committed' AND asks_at_epoch_ms > ?1 AND definition_json = ?2");
        for (const definition of arrived?.definitions ?? []) wake.run(arrived!.asksAtEpochMs, definitionText(definition));
      }
      this.#database.exec("COMMIT");
      return changes === 1;
    } catch (error: unknown) {
      if (this.#database.isTransaction) this.#database.exec("ROLLBACK");
      throw error;
    }
  }

  async due(nowEpochMs: number, limit: number): ReturnType<InstanceSearchRepository["due"]> {
    // As a blob, since the driver ends a text at its first NUL.
    return this.#database.prepare(`
      SELECT CAST(process_instance_id AS BLOB) AS process_instance_id, start_state, definition_json,
        EXISTS (SELECT 1 FROM taken_up_instances AS begun WHERE begun.process_instance_id = unrecorded_instances.process_instance_id) AS begun
      FROM unrecorded_instances
      WHERE asks_at_epoch_ms <= ? ORDER BY asks_at_epoch_ms, process_instance_id LIMIT ?
    `).all(nowEpochMs, limit).map((row) => ({
      processInstanceId: decodeExactText(row.process_instance_id as Uint8Array), committed: row.start_state === "committed",
      definition: row.definition_json === null ? null : readDefinition(row.definition_json), begun: row.begun === 1,
    }));
  }

  async waiting(nowEpochMs: number): ReturnType<InstanceSearchRepository["waiting"]> {
    return this.#database.prepare(`
      SELECT DISTINCT definition_json FROM unrecorded_instances WHERE start_state = 'committed' AND definition_json IS NOT NULL AND asks_at_epoch_ms > ?
    `).all(nowEpochMs).map((row) => readDefinition(row.definition_json));
  }

  async hasUnrecorded(): ReturnType<InstanceSearchRepository["hasUnrecorded"]> {
    return this.#database.prepare(`SELECT 1 ${told} AND start_state <> 'undecided' LIMIT 1`).get() !== undefined;
  }

  async tell(unaskedSinceEpochMs: number, versions: number): ReturnType<InstanceSearchRepository["tell"]> {
    const counts = this.#database.prepare(`
      SELECT min(asks_at_epoch_ms) FILTER (WHERE start_state = 'unasked') AS first_unasked_at_epoch_ms,
        count(*) FILTER (WHERE start_state = 'unasked' AND asks_at_epoch_ms <= ?) AS unasked,
        count(*) FILTER (WHERE start_state = 'undecided') AS undecided,
        count(*) FILTER (WHERE start_state = 'committed' AND definition_json IS NULL) AS by_engine,
        (SELECT count(*) FROM taken_up_instances AS begun
          WHERE NOT EXISTS (SELECT 1 FROM unrecorded_instances AS open WHERE open.process_instance_id = begun.process_instance_id)) AS taken_up ${told}
    `).get(unaskedSinceEpochMs);
    const rows = this.#database.prepare(`
      SELECT definition_json, count(*) AS instances ${told} AND start_state = 'committed' AND definition_json IS NOT NULL
      GROUP BY definition_json
      ORDER BY definition_json ->> '$.ref.definitionKey', definition_json ->> '$.ref.version', definition_json LIMIT ?
    `).all(versions);
    return { firstUnaskedAtEpochMs: wholeOrNull(counts?.first_unasked_at_epoch_ms), unasked: whole(counts?.unasked), undecided: whole(counts?.undecided), startedByEngine: whole(counts?.by_engine), takenUp: whole(counts?.taken_up), versions: rows.map(readVersionRow) };
  }
}
