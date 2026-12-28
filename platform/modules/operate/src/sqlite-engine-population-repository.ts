import { DatabaseSync } from "node:sqlite";

import type { EnginePopulationRepository, KnownEnginePopulation } from "./engine-population.js";
import { enginePopulationColumns, readEnginePopulationRow, replacedEnginePopulationSql, storedEnginePopulation } from "./engine-population-storage.js";
import { initializeOperateSchema } from "./sqlite-operate-schema.js";

/** Local mode's row of the engine its store belongs to, in the time of this process. */
export class SqliteEnginePopulationRepository implements EnginePopulationRepository {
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

  async read(): ReturnType<EnginePopulationRepository["read"]> {
    const row = this.#database.prepare(`SELECT revision, ${enginePopulationColumns} FROM engine_population`).get();
    return { ...readEnginePopulationRow(row), nowEpochMs: this.now() };
  }

  async replace(revision: number, known: KnownEnginePopulation | null, lookedAtEpochMs: number): Promise<boolean> {
    const { changes } = this.#database.prepare(`
      INSERT INTO engine_population AS stored (singleton, revision, looked_at_epoch_ms, ${enginePopulationColumns})
      VALUES (1, ?, ?, ?, ?, ?, ?, ?, ?, ?)
      ON CONFLICT (singleton) DO UPDATE SET ${replacedEnginePopulationSql}
      WHERE stored.revision = ?
    `).run(revision + 1, lookedAtEpochMs, ...storedEnginePopulation(known), revision);
    return changes === 1;
  }
}
