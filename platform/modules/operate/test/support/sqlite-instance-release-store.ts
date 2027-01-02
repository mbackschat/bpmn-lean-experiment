import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import type { SQLInputValue } from "node:sqlite";
import { after } from "node:test";

import {
  ExecutionPublicationProjectionStatus, SqliteEnginePopulationRepository, SqliteExecutionPublicationRepository, SqliteFlowNodeOccurrenceRepository, SqliteInstanceReleaseRepository, SqliteProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";

import { inLocalMode } from "../../../../../scripts/backup-guide-commands.ts";
import { completedPage, firstPage, pageOf, registration } from "../execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage } from "../flow-node-occurrence-fixture.ts";
import type { InstanceReleaseStore } from "./instance-release-repository-contract.ts";

/** Local mode's store in a file of its own, at a time that `at.now` sets. */
export function sqliteInstanceReleaseStore() {
  const directory = mkdtempSync(join(tmpdir(), "bpmn-lean-instance-release-"));
  const databaseFile = join(directory, "operate.sqlite");
  const at = { now: 1_000 * 86_400_000 };
  const now = () => at.now;
  const instances = new SqliteProcessInstanceRepository(databaseFile);
  const repository = new SqliteInstanceReleaseRepository(databaseFile, now, 5_000, instances);
  const executions = new SqliteExecutionPublicationRepository(databaseFile, 5_000, now);
  const occurrences = new SqliteFlowNodeOccurrenceRepository(databaseFile, executions, 5_000, now, instances);
  const population = new SqliteEnginePopulationRepository(databaseFile, now);
  after(() => {
    for (const opened of [repository, instances, executions, occurrences, population]) opened.close();
    rmSync(directory, { recursive: true, force: true });
  });
  const ask = (sql: string, ...values: SQLInputValue[]) => {
    const database = new DatabaseSync(databaseFile);
    try { return database.prepare(sql).all(...values); } finally { database.close(); }
  };
  const store: InstanceReleaseStore = {
    repository,
    asksUntilAnswered: false,
    now: async () => at.now,
    register: async (processInstanceId, version = 1) => {
      await instances.recordConfirmed({ instance: { ...registration.instance, processInstanceId, definition: { ...registration.instance.definition, version } }, locator: registration.locator });
    },
    observe: async (id, what) => {
      const exact = (await instances.getRegistration(id))!;
      if (what === "endedOutside") {
        await executions.mark(exact, ExecutionPublicationProjectionStatus.EndedOutside);
        return;
      }
      await executions.applyPage(exact, pageOf(firstPage(), id));
      await occurrences.applyPage(exact, pageOf(occurrenceFirstPage(), id));
      if (what === "running") return;
      await executions.applyPage(exact, pageOf(completedPage(), id));
      await occurrences.applyPage(exact, pageOf(occurrenceSecondPage(), id));
    },
    close: async (id) => { await instances.recordObservation(id, "closed"); },
    unknown: async (id, since, readAt) => {
      ask("INSERT OR REPLACE INTO engine_readings VALUES (?, ?, ?)", id, readAt, since);
    },
    engine: async (known) => { await population.replace((await population.read()).revision, known, at.now); },
    watch: async (id, asksAt, recordedAt) => {
      ask("UPDATE released_instances SET asks_at_epoch_ms = ? WHERE process_instance_id = ?", asksAt, id);
      ask("UPDATE instance_releases SET recorded_at_epoch_ms = ?", recordedAt);
    },
    totals: async (version) => {
      const [row] = ask("SELECT instances, with_gap, released, without_steps FROM step_population_totals WHERE definition_version = ?", version);
      return row === undefined ? [0, 0, 0, 0] : Object.values(row).map(Number);
    },
    damage: async (id) => { ask("UPDATE process_instances SET public_identity_json = '{}' WHERE process_instance_id = ?", id); },
    contradict: async (id) => { ask("UPDATE process_instances SET source_sha256 = ? WHERE process_instance_id = ?", "0".repeat(64), id); },
    // Only what the sums hold has a row here.
    damageCounted: async (id) => { ask("INSERT INTO step_contributions VALUES (?, '{}')", id); },
    damageRelease: async (id) => { ask("UPDATE instance_releases SET recorded_at_epoch_ms = 9007199254740991 WHERE release_id = ?", id); },
    found: async (processInstanceId) => (await instances.search({ processInstanceId, limit: 1 }))[0]!.released,
    ask: async (statement) => ask(inLocalMode(statement)),
    stored: async (id) => {
      const execution = await executions.get(id);
      const steps = await occurrences.get(id);
      return [(await instances.getRegistration(id))?.observation, execution?.status, execution?.headRevision, steps?.status, steps?.headRevision];
    },
  };
  return { store, at, databaseFile, instances, executions, occurrences, population, ask };
}
